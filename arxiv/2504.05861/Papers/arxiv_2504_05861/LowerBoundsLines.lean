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

import Papers.arxiv_2504_05861.Elementary
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Lower Bounds: Elekes Grid, 3D Tetrahedra & Bounded VC-Dimension (`arXiv:2504.05861`)

This module formalizes the integer Elekes grid construction, Lemma 5.3(a)–(b), and the bounded
VC-dimension lower bound of Theorem 5.5 from Section 5 of `arXiv:2504.05861`.

## Main definitions

* `IsLine2D`: an affine line `{p ∈ ℝ² | a * p 0 + b * p 1 = c}` with `(a, b) ≠ (0, 0)`.

## Main results

* `lem_K22_a`: Lemma 5.3(a) — $n$ distinct points and $n$ distinct lines in $\mathbb{R}^2$ whose
  incidence graph is $K_{2,2}$-free and has $\Omega(n^{4/3})$ edges.
* `lem_K22_b`: Lemma 5.3(b) — $n$ tetrahedra in $\mathbb{R}^3$ whose intersection graph is
  bipartite, $K_{2,2}$-free, and has $\Omega(n^{4/3})$ edges.
* `graphVCDim_le_two_of_isK22Free`: any finite $K_{2,2}$-free graph has VC-dimension at most $2$.
* `thm_bipartite_boundedVC_LB`: Theorem 5.5 — bipartite graphs of VC-dimension at most $2$ whose
  every 3-hop spanner has $\Omega(n^{3/2})$ edges (via the affine plane $AG(2, p)$).
-/

public section

namespace Papers.arxiv_2504_05861

open SimpleGraph

/-! ### 1. Shared Lower-Bound Utilities -/

/-- An affine line in `ℝ²`, defined by `a * p 0 + b * p 1 = c` with `(a, b) ≠ (0, 0)`. -/
def IsLine2D (L : Set (Fin 2 → ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ L = {p : Fin 2 → ℝ | a * p 0 + b * p 1 = c}

/-- Counting cross-edges of a finite `bipartiteGraph`. -/
lemma bipartiteGraph_edgeSet_ncard {U V : Type*} [Fintype U] [Fintype V]
    (R : U → V → Prop) [DecidableRel R] :
    (bipartiteGraph R).edgeSet.ncard =
      (((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset V)).filter fun p ↦ R p.1 p.2).card := by
  classical
  let S : Finset (U × V) :=
    ((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset V)).filter fun p ↦ R p.1 p.2
  let f : U × V → Sym2 (U ⊕ V) := fun p ↦ s(Sum.inl p.1, Sum.inr p.2)
  have hf_inj : Function.Injective f := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    simp only [f, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
      or_false] at h
    exact Prod.ext h.1 h.2
  have hEq : (bipartiteGraph R).edgeSet = (S.image f : Set (Sym2 (U ⊕ V))) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_image, S, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, f]
      constructor
      · intro hxy
        rcases x with u | v <;> rcases y with u' | v'
        · exact hxy.elim
        · exact ⟨(u, v'), hxy, rfl⟩
        · exact ⟨(u', v), hxy, Sym2.eq_swap⟩
        · exact hxy.elim
      · rintro ⟨⟨u, v⟩, huv, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv
  rw [hEq, Set.ncard_coe_finset, Finset.card_image_of_injective S hf_inj]

/-- Two distinct affine lines in `ℝ²` share at most one point. -/
lemma line2D_inter_subsingleton {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h1 : a₁ ≠ 0 ∨ b₁ ≠ 0) (h2 : a₂ ≠ 0 ∨ b₂ ≠ 0)
    (hne : ({p : Fin 2 → ℝ | a₁ * p 0 + b₁ * p 1 = c₁}) ≠
           ({p : Fin 2 → ℝ | a₂ * p 0 + b₂ * p 1 = c₂}))
    {p₁ p₂ : Fin 2 → ℝ}
    (hp₁₁ : a₁ * p₁ 0 + b₁ * p₁ 1 = c₁) (hp₁₂ : a₂ * p₁ 0 + b₂ * p₁ 1 = c₂)
    (hp₂₁ : a₁ * p₂ 0 + b₁ * p₂ 1 = c₁) (hp₂₂ : a₂ * p₂ 0 + b₂ * p₂ 1 = c₂) :
    p₁ = p₂ := by
  by_contra hp
  by_cases hd : a₁ * b₂ - a₂ * b₁ = 0
  · apply hne
    ext q
    change (a₁ * q 0 + b₁ * q 1 = c₁) ↔ (a₂ * q 0 + b₂ * q 1 = c₂)
    by_cases ha₁ : a₁ ≠ 0
    · have ha₂ : a₂ ≠ 0 := by
        intro h0
        rw [h0, zero_mul, sub_zero] at hd
        have hb₂ : b₂ = 0 := (mul_eq_zero.mp hd).resolve_left ha₁
        rcases h2 with h | h <;> contradiction
      have hb : b₂ = (a₂ / a₁) * b₁ := by field_simp [ha₁]; linarith
      have hc : c₂ = (a₂ / a₁) * c₁ := by
        rw [← hp₁₂, ← hp₁₁, hb]; field_simp [ha₁]
      constructor <;> intro hq
      · rw [hb, hc, ← hq]; field_simp [ha₁]
      · have hmul : (a₂ / a₁) * (a₁ * q 0 + b₁ * q 1) = (a₂ / a₁) * c₁ := by
          rw [← hc, ← hq, hb]; field_simp [ha₁]
        exact mul_left_cancel₀ (div_ne_zero ha₂ ha₁) hmul
    · push Not at ha₁
      have hb₁ : b₁ ≠ 0 := h1.resolve_left (not_not.mpr ha₁)
      have ha₂ : a₂ = 0 := by
        rw [ha₁, zero_mul, zero_sub, neg_eq_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_right hb₁
      have hb₂ : b₂ ≠ 0 := h2.resolve_left (not_not.mpr ha₂)
      have hc : c₂ = (b₂ / b₁) * c₁ := by
        rw [← hp₁₂, ← hp₁₁, ha₁, ha₂]; field_simp [hb₁]; ring
      constructor <;> intro hq
      · rw [ha₂, zero_mul, zero_add, hc]
        rw [ha₁, zero_mul, zero_add] at hq
        rw [← hq]; field_simp [hb₁]
      · rw [ha₁, zero_mul, zero_add]
        rw [ha₂, zero_mul, zero_add, hc] at hq
        have hmul : (b₂ / b₁) * (b₁ * q 1) = (b₂ / b₁) * c₁ := by
          rw [← hq]; field_simp [hb₁]
        exact mul_left_cancel₀ (div_ne_zero hb₂ hb₁) hmul
  · have h1' : a₁ * (p₁ 0 - p₂ 0) + b₁ * (p₁ 1 - p₂ 1) = 0 := by linarith
    have h2' : a₂ * (p₁ 0 - p₂ 0) + b₂ * (p₁ 1 - p₂ 1) = 0 := by linarith
    have dx : (a₁ * b₂ - a₂ * b₁) * (p₁ 0 - p₂ 0) = 0 := by
      linear_combination b₂ * h1' - b₁ * h2'
    have dy : (a₁ * b₂ - a₂ * b₁) * (p₁ 1 - p₂ 1) = 0 := by
      linear_combination -a₂ * h1' + a₁ * h2'
    have hx : p₁ 0 = p₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp dx).resolve_left hd)
    have hy : p₁ 1 = p₂ 1 := sub_eq_zero.mp ((mul_eq_zero.mp dy).resolve_left hd)
    apply hp
    ext i
    fin_cases i
    · exact hx
    · exact hy

/-- Every point of `convexHull ℝ (Set.range v)` satisfies `f x ≤ c` if all vertices do. -/
lemma convexHull_range_linear_le {d k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) {c : ℝ}
    (hv : ∀ i, f (v i) ≤ c) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ (Set.range v)) : f x ≤ c := by
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin d) | f y ≤ c} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change f (a • y₁ + b • y₂) ≤ c
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : f y₁ ≤ c := hy₁
    have h2 : f y₂ ≤ c := hy₂
    calc a * f y₁ + b * f y₂ ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]
  have hsub : Set.range v ⊆ {y : EuclideanSpace ℝ (Fin d) | f y ≤ c} := by
    rintro _ ⟨i, rfl⟩
    exact hv i
  exact convexHull_min hsub hconv hx

/-- Every point of `convexHull ℝ (Set.range v)` satisfies `c ≤ f x` if all vertices do. -/
lemma convexHull_range_le_linear {d k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) {c : ℝ}
    (hv : ∀ i, c ≤ f (v i)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ (Set.range v)) : c ≤ f x := by
  have h := convexHull_range_linear_le v (-f) (c := -c) (fun i ↦ by simpa using hv i) hx
  simpa using h

/-- Integer-coordinate Elekes point-line configuration of size `n ≥ 1` with at least
`(1 / 16 : ℝ) ^ (4 / 3) * n ^ (4 / 3)` incidences, distinct integer points, distinct integer
lines `A * x + B * y = C` with `(A, B) ≠ (0, 0)`, and non-proportional quadratic normal lifts. -/
theorem exists_elekes_int_grid (n : ℕ) (hn : 1 ≤ n) :
    ∃ (px py : Fin n → ℤ) (la lb lc : Fin n → ℤ),
      (∀ i₁ i₂, px i₁ = px i₂ → py i₁ = py i₂ → i₁ = i₂) ∧
      (∀ j, la j ≠ 0 ∨ lb j ≠ 0) ∧
      (∀ j₁ j₂,
        ({p : Fin 2 → ℝ | (la j₁ : ℝ) * p 0 + (lb j₁ : ℝ) * p 1 = (lc j₁ : ℝ)}) =
        ({p : Fin 2 → ℝ | (la j₂ : ℝ) * p 0 + (lb j₂ : ℝ) * p 1 = (lc j₂ : ℝ)}) →
        j₁ = j₂) ∧
      (∀ j₁ j₂ (s : ℝ), 0 < s →
        ((la j₂ : ℝ) ^ 2 = s * (la j₁ : ℝ) ^ 2) →
        (2 * (la j₂ : ℝ) * (lb j₂ : ℝ) = s * (2 * (la j₁ : ℝ) * (lb j₁ : ℝ))) →
        ((lb j₂ : ℝ) ^ 2 = s * (lb j₁ : ℝ) ^ 2) →
        (-2 * (la j₂ : ℝ) * (lc j₂ : ℝ) = s * (-2 * (la j₁ : ℝ) * (lc j₁ : ℝ))) →
        (-2 * (lb j₂ : ℝ) * (lc j₂ : ℝ) = s * (-2 * (lb j₁ : ℝ) * (lc j₁ : ℝ))) →
        j₁ = j₂) ∧
      ((1 / 16 : ℝ) ^ ((4 : ℝ) / 3)) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤
        ((((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun p ↦ la p.2 * px p.1 + lb p.2 * py p.1 = lc p.2).card : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ -1, fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ _ _; exact Subsingleton.elim i₁ i₂
    · intro _; right; norm_num
    · intro j₁ j₂ _; exact Subsingleton.elim j₁ j₂
    · intro j₁ j₂ _ _ _ _ _ _ _; exact Subsingleton.elim j₁ j₂
    · have hcard : (((Finset.univ : Finset (Fin 1)) ×ˢ (Finset.univ : Finset (Fin 1))).filter
          fun _ ↦ (0 : ℤ) * 0 + (-1) * 0 = 0).card = 1 := by decide
      rw [hcard]
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  · have hn2 : 2 ≤ n := by omega
    let Ppred : ℕ → Prop := fun j ↦ 2 * j ^ 3 ≤ n
    let k : ℕ := Nat.findGreatest Ppred n
    have hk_le : 2 * k ^ 3 ≤ n :=
      Nat.findGreatest_spec (P := Ppred) (m := 1) (by omega) (by dsimp [Ppred]; omega)
    have hk_pos : 1 ≤ k :=
      Nat.le_findGreatest (P := Ppred) (by omega) (by dsimp [Ppred]; omega)
    have hk_max : n < 2 * (k + 1) ^ 3 := by
      by_contra h
      push Not at h
      have hkn : k + 1 ≤ n := by
        have h1 : k + 1 ≤ (k + 1) ^ 3 := Nat.le_self_pow (by norm_num) (k + 1)
        omega
      have hle : k + 1 ≤ k := Nat.le_findGreatest (P := Ppred) hkn h
      omega
    have hn_le_16k3 : n ≤ 16 * k ^ 3 := by
      have h1 : (k + 1) ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : (2 * k) ^ 3 = 8 * k ^ 3 := by ring
      omega
    let px : Fin n → ℤ := fun i ↦
      if i.1 < 2 * k ^ 3 then ((i.1 / (2 * k ^ 2) : ℕ) : ℤ) else (i.1 : ℤ)
    let py : Fin n → ℤ := fun i ↦
      if i.1 < 2 * k ^ 3 then ((i.1 % (2 * k ^ 2) : ℕ) : ℤ) else -1
    let la : Fin n → ℤ := fun j ↦
      if j.1 < k ^ 3 then ((j.1 / k ^ 2 : ℕ) : ℤ) else 1
    let lb : Fin n → ℤ := fun j ↦
      if j.1 < k ^ 3 then -1 else 0
    let lc : Fin n → ℤ := fun j ↦
      if j.1 < k ^ 3 then -((j.1 % k ^ 2 : ℕ) : ℤ) else -((1 + j.1 : ℕ) : ℤ)
    have h2k2_pos : 0 < 2 * k ^ 2 := by positivity
    have hk2_pos : 0 < k ^ 2 := by positivity
    refine ⟨px, py, la, lb, lc, ?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hpx hpy
      by_cases h1 : i₁.1 < 2 * k ^ 3 <;> by_cases h2 : i₂.1 < 2 * k ^ 3
      · simp only [px, py, h1, h2, ↓reduceIte, Int.ofNat_inj] at hpx hpy
        apply Fin.ext
        rw [← Nat.div_add_mod i₁.1 (2 * k ^ 2), ← Nat.div_add_mod i₂.1 (2 * k ^ 2), hpx, hpy]
      · simp only [py, h1, h2, ↓reduceIte] at hpy; omega
      · simp only [py, h1, h2, ↓reduceIte] at hpy; omega
      · simp only [px, h1, h2, ↓reduceIte, Int.ofNat_inj] at hpx
        exact Fin.ext hpx
    · intro j
      by_cases hj : j.1 < k ^ 3
      · right; simp [lb, hj]
      · left; simp [la, hj]
    · intro j₁ j₂ hset
      have hmem : ∀ p : Fin 2 → ℝ,
          ((la j₁ : ℝ) * p 0 + (lb j₁ : ℝ) * p 1 = (lc j₁ : ℝ)) ↔
          ((la j₂ : ℝ) * p 0 + (lb j₂ : ℝ) * p 1 = (lc j₂ : ℝ)) := by
        intro p
        have := Set.ext_iff.mp hset p
        simpa using this
      by_cases h1 : j₁.1 < k ^ 3 <;> by_cases h2 : j₂.1 < k ^ 3
      · have h0 := (hmem ![0, ((j₁.1 % k ^ 2 : ℕ) : ℝ)]).mp (by
          simp only [la, lb, lc, h1, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Int.cast_neg, Int.cast_one, Int.cast_natCast]
          ring)
        have h1' := (hmem ![1, ((j₁.1 / k ^ 2 : ℕ) : ℝ) + ((j₁.1 % k ^ 2 : ℕ) : ℝ)]).mp (by
          simp only [la, lb, lc, h1, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Int.cast_neg, Int.cast_one, Int.cast_natCast]
          ring)
        simp only [la, lb, lc, h2, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_neg, Int.cast_one, Int.cast_natCast] at h0 h1'
        have hmod_r : ((j₁.1 % k ^ 2 : ℕ) : ℝ) = ((j₂.1 % k ^ 2 : ℕ) : ℝ) := by linarith
        have hdiv_r : ((j₁.1 / k ^ 2 : ℕ) : ℝ) = ((j₂.1 / k ^ 2 : ℕ) : ℝ) := by linarith
        have hmod : j₁.1 % k ^ 2 = j₂.1 % k ^ 2 := Nat.cast_injective hmod_r
        have hdiv : j₁.1 / k ^ 2 = j₂.1 / k ^ 2 := Nat.cast_injective hdiv_r
        apply Fin.ext
        rw [← Nat.div_add_mod j₁.1 (k ^ 2), ← Nat.div_add_mod j₂.1 (k ^ 2), hdiv, hmod]
      · have h0 := (hmem ![0, ((j₁.1 % k ^ 2 : ℕ) : ℝ)]).mp (by
          simp only [la, lb, lc, h1, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Int.cast_neg, Int.cast_one, Int.cast_natCast]
          ring)
        simp only [la, lb, lc, h2, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_natCast, mul_zero] at h0
        have : (0 : ℝ) < ((1 + j₂.1 : ℕ) : ℝ) := by positivity
        linarith
      · have h0 := (hmem ![0, ((j₂.1 % k ^ 2 : ℕ) : ℝ)]).mpr (by
          simp only [la, lb, lc, h2, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Int.cast_neg, Int.cast_one, Int.cast_natCast]
          ring)
        simp only [la, lb, lc, h1, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_natCast, mul_zero] at h0
        have : (0 : ℝ) < ((1 + j₁.1 : ℕ) : ℝ) := by positivity
        linarith
      · have h0 := (hmem ![-((1 + j₁.1 : ℕ) : ℝ), 0]).mp (by
          simp only [la, lb, lc, h1, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_natCast]
          ring)
        simp only [la, lb, lc, h2, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_natCast,
          one_mul, mul_zero, add_zero, neg_inj] at h0
        have hnat : 1 + j₁.1 = 1 + j₂.1 := Nat.cast_injective h0
        exact Fin.ext (by omega)
    · intro j₁ j₂ s _ hA2 hAB hB2 hAC hBC
      by_cases h1 : j₁.1 < k ^ 3 <;> by_cases h2 : j₂.1 < k ^ 3
      · simp only [la, lb, lc, h1, h2, ↓reduceIte, Int.cast_neg, Int.cast_one,
          Int.cast_natCast] at hAB hB2 hBC
        have hs1 : s = 1 := by linarith
        subst hs1
        have hdiv_r : ((j₁.1 / k ^ 2 : ℕ) : ℝ) = ((j₂.1 / k ^ 2 : ℕ) : ℝ) := by linarith
        have hmod_r : ((j₁.1 % k ^ 2 : ℕ) : ℝ) = ((j₂.1 % k ^ 2 : ℕ) : ℝ) := by linarith
        have hdiv : j₁.1 / k ^ 2 = j₂.1 / k ^ 2 := Nat.cast_injective hdiv_r
        have hmod : j₁.1 % k ^ 2 = j₂.1 % k ^ 2 := Nat.cast_injective hmod_r
        apply Fin.ext
        rw [← Nat.div_add_mod j₁.1 (k ^ 2), ← Nat.div_add_mod j₂.1 (k ^ 2), hdiv, hmod]
      · simp only [lb, h1, h2, ↓reduceIte, Int.cast_neg, Int.cast_one, Int.cast_zero] at hB2
        linarith
      · simp only [lb, h1, h2, ↓reduceIte, Int.cast_neg, Int.cast_one, Int.cast_zero] at hB2
        linarith
      · simp only [la, lc, h1, h2, ↓reduceIte, Int.cast_one, Int.cast_neg,
          Int.cast_natCast] at hA2 hAC
        have hs1 : s = 1 := by linarith
        subst hs1
        have heq_r : ((1 + j₁.1 : ℕ) : ℝ) = ((1 + j₂.1 : ℕ) : ℝ) := by linarith
        have hnat : 1 + j₁.1 = 1 + j₂.1 := Nat.cast_injective heq_r
        exact Fin.ext (by omega)
    · let T := (Finset.univ : Finset (Fin k × Fin k × Fin (k ^ 2)))
      let incSet := (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        fun p ↦ la p.2 * px p.1 + lb p.2 * py p.1 = lc p.2)
      have hmx_lt : ∀ (x m : Fin k) (c : Fin (k ^ 2)), m.1 * x.1 + c.1 < 2 * k ^ 2 := by
        intro x m c
        have h1 : m.1 * x.1 < k ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt m.2 x.2
        omega
      let embed : Fin k × Fin k × Fin (k ^ 2) → Fin n × Fin n := fun ⟨x, m, c⟩ ↦
        (⟨(2 * k ^ 2) * x.1 + (m.1 * x.1 + c.1), by
            have hmx := hmx_lt x m c
            have hx1 : x.1 + 1 ≤ k := x.2
            have h2 : (2 * k ^ 2) * x.1 + (m.1 * x.1 + c.1) < 2 * k ^ 3 := by
              calc (2 * k ^ 2) * x.1 + (m.1 * x.1 + c.1)
                  < (2 * k ^ 2) * x.1 + 2 * k ^ 2 := by omega
                _ = (2 * k ^ 2) * (x.1 + 1) := by ring
                _ ≤ (2 * k ^ 2) * k := Nat.mul_le_mul_left _ hx1
                _ = 2 * k ^ 3 := by ring
            omega⟩,
         ⟨k ^ 2 * m.1 + c.1, by
            have hm1 : m.1 + 1 ≤ k := m.2
            have hlt : k ^ 2 * m.1 + c.1 < k ^ 3 := by
              calc k ^ 2 * m.1 + c.1 < k ^ 2 * m.1 + k ^ 2 := by omega
                _ = k ^ 2 * (m.1 + 1) := by ring
                _ ≤ k ^ 2 * k := Nat.mul_le_mul_left _ hm1
                _ = k ^ 3 := by ring
            omega⟩)
      have hembed_mem : ∀ t ∈ T, embed t ∈ incSet := by
        rintro ⟨x, m, c⟩ _
        simp only [incSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        have hmx := hmx_lt x m c
        have hi_lt : (embed (x, m, c)).1.1 < 2 * k ^ 3 := by
          change (2 * k ^ 2) * x.1 + (m.1 * x.1 + c.1) < 2 * k ^ 3
          have hx1 : x.1 + 1 ≤ k := x.2
          calc (2 * k ^ 2) * x.1 + (m.1 * x.1 + c.1)
              < (2 * k ^ 2) * x.1 + 2 * k ^ 2 := by omega
            _ = (2 * k ^ 2) * (x.1 + 1) := by ring
            _ ≤ (2 * k ^ 2) * k := Nat.mul_le_mul_left _ hx1
            _ = 2 * k ^ 3 := by ring
        have hj_lt : (embed (x, m, c)).2.1 < k ^ 3 := by
          change k ^ 2 * m.1 + c.1 < k ^ 3
          have hm1 : m.1 + 1 ≤ k := m.2
          calc k ^ 2 * m.1 + c.1 < k ^ 2 * m.1 + k ^ 2 := by omega
            _ = k ^ 2 * (m.1 + 1) := by ring
            _ ≤ k ^ 2 * k := Nat.mul_le_mul_left _ hm1
            _ = k ^ 3 := by ring
        have hdiv1 : ((2 * k ^ 2) * x.1 + (m.1 * x.1 + c.1)) / (2 * k ^ 2) = x.1 := by
          rw [Nat.mul_add_div h2k2_pos, Nat.div_eq_of_lt hmx, add_zero]
        have hmod1 : ((2 * k ^ 2) * x.1 + (m.1 * x.1 + c.1)) % (2 * k ^ 2) = m.1 * x.1 + c.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmx]
        have hdiv2 : (k ^ 2 * m.1 + c.1) / k ^ 2 = m.1 := by
          rw [Nat.mul_add_div hk2_pos, Nat.div_eq_of_lt c.2, add_zero]
        have hmod2 : (k ^ 2 * m.1 + c.1) % k ^ 2 = c.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
        simp only [px, py, la, lb, lc, hi_lt, hj_lt, ↓reduceIte]
        change ((k ^ 2 * m.1 + c.1) / k ^ 2 : ℕ) *
            (((2 * k ^ 2) * x.1 + (m.1 * x.1 + c.1)) / (2 * k ^ 2) : ℕ) +
            (-1) * (((2 * k ^ 2) * x.1 + (m.1 * x.1 + c.1)) % (2 * k ^ 2) : ℕ) =
          -(((k ^ 2 * m.1 + c.1) % k ^ 2 : ℕ) : ℤ)
        rw [hdiv1, hmod1, hdiv2, hmod2]
        push_cast
        ring
      have hembed_inj : Set.InjOn embed T := by
        rintro ⟨x₁, m₁, c₁⟩ _ ⟨x₂, m₂, c₂⟩ _ heq
        have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq
        have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.1) heq
        dsimp only [embed] at h1 h2
        have hm1 := hmx_lt x₁ m₁ c₁
        have hm2 := hmx_lt x₂ m₂ c₂
        have hx : x₁.1 = x₂.1 := by
          have := congrArg (· / (2 * k ^ 2)) h1
          rwa [Nat.mul_add_div h2k2_pos, Nat.div_eq_of_lt hm1, add_zero,
               Nat.mul_add_div h2k2_pos, Nat.div_eq_of_lt hm2, add_zero] at this
        have hm : m₁.1 = m₂.1 := by
          have := congrArg (· / k ^ 2) h2
          rwa [Nat.mul_add_div hk2_pos, Nat.div_eq_of_lt c₁.2, add_zero,
               Nat.mul_add_div hk2_pos, Nat.div_eq_of_lt c₂.2, add_zero] at this
        have hc : c₁.1 = c₂.1 := by
          have := congrArg (· % k ^ 2) h2
          rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt c₁.2,
               Nat.mul_add_mod, Nat.mod_eq_of_lt c₂.2] at this
        exact Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hm) (Fin.ext hc))
      have hcard_ge : k ^ 4 ≤ incSet.card := by
        calc k ^ 4 = T.card := by simp [T]; ring
          _ ≤ incSet.card := Finset.card_le_card_of_injOn embed hembed_mem hembed_inj
      have hk4_r : ((1 / 16 : ℝ) ^ ((4 : ℝ) / 3)) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (k ^ 4 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
        have hbase : (1 / 16 : ℝ) * (n : ℝ) ≤ (k : ℝ) ^ 3 := by
          have : (n : ℝ) ≤ 16 * (k : ℝ) ^ 3 := by exact_mod_cast hn_le_16k3
          linarith
        calc ((1 / 16 : ℝ) * (n : ℝ)) ^ ((4 : ℝ) / 3)
            ≤ ((k : ℝ) ^ 3) ^ ((4 : ℝ) / 3) :=
              Real.rpow_le_rpow (by positivity) hbase (by norm_num)
          _ = ((k : ℝ) ^ (3 : ℝ)) ^ ((4 : ℝ) / 3) := by norm_cast
          _ = (k : ℝ) ^ ((3 : ℝ) * ((4 : ℝ) / 3)) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg k)]
          _ = (k : ℝ) ^ (4 : ℝ) := by norm_num
          _ = (k ^ 4 : ℝ) := by norm_cast
      exact hk4_r.trans (by exact_mod_cast hcard_ge)

/-! ### 2. Lemma 5.3(a): Points and Lines in `ℝ²` -/

/-- **Lemma 5.3(a)** (`lem:K22`, `main.tex:849`): there exists a constant `c > 0` such that for
every `n ≥ 1`, there exist `n` distinct points and `n` distinct lines in `ℝ²` whose incidence graph
is `K_{2,2}`-free and has at least `c * n^{4/3}` edges. -/
theorem lem_K22_a :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (P : Fin n → (Fin 2 → ℝ)) (L : Fin n → Set (Fin 2 → ℝ)),
        Function.Injective P ∧ Function.Injective L ∧
        (∀ j, IsLine2D (L j)) ∧
        IsK22Free (incidenceGraph P L) ∧
        c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ ((incidenceGraph P L).edgeSet.ncard : ℝ) := by
  refine ⟨(1 / 16 : ℝ) ^ ((4 : ℝ) / 3), by positivity, fun n hn ↦ ?_⟩
  obtain ⟨px, py, la, lb, lc, hp_inj, hne0, hL_inj, _, hinc⟩ := exists_elekes_int_grid n hn
  let P : Fin n → (Fin 2 → ℝ) := fun i ↦ ![(px i : ℝ), (py i : ℝ)]
  let L : Fin n → Set (Fin 2 → ℝ) := fun j ↦
    {p : Fin 2 → ℝ | (la j : ℝ) * p 0 + (lb j : ℝ) * p 1 = (lc j : ℝ)}
  refine ⟨P, L, ?_, hL_inj, ?_, ?_, ?_⟩
  · intro i₁ i₂ h
    have h0 : (px i₁ : ℝ) = (px i₂ : ℝ) := congrFun h 0
    have h1 : (py i₁ : ℝ) = (py i₂ : ℝ) := congrFun h 1
    exact hp_inj i₁ i₂ (Int.cast_injective h0) (Int.cast_injective h1)
  · intro j
    refine ⟨(la j : ℝ), (lb j : ℝ), (lc j : ℝ), ?_, rfl⟩
    rcases hne0 j with h | h
    · left; exact Int.cast_ne_zero.mpr h
    · right; exact Int.cast_ne_zero.mpr h
  · rw [incidenceGraph_eq_bipartiteGraph, isK22Free_bipartiteGraph_iff]
    intro i₁ i₂ j₁ j₂ hi hj h11 h12 h21 h22
    have hLne : L j₁ ≠ L j₂ := fun h ↦ hj (hL_inj j₁ j₂ h)
    have h1nz : (la j₁ : ℝ) ≠ 0 ∨ (lb j₁ : ℝ) ≠ 0 :=
      (hne0 j₁).elim (fun h ↦ Or.inl (Int.cast_ne_zero.mpr h))
        (fun h ↦ Or.inr (Int.cast_ne_zero.mpr h))
    have h2nz : (la j₂ : ℝ) ≠ 0 ∨ (lb j₂ : ℝ) ≠ 0 :=
      (hne0 j₂).elim (fun h ↦ Or.inl (Int.cast_ne_zero.mpr h))
        (fun h ↦ Or.inr (Int.cast_ne_zero.mpr h))
    have hpeq := line2D_inter_subsingleton h1nz h2nz hLne h11 h12 h21 h22
    have h0 : (px i₁ : ℝ) = (px i₂ : ℝ) := congrFun hpeq 0
    have h1 : (py i₁ : ℝ) = (py i₂ : ℝ) := congrFun hpeq 1
    exact hi (hp_inj i₁ i₂ (Int.cast_injective h0) (Int.cast_injective h1))
  · classical
    rw [incidenceGraph_eq_bipartiteGraph, bipartiteGraph_edgeSet_ncard]
    have hfilt :
        (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun p ↦ P p.1 ∈ L p.2) =
        (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun p ↦ la p.2 * px p.1 + lb p.2 * py p.1 = lc p.2) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      change ((la j : ℝ) * (px i : ℝ) + (lb j : ℝ) * (py i : ℝ) = (lc j : ℝ)) ↔
        la j * px i + lb j * py i = lc j
      exact_mod_cast Iff.rfl
    rw [hfilt]
    exact hinc

/-! ### 3. Lemma 5.3(b): 3D Thin Tetrahedra -/

/-- Helper: constructing a point of `EuclideanSpace ℝ (Fin 3)` from three coordinates. -/
private abbrev mkE3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

private lemma redTet_bounds {x₀ y₀ H ε : ℝ} (hH : 0 ≤ H) (hε : 0 ≤ ε)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ geomSimplex ![mkE3 x₀ y₀ 0, mkE3 x₀ y₀ H, mkE3 (x₀ + ε) y₀ 0, mkE3 x₀ (y₀ + ε) 0]) :
    x₀ ≤ x 0 ∧ x 0 ≤ x₀ + ε ∧ y₀ ≤ x 1 ∧ x 1 ≤ y₀ + ε ∧ 0 ≤ x 2 := by
  let pX : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap
  let pY : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (EuclideanSpace.proj 1).toLinearMap
  let pZ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (EuclideanSpace.proj 2).toLinearMap
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact convexHull_range_le_linear _ pX
      (fun r ↦ by fin_cases r <;> simp [pX, mkE3, hε]) hx
  · exact convexHull_range_linear_le _ pX
      (fun r ↦ by fin_cases r <;> simp [pX, mkE3] <;> linarith) hx
  · exact convexHull_range_le_linear _ pY
      (fun r ↦ by fin_cases r <;> simp [pY, mkE3, hε]) hx
  · exact convexHull_range_linear_le _ pY
      (fun r ↦ by fin_cases r <;> simp [pY, mkE3] <;> linarith) hx
  · exact convexHull_range_le_linear _ pZ
      (fun r ↦ by fin_cases r <;> simp [pZ, mkE3, hH]) hx

private lemma blueTet_bounds {ux uy vx vy zj a b c δx δy : ℝ}
    (hu : a * ux + b * uy = c) (hv : a * vx + b * vy = c)
    (hδ : a * (ux + δx) + b * (uy + δy) = c + 1 / 10)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ geomSimplex ![mkE3 ux uy zj, mkE3 vx vy zj, mkE3 ux uy (zj + 1 / 4),
      mkE3 (ux + δx) (uy + δy) zj]) :
    zj ≤ x 2 ∧ x 2 ≤ zj + 1 / 4 ∧ c ≤ a * x 0 + b * x 1 ∧ a * x 0 + b * x 1 ≤ c + 1 / 10 := by
  let pX : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap
  let pY : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (EuclideanSpace.proj 1).toLinearMap
  let pZ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (EuclideanSpace.proj 2).toLinearMap
  let lin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := a • pX + b • pY
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact convexHull_range_le_linear _ pZ
      (fun r ↦ by fin_cases r <;> simp [pZ, mkE3]) hx
  · exact convexHull_range_linear_le _ pZ
      (fun r ↦ by fin_cases r <;> simp [pZ, mkE3]) hx
  · exact convexHull_range_le_linear _ lin
      (fun r ↦ by fin_cases r <;> simp [lin, pX, pY, mkE3] <;> linarith) hx
  · exact convexHull_range_linear_le _ lin
      (fun r ↦ by fin_cases r <;> simp [lin, pX, pY, mkE3] <;> linarith) hx

private lemma extraTet_bounds {z0 : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ geomSimplex ![mkE3 0 0 z0, mkE3 1 0 z0, mkE3 0 1 z0, mkE3 0 0 (z0 - 1 / 4)]) :
    z0 - 1 / 4 ≤ x 2 ∧ x 2 ≤ z0 := by
  let pZ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (EuclideanSpace.proj 2).toLinearMap
  refine ⟨?_, ?_⟩
  · exact convexHull_range_le_linear _ pZ
      (fun r ↦ by fin_cases r <;> simp [pZ, mkE3]) hx
  · exact convexHull_range_linear_le _ pZ
      (fun r ↦ by fin_cases r <;> simp [pZ, mkE3]) hx

/-- **Lemma 5.3(b)** (`lem:K22`, `main.tex:850`): there exists a constant `c > 0` such that for
every `n ≥ 2`, there exist `n` tetrahedra in `ℝ³` whose intersection graph is bipartite,
`K_{2,2}`-free, and has at least `c * n^{4/3}` edges. -/
theorem lem_K22_b :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (T : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
        (verts : Fin n → Fin 4 → EuclideanSpace ℝ (Fin 3)),
        Function.Injective T ∧
        (∀ i, T i = geomSimplex (verts i)) ∧
        (∃ color : Fin n → Bool, ∀ i j, (intersectionGraph T).Adj i j → color i ≠ color j) ∧
        IsK22Free (intersectionGraph T) ∧
        c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ ((intersectionGraph T).edgeSet.ncard : ℝ) := by
  refine ⟨(1 / 48 : ℝ) ^ ((4 : ℝ) / 3), by positivity, fun n hn ↦ ?_⟩
  let m : ℕ := n / 2
  have hm_pos : 1 ≤ m := by omega
  obtain ⟨px, py, la, lb, lc, hp_inj, hne0, hL_inj, _, hinc⟩ := exists_elekes_int_grid m hm_pos
  let R : ℝ := (Finset.univ.sup fun i : Fin m ↦ (px i).natAbs + (py i).natAbs : ℕ) + 2
  have hR_pos : 0 < R := by positivity
  have hpx_le : ∀ i : Fin m, |(px i : ℝ)| ≤ R - 1 := by
    intro i
    have h1 : (px i).natAbs ≤ Finset.univ.sup fun i' : Fin m ↦
        (px i').natAbs + (py i').natAbs :=
      le_trans (Nat.le_add_right _ _)
        (Finset.le_sup (f := fun i' : Fin m ↦ (px i').natAbs + (py i').natAbs)
          (Finset.mem_univ i))
    have h2 : |(px i : ℝ)| = ((px i).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [h2]; dsimp only [R]; have : ((px i).natAbs : ℝ) ≤ _ := Nat.cast_le.mpr h1; linarith
  have hpy_le : ∀ i : Fin m, |(py i : ℝ)| ≤ R - 1 := by
    intro i
    have h1 : (py i).natAbs ≤ Finset.univ.sup fun i' : Fin m ↦
        (px i').natAbs + (py i').natAbs :=
      le_trans (Nat.le_add_left _ _)
        (Finset.le_sup (f := fun i' : Fin m ↦ (px i').natAbs + (py i').natAbs)
          (Finset.mem_univ i))
    have h2 : |(py i : ℝ)| = ((py i).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [h2]; dsimp only [R]; have : ((py i).natAbs : ℝ) ≤ _ := Nat.cast_le.mpr h1; linarith
  let Amax : ℝ := (Finset.univ.sup fun j : Fin m ↦ (la j).natAbs + (lb j).natAbs : ℕ) + 1
  have hAmax_pos : 0 < Amax := by positivity
  let ε : ℝ := 1 / (10 * Amax)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 4 := by
    have hA1 : (1 : ℝ) ≤ Amax := by
      dsimp only [Amax]
      linarith [Nat.cast_nonneg (α := ℝ)
        (Finset.univ.sup fun j : Fin m ↦ (la j).natAbs + (lb j).natAbs)]
    dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hAB_le : ∀ j : Fin m, |(la j : ℝ)| + |(lb j : ℝ)| ≤ Amax := by
    intro j
    have h1 : (la j).natAbs + (lb j).natAbs ≤ Finset.univ.sup fun j' : Fin m ↦
        (la j').natAbs + (lb j').natAbs :=
      Finset.le_sup (f := fun j' : Fin m ↦ (la j').natAbs + (lb j').natAbs) (Finset.mem_univ j)
    have ha : |(la j : ℝ)| = ((la j).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hb : |(lb j : ℝ)| = ((lb j).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [ha, hb]; dsimp only [Amax]
    have : (((la j).natAbs + (lb j).natAbs : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h1
    push_cast at this; linarith
  let norm2 : Fin m → ℝ := fun j ↦ (la j : ℝ) ^ 2 + (lb j : ℝ) ^ 2
  have hnorm2_pos : ∀ j : Fin m, 0 < norm2 j := by
    intro j
    rcases hne0 j with h | h
    · have : (la j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h; dsimp only [norm2]; positivity
    · have : (lb j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h; dsimp only [norm2]; positivity
  let ujx : Fin m → ℝ := fun j ↦
    (lc j : ℝ) * (la j : ℝ) / norm2 j - (2 * R + |(lc j : ℝ)| + 1) * (-(lb j : ℝ))
  let ujy : Fin m → ℝ := fun j ↦
    (lc j : ℝ) * (lb j : ℝ) / norm2 j - (2 * R + |(lc j : ℝ)| + 1) * (la j : ℝ)
  let vjx : Fin m → ℝ := fun j ↦
    (lc j : ℝ) * (la j : ℝ) / norm2 j + (2 * R + |(lc j : ℝ)| + 1) * (-(lb j : ℝ))
  let vjy : Fin m → ℝ := fun j ↦
    (lc j : ℝ) * (lb j : ℝ) / norm2 j + (2 * R + |(lc j : ℝ)| + 1) * (la j : ℝ)
  have hseg_cover : ∀ (i j : Fin m), la j * px i + lb j * py i = lc j →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        (px i : ℝ) = (1 - t) * ujx j + t * vjx j ∧
        (py i : ℝ) = (1 - t) * ujy j + t * vjy j := by
    intro i j hinc_ij
    have hinc_r : (la j : ℝ) * (px i : ℝ) + (lb j : ℝ) * (py i : ℝ) = (lc j : ℝ) := by
      exact_mod_cast hinc_ij
    set S := 2 * R + |(lc j : ℝ)| + 1
    have hS_pos : 0 < S := by positivity
    set s := (-(lb j : ℝ) * (px i : ℝ) + (la j : ℝ) * (py i : ℝ)) / norm2 j
    have hnorm : norm2 j ≠ 0 := (hnorm2_pos j).ne'
    have hpx_eq : (px i : ℝ) = (lc j : ℝ) * (la j : ℝ) / norm2 j + s * (-(lb j : ℝ)) := by
      dsimp only [s, norm2] at *
      field_simp [hnorm]
      linear_combination (la j : ℝ) * hinc_r
    have hpy_eq : (py i : ℝ) = (lc j : ℝ) * (lb j : ℝ) / norm2 j + s * (la j : ℝ) := by
      dsimp only [s, norm2] at *
      field_simp [hnorm]
      linear_combination (lb j : ℝ) * hinc_r
    have hs_abs : |s| ≤ S := by
      have hnum : |-(lb j : ℝ) * (px i : ℝ) + (la j : ℝ) * (py i : ℝ)| ≤
          (|(lb j : ℝ)| + |(la j : ℝ)|) * R := by
        calc |-(lb j : ℝ) * (px i : ℝ) + (la j : ℝ) * (py i : ℝ)|
            ≤ |-(lb j : ℝ) * (px i : ℝ)| + |(la j : ℝ) * (py i : ℝ)| := abs_add_le _ _
          _ = |(lb j : ℝ)| * |(px i : ℝ)| + |(la j : ℝ)| * |(py i : ℝ)| := by
              rw [abs_mul, abs_neg, abs_mul]
          _ ≤ |(lb j : ℝ)| * R + |(la j : ℝ)| * R := by
              nlinarith [hpx_le i, hpy_le i, abs_nonneg (la j : ℝ), abs_nonneg (lb j : ℝ)]
          _ = (|(lb j : ℝ)| + |(la j : ℝ)|) * R := by ring
      have hAB_le_norm2 : |(lb j : ℝ)| + |(la j : ℝ)| ≤ 2 * norm2 j := by
        have ha' : |(la j : ℝ)| ≤ (la j : ℝ) ^ 2 := by
          have : (la j).natAbs ≤ (la j).natAbs * (la j).natAbs := Nat.le_mul_self _
          have hcast : ((la j).natAbs : ℝ) ≤ ((la j).natAbs : ℝ) ^ 2 := by
            rw [sq]; exact_mod_cast this
          have habs : |(la j : ℝ)| = ((la j).natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [habs, ← sq_abs, habs]; exact hcast
        have hb' : |(lb j : ℝ)| ≤ (lb j : ℝ) ^ 2 := by
          have : (lb j).natAbs ≤ (lb j).natAbs * (lb j).natAbs := Nat.le_mul_self _
          have hcast : ((lb j).natAbs : ℝ) ≤ ((lb j).natAbs : ℝ) ^ 2 := by
            rw [sq]; exact_mod_cast this
          have habs : |(lb j : ℝ)| = ((lb j).natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [habs, ← sq_abs, habs]; exact hcast
        dsimp only [norm2]; nlinarith [sq_nonneg (la j : ℝ), sq_nonneg (lb j : ℝ)]
      rw [abs_div, abs_of_pos (hnorm2_pos j), div_le_iff₀ (hnorm2_pos j)]
      calc |-(lb j : ℝ) * (px i : ℝ) + (la j : ℝ) * (py i : ℝ)|
          ≤ (|(lb j : ℝ)| + |(la j : ℝ)|) * R := hnum
        _ ≤ (2 * norm2 j) * R := by nlinarith
        _ = (2 * R) * norm2 j := by ring
        _ ≤ S * norm2 j := by nlinarith [hnorm2_pos j, abs_nonneg (lc j : ℝ)]
    have hs_bounds := abs_le.mp hs_abs
    refine ⟨(s + S) / (2 * S), div_nonneg (by linarith) (by positivity), ?_, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · dsimp only [ujx, vjx]; rw [hpx_eq]; field_simp [hS_pos.ne']; ring
    · dsimp only [ujy, vjy]; rw [hpy_eq]; field_simp [hS_pos.ne']; ring
  let η : Fin m → ℝ := fun j ↦ 1 / (10 * norm2 j)
  let verts : Fin n → Fin 4 → EuclideanSpace ℝ (Fin 3) := fun idx ↦
    if h1 : idx.1 < m then
      let i : Fin m := ⟨idx.1, h1⟩
      ![mkE3 (px i : ℝ) (py i : ℝ) 0,
        mkE3 (px i : ℝ) (py i : ℝ) (m + 1 : ℝ),
        mkE3 ((px i : ℝ) + ε) (py i : ℝ) 0,
        mkE3 (px i : ℝ) ((py i : ℝ) + ε) 0]
    else if h2 : idx.1 < 2 * m then
      let j : Fin m := ⟨idx.1 - m, by omega⟩
      let zj : ℝ := (j.1 : ℝ) + 1
      ![mkE3 (ujx j) (ujy j) zj,
        mkE3 (vjx j) (vjy j) zj,
        mkE3 (ujx j) (ujy j) (zj + 1 / 4),
        mkE3 (ujx j + η j * (la j : ℝ)) (ujy j + η j * (lb j : ℝ)) zj]
    else
      let z0 : ℝ := -((idx.1 + 5 : ℕ) : ℝ)
      ![mkE3 0 0 z0, mkE3 1 0 z0, mkE3 0 1 z0, mkE3 0 0 (z0 - 1 / 4)]
  let T : Fin n → Set (EuclideanSpace ℝ (Fin 3)) := fun idx ↦ geomSimplex (verts idx)
  have hred_bounds : ∀ (idx : Fin n) (h1 : idx.1 < m) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ T idx →
      (px ⟨idx.1, h1⟩ : ℝ) ≤ x 0 ∧ x 0 ≤ (px ⟨idx.1, h1⟩ : ℝ) + ε ∧
      (py ⟨idx.1, h1⟩ : ℝ) ≤ x 1 ∧ x 1 ≤ (py ⟨idx.1, h1⟩ : ℝ) + ε ∧
      0 ≤ x 2 := by
    intro idx h1 x hx
    have hx' : x ∈ geomSimplex ![mkE3 (px ⟨idx.1, h1⟩ : ℝ) (py ⟨idx.1, h1⟩ : ℝ) 0,
        mkE3 (px ⟨idx.1, h1⟩ : ℝ) (py ⟨idx.1, h1⟩ : ℝ) (m + 1 : ℝ),
        mkE3 ((px ⟨idx.1, h1⟩ : ℝ) + ε) (py ⟨idx.1, h1⟩ : ℝ) 0,
        mkE3 (px ⟨idx.1, h1⟩ : ℝ) ((py ⟨idx.1, h1⟩ : ℝ) + ε) 0] := by
      simpa [T, verts, h1] using hx
    exact redTet_bounds (by positivity) hε_pos.le hx'
  have hblue_bounds : ∀ (idx : Fin n) (h1 : ¬ idx.1 < m) (h2 : idx.1 < 2 * m)
      (x : EuclideanSpace ℝ (Fin 3)), x ∈ T idx →
      ((idx.1 - m : ℕ) : ℝ) + 1 ≤ x 2 ∧ x 2 ≤ ((idx.1 - m : ℕ) : ℝ) + 5 / 4 ∧
      (lc ⟨idx.1 - m, by omega⟩ : ℝ) ≤
        (la ⟨idx.1 - m, by omega⟩ : ℝ) * x 0 + (lb ⟨idx.1 - m, by omega⟩ : ℝ) * x 1 ∧
      (la ⟨idx.1 - m, by omega⟩ : ℝ) * x 0 + (lb ⟨idx.1 - m, by omega⟩ : ℝ) * x 1 ≤
        (lc ⟨idx.1 - m, by omega⟩ : ℝ) + 1 / 10 := by
    intro idx h1 h2 x hx
    let j : Fin m := ⟨idx.1 - m, by omega⟩
    have hnorm : norm2 j ≠ 0 := (hnorm2_pos j).ne'
    have hu_eq : (la j : ℝ) * ujx j + (lb j : ℝ) * ujy j = (lc j : ℝ) := by
      dsimp only [ujx, ujy, norm2] at *; field_simp [hnorm]; ring
    have hv_eq : (la j : ℝ) * vjx j + (lb j : ℝ) * vjy j = (lc j : ℝ) := by
      dsimp only [vjx, vjy, norm2] at *; field_simp [hnorm]; ring
    have hη_eq : (la j : ℝ) * (ujx j + η j * (la j : ℝ)) +
        (lb j : ℝ) * (ujy j + η j * (lb j : ℝ)) = (lc j : ℝ) + 1 / 10 := by
      have : (la j : ℝ) * (η j * (la j : ℝ)) + (lb j : ℝ) * (η j * (lb j : ℝ)) = 1 / 10 := by
        dsimp only [η, norm2] at *; field_simp [hnorm]
      linarith
    have hx' : x ∈ geomSimplex ![mkE3 (ujx j) (ujy j) ((j.1 : ℝ) + 1),
        mkE3 (vjx j) (vjy j) ((j.1 : ℝ) + 1),
        mkE3 (ujx j) (ujy j) (((j.1 : ℝ) + 1) + 1 / 4),
        mkE3 (ujx j + η j * (la j : ℝ)) (ujy j + η j * (lb j : ℝ)) ((j.1 : ℝ) + 1)] := by
      simpa [T, verts, h1, h2, j] using hx
    have hb := blueTet_bounds hu_eq hv_eq hη_eq hx'
    exact ⟨hb.1, by linarith only [hb.2.1], hb.2.2.1, hb.2.2.2⟩
  have hextra_bounds : ∀ (idx : Fin n) (h1 : ¬ idx.1 < m) (h2 : ¬ idx.1 < 2 * m)
      (x : EuclideanSpace ℝ (Fin 3)), x ∈ T idx →
      -((idx.1 + 5 : ℕ) : ℝ) - 1 / 4 ≤ x 2 ∧ x 2 ≤ -((idx.1 + 5 : ℕ) : ℝ) := by
    intro idx h1 h2 x hx
    have hx' : x ∈ geomSimplex ![mkE3 0 0 (-((idx.1 + 5 : ℕ) : ℝ)),
        mkE3 1 0 (-((idx.1 + 5 : ℕ) : ℝ)), mkE3 0 1 (-((idx.1 + 5 : ℕ) : ℝ)),
        mkE3 0 0 (-((idx.1 + 5 : ℕ) : ℝ) - 1 / 4)] := by
      simpa [T, verts, h1, h2] using hx
    exact extraTet_bounds hx'
  have hred_disj : ∀ (k₁ k₂ : Fin n) (h1 : k₁.1 < m) (h2 : k₂.1 < m),
      k₁ ≠ k₂ → Disjoint (T k₁) (T k₂) := by
    intro k₁ k₂ h1 h2 hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have b₁ := hred_bounds k₁ h1 x hx₁
    have b₂ := hred_bounds k₂ h2 x hx₂
    have hpx_eq : px ⟨k₁.1, h1⟩ = px ⟨k₂.1, h2⟩ := by
      have h1' : -(1 : ℝ) < (px ⟨k₁.1, h1⟩ : ℝ) - (px ⟨k₂.1, h2⟩ : ℝ) := by linarith
      have h2' : (px ⟨k₁.1, h1⟩ : ℝ) - (px ⟨k₂.1, h2⟩ : ℝ) < 1 := by linarith
      have hi1 : (-1 : ℤ) < px ⟨k₁.1, h1⟩ - px ⟨k₂.1, h2⟩ := by exact_mod_cast h1'
      have hi2 : px ⟨k₁.1, h1⟩ - px ⟨k₂.1, h2⟩ < 1 := by exact_mod_cast h2'
      omega
    have hpy_eq : py ⟨k₁.1, h1⟩ = py ⟨k₂.1, h2⟩ := by
      have h1' : -(1 : ℝ) < (py ⟨k₁.1, h1⟩ : ℝ) - (py ⟨k₂.1, h2⟩ : ℝ) := by linarith
      have h2' : (py ⟨k₁.1, h1⟩ : ℝ) - (py ⟨k₂.1, h2⟩ : ℝ) < 1 := by linarith
      have hi1 : (-1 : ℤ) < py ⟨k₁.1, h1⟩ - py ⟨k₂.1, h2⟩ := by exact_mod_cast h1'
      have hi2 : py ⟨k₁.1, h1⟩ - py ⟨k₂.1, h2⟩ < 1 := by exact_mod_cast h2'
      omega
    exact hne (Fin.ext (congrArg (Fin.val : Fin m → ℕ)
      (hp_inj ⟨k₁.1, h1⟩ ⟨k₂.1, h2⟩ hpx_eq hpy_eq)))
  have hblue_disj : ∀ (k₁ k₂ : Fin n) (h1a : ¬ k₁.1 < m) (h1b : k₁.1 < 2 * m)
      (h2a : ¬ k₂.1 < m) (h2b : k₂.1 < 2 * m), k₁ ≠ k₂ → Disjoint (T k₁) (T k₂) := by
    intro k₁ k₂ h1a h1b h2a h2b hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have b₁ := hblue_bounds k₁ h1a h1b x hx₁
    have b₂ := hblue_bounds k₂ h2a h2b x hx₂
    have hneq : k₁.1 - m ≠ k₂.1 - m := by omega
    rcases Nat.lt_or_gt_of_ne hneq with hlt | hgt
    · have : ((k₁.1 - m : ℕ) : ℝ) + 1 ≤ ((k₂.1 - m : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    · have : ((k₂.1 - m : ℕ) : ℝ) + 1 ≤ ((k₁.1 - m : ℕ) : ℝ) := by exact_mod_cast hgt
      linarith
  have hextra_disj : ∀ (k₁ k₂ : Fin n), ¬ k₁.1 < 2 * m → k₁ ≠ k₂ → Disjoint (T k₁) (T k₂) := by
    intro k₁ k₂ h1b hne
    have h1a : ¬ k₁.1 < m := by omega
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have b₁ := hextra_bounds k₁ h1a h1b x hx₁
    push_cast at b₁
    by_cases h2a : k₂.1 < m
    · have b₂ := hred_bounds k₂ h2a x hx₂; linarith
    · by_cases h2b : k₂.1 < 2 * m
      · have b₂ := hblue_bounds k₂ h2a h2b x hx₂; linarith
      · have b₂ := hextra_bounds k₂ h2a h2b x hx₂
        push_cast at b₂
        have hneq : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hneq with hlt | hgt
        · have : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
          linarith
        · have : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast hgt
          linarith
  have hrb_iff : ∀ (i j : Fin m),
      (T ⟨i.1, by omega⟩ ∩ T ⟨m + j.1, by omega⟩).Nonempty ↔
        la j * px i + lb j * py i = lc j := by
    intro i j
    have hi1 : (⟨i.1, by omega⟩ : Fin n).1 < m := i.2
    have hj1 : ¬ (⟨m + j.1, by omega⟩ : Fin n).1 < m := by simp
    have hj2 : (⟨m + j.1, by omega⟩ : Fin n).1 < 2 * m := by dsimp; omega
    constructor
    · rintro ⟨x, hxr, hxb⟩
      have br := hred_bounds ⟨i.1, by omega⟩ hi1 x hxr
      have bb := hblue_bounds ⟨m + j.1, by omega⟩ hj1 hj2 x hxb
      have hjidx : (⟨(m + j.1) - m, by omega⟩ : Fin m) = j := Fin.ext (by simp)
      simp only [hjidx] at bb
      have hdiff : |(la j : ℝ) * (x 0 - (px i : ℝ)) + (lb j : ℝ) * (x 1 - (py i : ℝ))| ≤
          1 / 10 := by
        calc |(la j : ℝ) * (x 0 - (px i : ℝ)) + (lb j : ℝ) * (x 1 - (py i : ℝ))|
            ≤ |(la j : ℝ) * (x 0 - (px i : ℝ))| + |(lb j : ℝ) * (x 1 - (py i : ℝ))| :=
              abs_add_le _ _
          _ = |(la j : ℝ)| * |x 0 - (px i : ℝ)| + |(lb j : ℝ)| * |x 1 - (py i : ℝ)| := by
              rw [abs_mul, abs_mul]
          _ ≤ |(la j : ℝ)| * ε + |(lb j : ℝ)| * ε := by
              have hbr1 : (px i : ℝ) ≤ x 0 := br.1
              have hbr2 : x 0 ≤ (px i : ℝ) + ε := br.2.1
              have hbr3 : (py i : ℝ) ≤ x 1 := br.2.2.1
              have hbr4 : x 1 ≤ (py i : ℝ) + ε := br.2.2.2.1
              have hdx : |x 0 - (px i : ℝ)| ≤ ε :=
                abs_le.mpr ⟨by linarith only [hbr1, hε_pos], by linarith only [hbr2]⟩
              have hdy : |x 1 - (py i : ℝ)| ≤ ε :=
                abs_le.mpr ⟨by linarith only [hbr3, hε_pos], by linarith only [hbr4]⟩
              exact add_le_add (mul_le_mul_of_nonneg_left hdx (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hdy (abs_nonneg _))
          _ = (|(la j : ℝ)| + |(lb j : ℝ)|) * ε := by ring
          _ ≤ Amax * ε := mul_le_mul_of_nonneg_right (hAB_le j) hε_pos.le
          _ = 1 / 10 := by dsimp only [ε]; field_simp [hAmax_pos.ne']
      have h1 := (abs_le.mp hdiff).1
      have h2 := (abs_le.mp hdiff).2
      have hbb1 : (lc j : ℝ) ≤ (la j : ℝ) * x 0 + (lb j : ℝ) * x 1 := bb.2.2.1
      have hbb2 : (la j : ℝ) * x 0 + (lb j : ℝ) * x 1 ≤ (lc j : ℝ) + 1 / 10 := bb.2.2.2
      have hr1 : (-1 : ℝ) < ((la j * px i + lb j * py i - lc j : ℤ) : ℝ) := by
        push_cast; linarith only [h1, h2, hbb1, hbb2]
      have hr2 : ((la j * px i + lb j * py i - lc j : ℤ) : ℝ) < 1 := by
        push_cast; linarith only [h1, h2, hbb1, hbb2]
      have hi1 : (-1 : ℤ) < la j * px i + lb j * py i - lc j := by exact_mod_cast hr1
      have hi2 : la j * px i + lb j * py i - lc j < 1 := by exact_mod_cast hr2
      omega
    · intro hinc_ij
      obtain ⟨t, ht0, ht1, htx, hty⟩ := hseg_cover i j hinc_ij
      let p : EuclideanSpace ℝ (Fin 3) := mkE3 (px i : ℝ) (py i : ℝ) ((j.1 : ℝ) + 1)
      refine ⟨p, ?_, ?_⟩
      · let s : ℝ := ((j.1 : ℝ) + 1) / (m + 1 : ℝ)
        have hs0 : 0 ≤ s := by positivity
        have hs1 : s ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
          linarith
        have hv0 : mkE3 (px i : ℝ) (py i : ℝ) 0 ∈ T ⟨i.1, by omega⟩ :=
          subset_convexHull ℝ _ ⟨0, by simp [verts, hi1]⟩
        have hv1 : mkE3 (px i : ℝ) (py i : ℝ) (m + 1 : ℝ) ∈ T ⟨i.1, by omega⟩ :=
          subset_convexHull ℝ _ ⟨1, by simp [verts, hi1]⟩
        have hp_eq : p = (1 - s) • mkE3 (px i : ℝ) (py i : ℝ) 0 +
            s • mkE3 (px i : ℝ) (py i : ℝ) (m + 1 : ℝ) := by
          ext r
          fin_cases r
          · simp [p, mkE3]; ring
          · simp [p, mkE3]; ring
          · simp [p, mkE3]
            dsimp only [s]
            have hmp : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hmp]
        rw [hp_eq]
        exact convex_convexHull ℝ _ hv0 hv1 (by linarith) hs0 (by ring)
      · have hv0 : mkE3 (ujx j) (ujy j) ((j.1 : ℝ) + 1) ∈ T ⟨m + j.1, by omega⟩ :=
          subset_convexHull ℝ _ ⟨0, by simp [verts, hj1, hj2]⟩
        have hv1 : mkE3 (vjx j) (vjy j) ((j.1 : ℝ) + 1) ∈ T ⟨m + j.1, by omega⟩ :=
          subset_convexHull ℝ _ ⟨1, by simp [verts, hj1, hj2]⟩
        have hp_eq : p = (1 - t) • mkE3 (ujx j) (ujy j) ((j.1 : ℝ) + 1) +
            t • mkE3 (vjx j) (vjy j) ((j.1 : ℝ) + 1) := by
          ext r
          fin_cases r
          · simp [p, mkE3, htx]
          · simp [p, mkE3, hty]
          · simp [p, mkE3]; ring
        rw [hp_eq]
        exact convex_convexHull ℝ _ hv0 hv1 (by linarith) ht0 (by ring)
  refine ⟨T, verts, ?_, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro k₁ k₂ hTeq
    by_contra hne
    have hnonempty : (T k₁).Nonempty := ⟨verts k₁ 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
    by_cases h1a : k₁.1 < m <;> by_cases h2a : k₂.1 < m
    · exact Set.disjoint_left.mp (hred_disj k₁ k₂ h1a h2a hne) hnonempty.some_mem
        (hTeq ▸ hnonempty.some_mem)
    · by_cases h2b : k₂.1 < 2 * m
      · have hv0 : verts k₁ 0 ∈ T k₂ := hTeq ▸ subset_convexHull ℝ _ ⟨0, rfl⟩
        have bb := hblue_bounds k₂ h2a h2b (verts k₁ 0) hv0
        have hz0 : (verts k₁ 0) 2 = 0 := by simp [verts, h1a, mkE3]
        linarith
      · exact Set.disjoint_left.mp (hextra_disj k₂ k₁ h2b (Ne.symm hne))
          (hTeq ▸ hnonempty.some_mem) hnonempty.some_mem
    · by_cases h1b : k₁.1 < 2 * m
      · have hv0 : verts k₂ 0 ∈ T k₁ := hTeq.symm ▸ subset_convexHull ℝ _ ⟨0, rfl⟩
        have bb := hblue_bounds k₁ h1a h1b (verts k₂ 0) hv0
        have hz0 : (verts k₂ 0) 2 = 0 := by simp [verts, h2a, mkE3]
        linarith
      · exact Set.disjoint_left.mp (hextra_disj k₁ k₂ h1b hne)
          hnonempty.some_mem (hTeq ▸ hnonempty.some_mem)
    · by_cases h1b : k₁.1 < 2 * m
      · by_cases h2b : k₂.1 < 2 * m
        · exact Set.disjoint_left.mp (hblue_disj k₁ k₂ h1a h1b h2a h2b hne)
            hnonempty.some_mem (hTeq ▸ hnonempty.some_mem)
        · exact Set.disjoint_left.mp (hextra_disj k₂ k₁ h2b (Ne.symm hne))
            (hTeq ▸ hnonempty.some_mem) hnonempty.some_mem
      · exact Set.disjoint_left.mp (hextra_disj k₁ k₂ h1b hne)
          hnonempty.some_mem (hTeq ▸ hnonempty.some_mem)
  · refine ⟨fun k ↦ decide (k.1 < m), fun k₁ k₂ ⟨hne, x, hx₁, hx₂⟩ ↦ ?_⟩
    by_cases h1 : k₁.1 < m <;> by_cases h2 : k₂.1 < m
    · exact (Set.disjoint_left.mp (hred_disj k₁ k₂ h1 h2 hne) hx₁ hx₂).elim
    · simp [h1, h2]
    · simp [h1, h2]
    · by_cases h1b : k₁.1 < 2 * m
      · by_cases h2b : k₂.1 < 2 * m
        · exact (Set.disjoint_left.mp (hblue_disj k₁ k₂ h1 h1b h2 h2b hne) hx₁ hx₂).elim
        · exact (Set.disjoint_left.mp (hextra_disj k₂ k₁ h2b hne.symm) hx₂ hx₁).elim
      · exact (Set.disjoint_left.mp (hextra_disj k₁ k₂ h1b hne) hx₁ hx₂).elim
  · intro u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22
    have hside : ∀ a b, (intersectionGraph T).Adj a b →
        (a.1 < m ∧ m ≤ b.1 ∧ b.1 < 2 * m) ∨ (b.1 < m ∧ m ≤ a.1 ∧ a.1 < 2 * m) := by
      intro a b ⟨hne, x, hxa, hxb⟩
      by_cases ha1 : a.1 < m
      · by_cases hb1 : b.1 < m
        · exact (Set.disjoint_left.mp (hred_disj a b ha1 hb1 hne) hxa hxb).elim
        · by_cases hb2 : b.1 < 2 * m
          · exact Or.inl ⟨ha1, by omega, hb2⟩
          · exact (Set.disjoint_left.mp (hextra_disj b a hb2 hne.symm) hxb hxa).elim
      · by_cases ha2 : a.1 < 2 * m
        · by_cases hb1 : b.1 < m
          · exact Or.inr ⟨hb1, by omega, ha2⟩
          · by_cases hb2 : b.1 < 2 * m
            · exact (Set.disjoint_left.mp (hblue_disj a b ha1 ha2 hb1 hb2 hne) hxa hxb).elim
            · exact (Set.disjoint_left.mp (hextra_disj b a hb2 hne.symm) hxb hxa).elim
        · exact (Set.disjoint_left.mp (hextra_disj a b ha2 hne) hxa hxb).elim
    have hK22_core : ∀ (i₁ i₂ j₁ j₂ : Fin m), i₁ ≠ i₂ → j₁ ≠ j₂ →
        la j₁ * px i₁ + lb j₁ * py i₁ = lc j₁ →
        la j₂ * px i₁ + lb j₂ * py i₁ = lc j₂ →
        la j₁ * px i₂ + lb j₁ * py i₂ = lc j₁ →
        la j₂ * px i₂ + lb j₂ * py i₂ = lc j₂ → False := by
      intro i₁ i₂ j₁ j₂ hi hj e11 e12 e21 e22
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
          by exact_mod_cast e11))
        (by simpa using (show (la j₂ : ℝ) * (px i₁ : ℝ) + (lb j₂ : ℝ) * (py i₁ : ℝ) = (lc j₂ : ℝ)
          by exact_mod_cast e12))
        (by simpa using (show (la j₁ : ℝ) * (px i₂ : ℝ) + (lb j₁ : ℝ) * (py i₂ : ℝ) = (lc j₁ : ℝ)
          by exact_mod_cast e21))
        (by simpa using (show (la j₂ : ℝ) * (px i₂ : ℝ) + (lb j₂ : ℝ) * (py i₂ : ℝ) = (lc j₂ : ℝ)
          by exact_mod_cast e22))
      have h0 : (px i₁ : ℝ) = (px i₂ : ℝ) := congrFun hpeq 0
      have h1 : (py i₁ : ℝ) = (py i₂ : ℝ) := congrFun hpeq 1
      exact hi (hp_inj i₁ i₂ (Int.cast_injective h0) (Int.cast_injective h1))
    rcases hside u₁ v₁ h11 with ⟨hu1, hv1a, hv1b⟩ | ⟨hv1, hu1a, hu1b⟩
    · have hu2 : u₂.1 < m := by
        rcases hside u₂ v₁ h21 with ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact h
        · omega
      have hv2 : m ≤ v₂.1 ∧ v₂.1 < 2 * m := by
        rcases hside u₁ v₂ h12 with ⟨_, ha, hb⟩ | ⟨h, _, _⟩
        · exact ⟨ha, hb⟩
        · omega
      let i₁ : Fin m := ⟨u₁.1, hu1⟩
      let i₂ : Fin m := ⟨u₂.1, hu2⟩
      let j₁ : Fin m := ⟨v₁.1 - m, by omega⟩
      let j₂ : Fin m := ⟨v₂.1 - m, by omega⟩
      have hu1_eq' : (⟨i₁.1, by omega⟩ : Fin n) = u₁ := Fin.ext rfl
      have hu2_eq' : (⟨i₂.1, by omega⟩ : Fin n) = u₂ := Fin.ext rfl
      have hv1_eq : (⟨m + j₁.1, by omega⟩ : Fin n) = v₁ := Fin.ext (by simp [j₁]; omega)
      have hv2_eq : (⟨m + j₂.1, by omega⟩ : Fin n) = v₂ := Fin.ext (by simp [j₂]; omega)
      exact hK22_core i₁ i₂ j₁ j₂
        (fun h ↦ hu (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)))
        (fun h ↦ hv (Fin.ext (by
          have := congrArg (Fin.val : Fin m → ℕ) h; simp [j₁, j₂] at this; omega)))
        ((hrb_iff i₁ j₁).mp (by rw [hu1_eq', hv1_eq]; exact h11.2))
        ((hrb_iff i₁ j₂).mp (by rw [hu1_eq', hv2_eq]; exact h12.2))
        ((hrb_iff i₂ j₁).mp (by rw [hu2_eq', hv1_eq]; exact h21.2))
        ((hrb_iff i₂ j₂).mp (by rw [hu2_eq', hv2_eq]; exact h22.2))
    · have hv2 : v₂.1 < m := by
        rcases hside u₁ v₂ h12 with ⟨h, _, _⟩ | ⟨h, _, _⟩
        · omega
        · exact h
      have hu2 : m ≤ u₂.1 ∧ u₂.1 < 2 * m := by
        rcases hside u₂ v₁ h21 with ⟨h, _, _⟩ | ⟨_, ha, hb⟩
        · omega
        · exact ⟨ha, hb⟩
      let i₁ : Fin m := ⟨v₁.1, hv1⟩
      let i₂ : Fin m := ⟨v₂.1, hv2⟩
      let j₁ : Fin m := ⟨u₁.1 - m, by omega⟩
      let j₂ : Fin m := ⟨u₂.1 - m, by omega⟩
      have hv1_eq' : (⟨i₁.1, by omega⟩ : Fin n) = v₁ := Fin.ext rfl
      have hv2_eq' : (⟨i₂.1, by omega⟩ : Fin n) = v₂ := Fin.ext rfl
      have hu1_eq : (⟨m + j₁.1, by omega⟩ : Fin n) = u₁ := Fin.ext (by simp [j₁]; omega)
      have hu2_eq : (⟨m + j₂.1, by omega⟩ : Fin n) = u₂ := Fin.ext (by simp [j₂]; omega)
      exact hK22_core i₁ i₂ j₁ j₂
        (fun h ↦ hv (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)))
        (fun h ↦ hu (Fin.ext (by
          have := congrArg (Fin.val : Fin m → ℕ) h; simp [j₁, j₂] at this; omega)))
        ((hrb_iff i₁ j₁).mp (by rw [hv1_eq', hu1_eq, Set.inter_comm]; exact h11.2))
        ((hrb_iff i₁ j₂).mp (by rw [hv1_eq', hu2_eq, Set.inter_comm]; exact h21.2))
        ((hrb_iff i₂ j₁).mp (by rw [hv2_eq', hu1_eq, Set.inter_comm]; exact h12.2))
        ((hrb_iff i₂ j₂).mp (by rw [hv2_eq', hu2_eq, Set.inter_comm]; exact h22.2))
  · classical
    let incSet := (((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).filter
      fun p ↦ la p.2 * px p.1 + lb p.2 * py p.1 = lc p.2)
    let f : Fin m × Fin m → Sym2 (Fin n) := fun ⟨i, j⟩ ↦
      s(⟨i.1, by omega⟩, ⟨m + j.1, by omega⟩)
    have hf_inj : Function.Injective f := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      simp only [f, Sym2.eq_iff, Fin.mk.injEq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (Fin.ext h1) (Fin.ext (Nat.add_left_cancel h2))
      · have h1' : i₁.1 = m + j₂.1 := h1
        omega
    have hsub : (incSet.image f : Set (Sym2 (Fin n))) ⊆ (intersectionGraph T).edgeSet := by
      intro e he
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      have hinc_ij := (Finset.mem_filter.mp hij).2
      refine ⟨by simp [Fin.ext_iff]; omega, (hrb_iff i j).mpr hinc_ij⟩
    have hcard_le : incSet.card ≤ (intersectionGraph T).edgeSet.ncard := by
      calc incSet.card = (incSet.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ = ((incSet.image f : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ (intersectionGraph T).edgeSet.ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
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
      _ ≤ ((intersectionGraph T).edgeSet.ncard : ℝ) := by exact_mod_cast hcard_le

/-! ### 4. Theorem 5.5: Bounded VC-Dimension Lower Bound (`thm:bipartite-boundedVC-LB`) -/

/-- Any finite `K_{2,2}`-free simple graph has VC-dimension at most `2`. -/
theorem graphVCDim_le_two_of_isK22Free {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hK22 : IsK22Free G) : graphVCDim G ≤ 2 := by
  classical
  rw [graphVCDim_le_iff]
  intro s hs
  by_contra hgt
  push Not at hgt
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card from hgt)
  rw [Finset.card_eq_three] at ht_card
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht_card
  have ha : a ∈ s := ht_sub (by simp)
  have hb : b ∈ s := ht_sub (by simp)
  have hc : c ∈ s := ht_sub (by simp)
  obtain ⟨v₁, hv₁⟩ := hs {a, b} (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption)
  obtain ⟨v₂, hv₂⟩ := hs {a, b, c} ht_sub
  have hv₁a : G.Adj v₁ a := (hv₁ a ha).mp (by simp)
  have hv₁b : G.Adj v₁ b := (hv₁ b hb).mp (by simp)
  have hv₁c : ¬ G.Adj v₁ c := by
    intro hadj
    have hmem := (hv₁ c hc).mpr hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hac rfl
    · exact hbc rfl
  have hv₂a : G.Adj v₂ a := (hv₂ a ha).mp (by simp)
  have hv₂b : G.Adj v₂ b := (hv₂ b hb).mp (by simp)
  have hv₂c : G.Adj v₂ c := (hv₂ c hc).mp (by simp)
  have hvne : v₁ ≠ v₂ := by rintro rfl; exact hv₁c hv₂c
  exact hK22 v₁ v₂ a b hvne hab hv₁a hv₁b hv₂a hv₂b

/-- **Theorem 5.5** (`thm:bipartite-boundedVC-LB`, `main.tex:948-954`): there exists a constant
`c > 0` such that for every `n ≥ 1`, there exists a bipartite graph `G` on `Fin n ⊕ Fin n` with
VC-dimension at most `2` such that every 3-hop spanner of `G` has at least `c * n^{3/2}` edges. -/
theorem thm_bipartite_boundedVC_LB :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ R : Fin n → Fin n → Prop,
        graphVCDim (bipartiteGraph R) ≤ 2 ∧
        ∀ H : SimpleGraph (Fin n ⊕ Fin n),
          IsHopSpanner (bipartiteGraph R) 3 H →
          c * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (H.edgeSet.ncard : ℝ) := by
  refine ⟨1 / 8, by norm_num, fun n hn ↦ ?_⟩
  by_cases hn4 : n < 4
  · let R : Fin n → Fin n → Prop := fun u v ↦ u.1 = 0 ∧ v.1 = 0
    have hK22 : IsK22Free (bipartiteGraph R) := by
      rw [isK22Free_bipartiteGraph_iff]
      intro u₁ u₂ v₁ v₂ hu _ h11 _ h21 _
      exact hu (Fin.ext (h11.1.trans h21.1.symm))
    refine ⟨R, graphVCDim_le_two_of_isK22Free hK22, fun H hH ↦ ?_⟩
    rw [obs_lb_3hop hK22 hH]
    classical
    rw [bipartiteGraph_edgeSet_ncard]
    have h1 : 1 ≤ (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        fun p ↦ R p.1 p.2).card :=
      Finset.card_pos.mpr ⟨(⟨0, hn⟩, ⟨0, hn⟩), by simp [R]⟩
    have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 8 := by
      calc (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (4 : ℝ) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by norm_num)
        _ = ((2 : ℝ) ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) := by norm_num
        _ = (2 : ℝ) ^ ((2 : ℝ) * ((3 : ℝ) / 2)) := by rw [← Real.rpow_mul (by norm_num)]
        _ = 8 := by norm_num
    have h1r : (1 : ℝ) ≤
        ((((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun p ↦ R p.1 p.2).card : ℝ) := by exact_mod_cast h1
    linarith
  · push Not at hn4
    let s : ℕ := Nat.sqrt n
    have hs2 : 2 ≤ s := by rw [Nat.le_sqrt]; omega
    let m : ℕ := s / 2
    have hm_ne : m ≠ 0 := by omega
    obtain ⟨p, hp_prime, hm_lt_p, hp_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_le_s : p ≤ s := by omega
    have hp2_le_n : p ^ 2 ≤ n := by
      calc p ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hp_le_s 2
        _ ≤ n := Nat.sqrt_le' n
    have h2p_gt : s < 2 * p := by omega
    have hp_pos : 0 < p := hp_prime.pos
    let R : Fin n → Fin n → Prop := fun u v ↦
      u.1 < p ^ 2 ∧ v.1 < p ^ 2 ∧
      ((u.1 % p : ℕ) : ZMod p) =
        ((v.1 / p : ℕ) : ZMod p) * ((u.1 / p : ℕ) : ZMod p) + ((v.1 % p : ℕ) : ZMod p)
    have hK22 : IsK22Free (bipartiteGraph R) := by
      rw [isK22Free_bipartiteGraph_iff]
      intro u₁ u₂ v₁ v₂ hu hv ⟨hu1, hv1, e11⟩ ⟨_, hv2, e12⟩ ⟨hu2, _, e21⟩ ⟨_, _, e22⟩
      set x₁ : ZMod p := ((u₁.1 / p : ℕ) : ZMod p)
      set y₁ : ZMod p := ((u₁.1 % p : ℕ) : ZMod p)
      set x₂ : ZMod p := ((u₂.1 / p : ℕ) : ZMod p)
      set y₂ : ZMod p := ((u₂.1 % p : ℕ) : ZMod p)
      set a₁ : ZMod p := ((v₁.1 / p : ℕ) : ZMod p)
      set b₁ : ZMod p := ((v₁.1 % p : ℕ) : ZMod p)
      set a₂ : ZMod p := ((v₂.1 / p : ℕ) : ZMod p)
      set b₂ : ZMod p := ((v₂.1 % p : ℕ) : ZMod p)
      have hmul : (a₁ - a₂) * (x₁ - x₂) = 0 := by
        have h1 : a₁ * x₁ + b₁ = a₂ * x₁ + b₂ := e11.symm.trans e12
        have h2 : a₁ * x₂ + b₁ = a₂ * x₂ + b₂ := e21.symm.trans e22
        linear_combination h1 - h2
      have hdiv_lt : ∀ k : ℕ, k < p ^ 2 → k / p < p := fun k hk ↦ by
        rw [Nat.div_lt_iff_lt_mul hp_pos]; simpa [sq] using hk
      rcases mul_eq_zero.mp hmul with ha | hx
      · have haeq : a₁ = a₂ := sub_eq_zero.mp ha
        have hbeq : b₁ = b₂ := by
          have : a₁ * x₁ + b₁ = a₁ * x₁ + b₂ := by rw [← haeq] at e12; exact e11.symm.trans e12
          exact add_left_cancel this
        have hdv : v₁.1 / p = v₂.1 / p := by
          have h1 : ((v₁.1 / p : ℕ) : ZMod p).val = ((v₂.1 / p : ℕ) : ZMod p).val :=
            congrArg ZMod.val haeq
          rwa [ZMod.val_natCast_of_lt (hdiv_lt v₁.1 hv1),
               ZMod.val_natCast_of_lt (hdiv_lt v₂.1 hv2)] at h1
        have hmv : v₁.1 % p = v₂.1 % p := by
          have h1 : ((v₁.1 % p : ℕ) : ZMod p).val = ((v₂.1 % p : ℕ) : ZMod p).val :=
            congrArg ZMod.val hbeq
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos),
               ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos)] at h1
        apply hv; apply Fin.ext
        rw [← Nat.div_add_mod v₁.1 p, ← Nat.div_add_mod v₂.1 p, hdv, hmv]
      · have hxeq : x₁ = x₂ := sub_eq_zero.mp hx
        have hyeq : y₁ = y₂ := by rw [e11, e21, hxeq]
        have hdu : u₁.1 / p = u₂.1 / p := by
          have h1 : ((u₁.1 / p : ℕ) : ZMod p).val = ((u₂.1 / p : ℕ) : ZMod p).val :=
            congrArg ZMod.val hxeq
          rwa [ZMod.val_natCast_of_lt (hdiv_lt u₁.1 hu1),
               ZMod.val_natCast_of_lt (hdiv_lt u₂.1 hu2)] at h1
        have hmu : u₁.1 % p = u₂.1 % p := by
          have h1 : ((u₁.1 % p : ℕ) : ZMod p).val = ((u₂.1 % p : ℕ) : ZMod p).val :=
            congrArg ZMod.val hyeq
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos),
               ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos)] at h1
        apply hu; apply Fin.ext
        rw [← Nat.div_add_mod u₁.1 p, ← Nat.div_add_mod u₂.1 p, hdu, hmu]
    refine ⟨R, graphVCDim_le_two_of_isK22Free hK22, fun H hH ↦ ?_⟩
    rw [obs_lb_3hop hK22 hH]
    classical
    rw [bipartiteGraph_edgeSet_ncard]
    let T := (Finset.univ : Finset (Fin p × Fin p × Fin p))
    let emb : Fin p × Fin p × Fin p → Fin n × Fin n := fun ⟨x, a, b⟩ ↦
      (⟨p * x.1 + (a.1 * x.1 + b.1) % p, by
          have h1 : p * x.1 + (a.1 * x.1 + b.1) % p < p ^ 2 := by
            have hmod := Nat.mod_lt (a.1 * x.1 + b.1) hp_pos
            have hx1 : x.1 + 1 ≤ p := x.2
            calc p * x.1 + (a.1 * x.1 + b.1) % p < p * x.1 + p := by omega
              _ = p * (x.1 + 1) := by ring
              _ ≤ p * p := Nat.mul_le_mul_left p hx1
              _ = p ^ 2 := by ring
          omega⟩,
       ⟨p * a.1 + b.1, by
          have h1 : p * a.1 + b.1 < p ^ 2 := by
            have ha1 : a.1 + 1 ≤ p := a.2
            calc p * a.1 + b.1 < p * a.1 + p := by omega
              _ = p * (a.1 + 1) := by ring
              _ ≤ p * p := Nat.mul_le_mul_left p ha1
              _ = p ^ 2 := by ring
          omega⟩)
    have hemb_mem : ∀ t ∈ T, emb t ∈
        (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun q ↦ R q.1 q.2) := by
      rintro ⟨x, a, b⟩ _
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, emb, R]
      have hmod := Nat.mod_lt (a.1 * x.1 + b.1) hp_pos
      have hu_lt : p * x.1 + (a.1 * x.1 + b.1) % p < p ^ 2 := by
        have hx1 : x.1 + 1 ≤ p := x.2
        calc p * x.1 + (a.1 * x.1 + b.1) % p < p * x.1 + p := by omega
          _ = p * (x.1 + 1) := by ring
          _ ≤ p * p := Nat.mul_le_mul_left p hx1
          _ = p ^ 2 := by ring
      have hv_lt : p * a.1 + b.1 < p ^ 2 := by
        have ha1 : a.1 + 1 ≤ p := a.2
        calc p * a.1 + b.1 < p * a.1 + p := by omega
          _ = p * (a.1 + 1) := by ring
          _ ≤ p * p := Nat.mul_le_mul_left p ha1
          _ = p ^ 2 := by ring
      refine ⟨hu_lt, hv_lt, ?_⟩
      have hd1 : (p * x.1 + (a.1 * x.1 + b.1) % p) / p = x.1 := by
        rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hmod, add_zero]
      have hm1 : (p * x.1 + (a.1 * x.1 + b.1) % p) % p = (a.1 * x.1 + b.1) % p := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
      have hd2 : (p * a.1 + b.1) / p = a.1 := by
        rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt b.2, add_zero]
      have hm2 : (p * a.1 + b.1) % p = b.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      rw [hd1, hm1, hd2, hm2, ZMod.natCast_mod]
      push_cast
      rfl
    have hemb_inj : Set.InjOn emb T := by
      rintro ⟨x₁, a₁, b₁⟩ _ ⟨x₂, a₂, b₂⟩ _ heq
      have h1 := congrArg (fun q : Fin n × Fin n ↦ q.1.1) heq
      have h2 := congrArg (fun q : Fin n × Fin n ↦ q.2.1) heq
      dsimp only [emb] at h1 h2
      have hm1 := Nat.mod_lt (a₁.1 * x₁.1 + b₁.1) hp_pos
      have hm2 := Nat.mod_lt (a₂.1 * x₂.1 + b₂.1) hp_pos
      have hx : x₁.1 = x₂.1 := by
        have := congrArg (· / p) h1
        rwa [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hm1, add_zero,
             Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hm2, add_zero] at this
      have ha : a₁.1 = a₂.1 := by
        have := congrArg (· / p) h2
        rwa [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt b₁.2, add_zero,
             Nat.mul_add_div hp_pos, Nat.div_eq_of_lt b₂.2, add_zero] at this
      have hb : b₁.1 = b₂.1 := by
        have := congrArg (· % p) h2
        rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt b₁.2,
             Nat.mul_add_mod, Nat.mod_eq_of_lt b₂.2] at this
      exact Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext ha) (Fin.ext hb))
    have hcard_ge : p ^ 3 ≤
        (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun q ↦ R q.1 q.2).card := by
      calc p ^ 3 = T.card := by simp [T]; ring
        _ ≤ _ := Finset.card_le_card_of_injOn emb hemb_mem hemb_inj
    have hn_lt : n < (2 * p) ^ 2 := by
      have h1 : n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' n
      have h2 : s + 1 ≤ 2 * p := h2p_gt
      calc n < (s + 1) ^ 2 := h1
        _ ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left h2 2
    have hnr : (n : ℝ) ≤ (2 * (p : ℝ)) ^ 2 := by
      have : n ≤ (2 * p) ^ 2 := hn_lt.le
      exact_mod_cast this
    have hp3_ge : (1 / 8 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (p ^ 3 : ℝ) := by
      have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 8 * (p : ℝ) ^ 3 := by
        calc (n : ℝ) ^ ((3 : ℝ) / 2)
            ≤ ((2 * (p : ℝ)) ^ 2) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (Nat.cast_nonneg n) hnr (by norm_num)
          _ = ((2 * (p : ℝ)) ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) := by norm_cast
          _ = (2 * (p : ℝ)) ^ ((2 : ℝ) * ((3 : ℝ) / 2)) := by
              rw [← Real.rpow_mul (by positivity)]
          _ = (2 * (p : ℝ)) ^ (3 : ℝ) := by norm_num
          _ = (2 * (p : ℝ)) ^ 3 := by norm_cast
          _ = 8 * (p : ℝ) ^ 3 := by ring
      have : (p ^ 3 : ℝ) = (p : ℝ) ^ 3 := by norm_cast
      linarith
    exact hp3_ge.trans (by exact_mod_cast hcard_ge)

end Papers.arxiv_2504_05861
