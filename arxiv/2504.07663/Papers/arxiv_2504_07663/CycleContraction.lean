module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Armbruster, Lars Rohwedder,
   Stefan Weltge, Andreas Wiese, Ruilong Zhang, "Multiplicative assignment with upgrades",
   arXiv:2504.07663 (v1), https://arxiv.org/abs/2504.07663v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Factors

import Mathlib.Data.Finset.Max
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Multiplicative Assignment with Upgrades: Bipartite Cycle Contraction

Formalizes the inductive bipartite cycle-contraction argument proving that for any two perfect
matchings `M_A, M_B : V ≃ Fin n` satisfying adjacent-rank bounds outside `A Δ B`, directional
monotonicity on `A \ B` and `B \ A`, and absence of strictly nested matching intervals on `A Δ B`,
every alternating cycle `C` of `M_A Δ M_B` (i.e. every cycle of `M_A.trans M_B.symm`) satisfies
`||A ∩ C| - |B ∩ C|| ≤ 1`, from Section 3 of Alexander Armbruster, Lars Rohwedder, Stefan Weltge,
Andreas Wiese, and Ruilong Zhang, *Multiplicative assignment with upgrades* (`arXiv:2504.07663v1`).

## Main declarations

* `Papers.arxiv_2504_07663.SatisfiesCycleContractionHyp`: the three inductive matching invariants
  on `(A, B, M_A, M_B)` over `V ≃ Fin n`.
* `Papers.arxiv_2504_07663.abs_card_inter_sameCycle_sub_le_one`: bound
  `||A ∩ C| - |B ∩ C|| ≤ 1` for every `SameCycle` orbit `C` of `M_A.trans M_B.symm`.
* `Papers.arxiv_2504_07663.abs_card_inter_cycle_sub_le_one`: bound
  `||A ∩ (Equiv.Perm.cycleOf (M_A.trans M_B.symm) v₀).support| -
    |B ∩ (Equiv.Perm.cycleOf (M_A.trans M_B.symm) v₀).support|| ≤ 1` for every `v₀ : V`.
* `Papers.arxiv_2504_07663.satisfiesCycleContractionHyp_fin4_example`: concrete four-vertex
  inhabitation witness exercising all three matching invariants on a single transitive four-cycle
  achieving equality `||A ∩ C| - |B ∩ C|| = 1`.

## Source correspondence

* `main.tex`, Section 3:
  * `\label{lem:DifferenceOfOnePerCycleInductionHypothesis}` (lines 832–843), including properties
    `\label{prop:induction:other-nodes}`, and
    `\label{prop:induction:including}`: `SatisfiesCycleContractionHyp`,
    `abs_card_inter_sameCycle_sub_le_one`, `abs_card_inter_cycle_sub_le_one`.
  * Inductive contraction proof and key adjacency inequality `\eqref{equ:contracting:key}`,
    illustrated in `\Cref{fig:contracting}` and `\Cref{fig:contracting:key}` (lines 928–999).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_07663

open Equiv Finset

/-! ### Cycle contraction hypothesis -/

/-- Inductive invariants on two subsets `A, B : Finset V` and two bijections `M_A, M_B : V ≃ Fin n`:
1. Every vertex `v ∉ symmDiff A B` satisfies `|(M_A v : ℤ) - (M_B v : ℤ)| ≤ 1`.
2. Every `v ∈ A \ B` satisfies `M_A v ≤ M_B v`, and every `v ∈ B \ A` satisfies `M_B v ≤ M_A v`.
3. No two vertices `v₁, v₂ ∈ symmDiff A B` have `[min(v₂), max(v₂)]` strictly contained inside
   `[min(v₁), max(v₁)]` in both endpoints. -/
def SatisfiesCycleContractionHyp {V : Type*} [DecidableEq V] {n : ℕ}
    (A B : Finset V) (M_A M_B : V ≃ Fin n) : Prop :=
  (∀ v : V, v ∉ symmDiff A B → |((M_A v : ℕ) : ℤ) - ((M_B v : ℕ) : ℤ)| ≤ 1) ∧
  ((∀ v ∈ A \ B, M_A v ≤ M_B v) ∧ (∀ v ∈ B \ A, M_B v ≤ M_A v)) ∧
  ¬ ∃ v₁ ∈ symmDiff A B, ∃ v₂ ∈ symmDiff A B,
      min (M_A v₁) (M_B v₁) < min (M_A v₂) (M_B v₂) ∧
      max (M_A v₂) (M_B v₂) < max (M_A v₁) (M_B v₁)

@[simp]
lemma satisfiesCycleContractionHyp_iff {V : Type*} [DecidableEq V] {n : ℕ}
    (A B : Finset V) (M_A M_B : V ≃ Fin n) :
    SatisfiesCycleContractionHyp A B M_A M_B ↔
      (∀ v : V, v ∉ symmDiff A B → |((M_A v : ℕ) : ℤ) - ((M_B v : ℕ) : ℤ)| ≤ 1) ∧
      ((∀ v ∈ A \ B, M_A v ≤ M_B v) ∧ (∀ v ∈ B \ A, M_B v ≤ M_A v)) ∧
      ¬ ∃ v₁ ∈ symmDiff A B, ∃ v₂ ∈ symmDiff A B,
          min (M_A v₁) (M_B v₁) < min (M_A v₂) (M_B v₂) ∧
          max (M_A v₂) (M_B v₂) < max (M_A v₁) (M_B v₁) := by
  rfl

/-! ### Private combinatorial helpers for order contraction and cycle splicing -/

private lemma mem_symmDiff_subtype {V : Type*} [DecidableEq V] (p : V → Prop) [DecidablePred p]
    (A B : Finset V) (u : {x : V // p x}) :
    u ∈ symmDiff (A.subtype p) (B.subtype p) ↔ u.1 ∈ symmDiff A B := by
  simp [mem_symmDiff]

private lemma mem_sdiff_subtype {V : Type*} [DecidableEq V] (p : V → Prop) [DecidablePred p]
    (A B : Finset V) (u : {x : V // p x}) :
    u ∈ (A.subtype p) \ (B.subtype p) ↔ u.1 ∈ A \ B := by
  simp [mem_sdiff]

private lemma not_nested_of_mono {V W : Type*} [DecidableEq V] [DecidableEq W] {n m : ℕ}
    {A B : Finset V} {M_A M_B : V ≃ Fin n}
    (hno : ¬ ∃ v₁ ∈ symmDiff A B, ∃ v₂ ∈ symmDiff A B,
      min (M_A v₁) (M_B v₁) < min (M_A v₂) (M_B v₂) ∧
      max (M_A v₂) (M_B v₂) < max (M_A v₁) (M_B v₁))
    (ι : W → V) {A' B' : Finset W}
    (hmem : ∀ w, w ∈ symmDiff A' B' → ι w ∈ symmDiff A B)
    {M_A' M_B' : W ≃ Fin m}
    (hle_AA : ∀ w₁ w₂, M_A (ι w₁) ≤ M_A (ι w₂) → M_A' w₁ ≤ M_A' w₂)
    (hle_AB : ∀ w₁ w₂, M_A (ι w₁) ≤ M_B (ι w₂) → M_A' w₁ ≤ M_B' w₂)
    (hle_BA : ∀ w₁ w₂, M_B (ι w₁) ≤ M_A (ι w₂) → M_B' w₁ ≤ M_A' w₂)
    (hle_BB : ∀ w₁ w₂, M_B (ι w₁) ≤ M_B (ι w₂) → M_B' w₁ ≤ M_B' w₂) :
    ¬ ∃ w₁ ∈ symmDiff A' B', ∃ w₂ ∈ symmDiff A' B',
      min (M_A' w₁) (M_B' w₁) < min (M_A' w₂) (M_B' w₂) ∧
      max (M_A' w₂) (M_B' w₂) < max (M_A' w₁) (M_B' w₁) := by
  rintro ⟨w₁, hw₁, w₂, hw₂, hmin, hmax⟩
  refine hno ⟨ι w₁, hmem w₁ hw₁, ι w₂, hmem w₂ hw₂, ?_, ?_⟩
  · by_contra! hge
    have hge' : min (M_A' w₂) (M_B' w₂) ≤ min (M_A' w₁) (M_B' w₁) := by
      rcases min_cases (M_A (ι w₂)) (M_B (ι w₂)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at hge
        exact min_le_of_left_le (le_min (hle_AA _ _ (le_min_iff.mp hge).1)
          (hle_AB _ _ (le_min_iff.mp hge).2))
      · rw [h1] at hge
        exact min_le_of_right_le (le_min (hle_BA _ _ (le_min_iff.mp hge).1)
          (hle_BB _ _ (le_min_iff.mp hge).2))
    exact not_lt_of_ge hge' hmin
  · by_contra! hle
    have hle' : max (M_A' w₁) (M_B' w₁) ≤ max (M_A' w₂) (M_B' w₂) := by
      rcases max_cases (M_A (ι w₂)) (M_B (ι w₂)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at hle
        exact max_le (le_max_of_le_left (hle_AA _ _ (max_le_iff.mp hle).1))
          (le_max_of_le_left (hle_BA _ _ (max_le_iff.mp hle).2))
      · rw [h1] at hle
        exact max_le (le_max_of_le_right (hle_AB _ _ (max_le_iff.mp hle).1))
          (le_max_of_le_right (hle_BB _ _ (max_le_iff.mp hle).2))
    exact not_lt_of_ge hle' hmax

private def eraseIdxEquiv {m : ℕ} (p : Fin (m + 1)) :
    {j : Fin (m + 1) // j ≠ p} ≃ Fin m where
  toFun j :=
    if h : j.1.val < p.val then ⟨j.1.val, by have := p.isLt; omega⟩
    else ⟨j.1.val - 1, by have := j.1.isLt; have := Fin.val_ne_of_ne j.2; omega⟩
  invFun i :=
    if h : i.val < p.val then
      ⟨⟨i.val, by have := i.isLt; omega⟩,
        by intro he; have := congrArg Fin.val he; dsimp at this; omega⟩
    else
      ⟨⟨i.val + 1, by have := i.isLt; omega⟩,
        by intro he; have := congrArg Fin.val he; dsimp at this; omega⟩
  left_inv j := by
    have hjne := Fin.val_ne_of_ne j.2
    by_cases h1 : j.1.val < p.val
    · ext; simp [h1]
    · have h2 : ¬ (j.1.val - 1 < p.val) := by omega
      ext; simp [h1, h2]; omega
  right_inv i := by
    by_cases h1 : i.val < p.val
    · ext; simp [h1]
    · have h2 : ¬ (i.val + 1 < p.val) := by omega
      ext; simp [h1, h2]

private lemma eraseIdxEquiv_mono {m : ℕ} (p : Fin (m + 1))
    {x y : {j : Fin (m + 1) // j ≠ p}} (h : x.1 ≤ y.1) :
    eraseIdxEquiv p x ≤ eraseIdxEquiv p y := by
  have := Fin.val_ne_of_ne x.2
  have := Fin.val_ne_of_ne y.2
  rw [Fin.le_def] at h ⊢
  dsimp only [eraseIdxEquiv, Equiv.coe_fn_mk]
  split_ifs <;> dsimp <;> omega

private lemma int_abs_le_abs_of_bounds {a b : ℤ} (h1 : -b ≤ a ∧ a ≤ b ∨ b ≤ a ∧ a ≤ -b) :
    |a| ≤ |b| := by
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb, abs_le]
    rcases h1 with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> omega
  · rw [abs_of_neg hb, abs_le]
    rcases h1 with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> omega

private lemma abs_sub_eraseIdxEquiv_le {m : ℕ} (p : Fin (m + 1))
    (x y : {j : Fin (m + 1) // j ≠ p}) :
    |(((eraseIdxEquiv p x : Fin m) : ℕ) : ℤ) - (((eraseIdxEquiv p y : Fin m) : ℕ) : ℤ)| ≤
      |((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ)| := by
  have := Fin.val_ne_of_ne x.2
  have := Fin.val_ne_of_ne y.2
  apply int_abs_le_abs_of_bounds
  dsimp only [eraseIdxEquiv, Equiv.coe_fn_mk]
  split_ifs <;> dsimp <;> omega

private lemma eraseIdxEquiv_val_of_lt {m : ℕ} (p : Fin (m + 1))
    (x : {j : Fin (m + 1) // j ≠ p}) (hlt : x.1 < p) :
    (eraseIdxEquiv p x).val = x.1.val := by
  have hlt' : x.1.val < p.val := Fin.lt_def.mp hlt
  dsimp only [eraseIdxEquiv, Equiv.coe_fn_mk]
  split_ifs
  rfl

private def mergeAdj {m : ℕ} (a : ℕ) (ha : a < m) (j : Fin (m + 1)) : Fin m :=
  if h : j.val ≤ a then ⟨j.val, by omega⟩ else ⟨j.val - 1, by have := j.isLt; omega⟩

private lemma mergeAdj_mono {m : ℕ} (a : ℕ) (ha : a < m) {j₁ j₂ : Fin (m + 1)} (h : j₁ ≤ j₂) :
    mergeAdj a ha j₁ ≤ mergeAdj a ha j₂ := by
  rw [Fin.le_def] at h ⊢
  dsimp only [mergeAdj]
  split_ifs <;> dsimp <;> omega

private lemma abs_sub_mergeAdj_le {m : ℕ} (a : ℕ) (ha : a < m) (j₁ j₂ : Fin (m + 1)) :
    |(((mergeAdj a ha j₁ : Fin m) : ℕ) : ℤ) - (((mergeAdj a ha j₂ : Fin m) : ℕ) : ℤ)| ≤
      |((j₁ : ℕ) : ℤ) - ((j₂ : ℕ) : ℤ)| := by
  apply int_abs_le_abs_of_bounds
  dsimp only [mergeAdj]
  split_ifs <;> dsimp <;> omega

private lemma mergeAdj_eq_of_pair {m : ℕ} (a : ℕ) (ha : a < m) {j₁ j₂ : Fin (m + 1)}
    (h₁ : j₁.val = a ∨ j₁.val = a + 1) (h₂ : j₂.val = a ∨ j₂.val = a + 1) :
    mergeAdj a ha j₁ = mergeAdj a ha j₂ := by
  dsimp only [mergeAdj]
  split_ifs <;> ext <;> dsimp <;> omega

private def mergeAdjEquiv {m : ℕ} (a : ℕ) (ha : a < m) (q : Fin (m + 1))
    (hq : q.val = a ∨ q.val = a + 1) :
    {j : Fin (m + 1) // j ≠ q} ≃ Fin m where
  toFun j := mergeAdj a ha j.1
  invFun i :=
    if hqa : q.val = a then
      if hi : i.val < a then
        ⟨⟨i.val, by have := i.isLt; omega⟩,
          by intro he; have := congrArg Fin.val he; dsimp at this; omega⟩
      else
        ⟨⟨i.val + 1, by have := i.isLt; omega⟩,
          by intro he; have := congrArg Fin.val he; dsimp at this; omega⟩
    else
      if hi : i.val ≤ a then
        ⟨⟨i.val, by have := i.isLt; omega⟩,
          by intro he; have := congrArg Fin.val he; dsimp at this; omega⟩
      else
        ⟨⟨i.val + 1, by have := i.isLt; omega⟩,
          by intro he; have := congrArg Fin.val he; dsimp at this; omega⟩
  left_inv j := by
    have hjne := Fin.val_ne_of_ne j.2
    by_cases hqa : q.val = a
    · by_cases hj : j.1.val ≤ a
      · have hjlt : j.1.val < a := by omega
        ext; simp [mergeAdj, hqa, hj, hjlt]
      · have hjge : ¬ (j.1.val - 1 < a) := by omega
        ext; simp [mergeAdj, hqa, hj, hjge]; omega
    · have hqa1 : q.val = a + 1 := hq.resolve_left hqa
      by_cases hj : j.1.val ≤ a
      · ext; simp [mergeAdj, hqa, hj]
      · have hjgt : ¬ (j.1.val - 1 ≤ a) := by omega
        ext; simp [mergeAdj, hqa, hj, hjgt]; omega
  right_inv i := by
    by_cases hqa : q.val = a
    · by_cases hi : i.val < a
      · have hile : i.val ≤ a := by omega
        ext; simp [mergeAdj, hqa, hi, hile]
      · have higt : ¬ (i.val + 1 ≤ a) := by omega
        ext; simp [mergeAdj, hqa, hi, higt]
    · by_cases hi : i.val ≤ a
      · ext; simp [mergeAdj, hqa, hi]
      · have higt : ¬ (i.val + 1 ≤ a) := by omega
        ext; simp [mergeAdj, hqa, hi, higt]

private lemma sameCycle_swap_mul_self_apply_iff {V : Type*} [DecidableEq V]
    {τ : Perm V} {p x y : V} (hx : x ≠ p) (hy : y ≠ p) :
    (Equiv.swap p (τ p) * τ).SameCycle x y ↔ τ.SameCycle x y := by
  by_cases hp : τ p = p
  · rw [hp, Equiv.swap_self, ← Perm.one_def, one_mul]
  let φ : Perm V := Equiv.swap p (τ p) * τ
  have hφp : φ p = p := by simp [φ]
  have hnot_φ : ∀ z : V, z ≠ p → ¬ φ.SameCycle z p := fun z hz hsc ↦
    hz (hsc.eq_of_right hφp)
  have hτ_eq : Equiv.swap (τ p) p * φ = τ := by
    simp [φ, Equiv.swap_comm, Equiv.swap_mul_self_mul]
  constructor
  · intro hφxy
    have hper : p ∈ Function.periodicPts (φ : V → V) :=
      ⟨1, Nat.one_pos, by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hφp⟩
    have hsc_tp : (Equiv.swap (τ p) p * φ).SameCycle (τ p) p :=
      TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle hper (hnot_φ (τ p) hp)
    rw [← hτ_eq]
    exact hsc_tp.swap_mul_of_sameCycle hφxy
  · intro hτxy
    rw [← hτ_eq] at hτxy
    rcases hτxy.sameCycle_or_of_swap_mul with hφxy | ⟨h1, h2⟩
    · exact hφxy
    · exact (h1.resolve_right (hnot_φ x hx)).trans (h2.resolve_right (hnot_φ y hy)).symm

/-! ### Phase 2 key adjacency inequality -/

private lemma exists_min_peak_adjacent {V : Type*} [DecidableEq V] {n : ℕ}
    (hn : 2 ≤ n) {A B : Finset V} {M_A M_B : V ≃ Fin n}
    (hH : SatisfiesCycleContractionHyp A B M_A M_B)
    (hno_fix : ∀ v : V, M_A v ≠ M_B v)
    (hall_sd : ∀ v : V, v ∈ symmDiff A B) :
    ∃ m : Fin n,
      let f : Perm (Fin n) := M_B.symm.trans M_A
      f m < m ∧ f.symm m < m ∧
      M_B.symm m ∈ A \ B ∧ M_A.symm m ∈ B \ A ∧
      |(((f m : Fin n) : ℕ) : ℤ) - (((f.symm m : Fin n) : ℕ) : ℤ)| ≤ 1 := by
  let f : Perm (Fin n) := M_B.symm.trans M_A
  have hf_ne : ∀ j : Fin n, f j ≠ j := fun j hj ↦
    hno_fix (M_B.symm j) (by simpa [f] using hj)
  have hfsymm_ne : ∀ j : Fin n, f.symm j ≠ j := fun j hj ↦
    hno_fix (M_A.symm j) (by simpa [f] using hj.symm)
  let S : Finset (Fin n) := univ.filter (fun j : Fin n ↦ f j < j ∧ f.symm j < j)
  have hS_ne : S.Nonempty := by
    let top : Fin n := ⟨n - 1, by omega⟩
    refine ⟨top, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · exact lt_of_le_of_ne (Fin.le_def.mpr (by have := (f top).isLt; dsimp [top]; omega))
        (hf_ne top)
    · exact lt_of_le_of_ne (Fin.le_def.mpr (by have := (f.symm top).isLt; dsimp [top]; omega))
        (hfsymm_ne top)
  let m : Fin n := S.min' hS_ne
  obtain ⟨-, hfm_lt, hfsymm_lt⟩ := mem_filter.mp (min'_mem S hS_ne)
  have hm_min : ∀ n' : Fin n, n' < m → ¬ (f n' < n' ∧ f.symm n' < n') := fun n' hn' hmem ↦
    not_lt_of_ge (min'_le S n' (mem_filter.mpr ⟨mem_univ _, hmem⟩)) hn'
  let u_B : V := M_B.symm m
  let u_A : V := M_A.symm m
  have hu_B_lt : M_A u_B < M_B u_B := by
    change f m < M_B (M_B.symm m)
    rwa [M_B.apply_symm_apply]
  have hu_A_lt : M_B u_A < M_A u_A := by
    change f.symm m < M_A (M_A.symm m)
    rwa [M_A.apply_symm_apply]
  have hu_B_mem : u_B ∈ A \ B := by
    rcases mem_symmDiff.mp (hall_sd u_B) with hAB | hBA
    · exact mem_sdiff.mpr hAB
    · exact (not_lt_of_ge (hH.2.1.2 u_B (mem_sdiff.mpr hBA)) hu_B_lt).elim
  have hu_A_mem : u_A ∈ B \ A := by
    rcases mem_symmDiff.mp (hall_sd u_A) with hAB | hBA
    · exact (not_lt_of_ge (hH.2.1.1 u_A (mem_sdiff.mpr hAB)) hu_A_lt).elim
    · exact mem_sdiff.mpr hBA
  refine ⟨m, hfm_lt, hfsymm_lt, hu_B_mem, hu_A_mem, ?_⟩
  change |(((f m : Fin n) : ℕ) : ℤ) - (((f.symm m : Fin n) : ℕ) : ℤ)| ≤ 1
  by_contra hgt
  rw [abs_le, not_and_or] at hgt
  set a_val : ℕ := (f m).val
  set b_val : ℕ := (f.symm m).val
  have hfm_val : a_val < m.val := Fin.lt_def.mp hfm_lt
  have hfsymm_val : b_val < m.val := Fin.lt_def.mp hfsymm_lt
  let k : ℕ := min a_val b_val + 1
  have hk_lt_m : k < m.val := by dsimp [k]; omega
  let n' : Fin n := ⟨k, lt_trans hk_lt_m m.isLt⟩
  have hn'_val : n'.val = k := rfl
  have hn'_lt_m : n' < m := Fin.lt_def.mpr hk_lt_m
  have hn'_ne_fm : n' ≠ f m := by
    intro he; have h := congrArg Fin.val he; rw [hn'_val] at h; dsimp [k] at h; omega
  have hn'_ne_fsymm : n' ≠ f.symm m := by
    intro he; have h := congrArg Fin.val he; rw [hn'_val] at h; dsimp [k] at h; omega
  have hlow : f m < n' ∨ f.symm m < n' := by
    rw [Fin.lt_def, Fin.lt_def, hn'_val]; dsimp [k]; omega
  have hhigh : n' < f m ∨ n' < f.symm m := by
    rw [Fin.lt_def, Fin.lt_def, hn'_val]; dsimp [k]; omega
  have hMB_uB : M_B u_B = m := M_B.apply_symm_apply m
  have hMA_uB : M_A u_B = f m := rfl
  have hMA_uA : M_A u_A = m := M_A.apply_symm_apply m
  have hMB_uA : M_B u_A = f.symm m := rfl
  have hmin_uB : min (M_A u_B) (M_B u_B) = f m := by
    rw [hMA_uB, hMB_uB]; exact min_eq_left hfm_lt.le
  have hmax_uB : max (M_A u_B) (M_B u_B) = m := by
    rw [hMA_uB, hMB_uB]; exact max_eq_right hfm_lt.le
  have hmin_uA : min (M_A u_A) (M_B u_A) = f.symm m := by
    rw [hMA_uA, hMB_uA]; exact min_eq_right hfsymm_lt.le
  have hmax_uA : max (M_A u_A) (M_B u_A) = m := by
    rw [hMA_uA, hMB_uA]; exact max_eq_left hfsymm_lt.le
  have hcontra : ∀ (v₂ : V) (m' : Fin n),
      min (M_A v₂) (M_B v₂) = n' → max (M_A v₂) (M_B v₂) = m' → m' ≠ m → False := by
    intro v₂ m' hmin₂ hmax₂ hm'_ne
    rcases lt_or_gt_of_ne hm'_ne with hm'_lt | hm'_gt
    · rcases hlow with h1 | h1
      · exact hH.2.2 ⟨u_B, hall_sd u_B, v₂, hall_sd v₂,
          by rw [hmin_uB, hmin₂]; exact h1, by rw [hmax₂, hmax_uB]; exact hm'_lt⟩
      · exact hH.2.2 ⟨u_A, hall_sd u_A, v₂, hall_sd v₂,
          by rw [hmin_uA, hmin₂]; exact h1, by rw [hmax₂, hmax_uA]; exact hm'_lt⟩
    · rcases hhigh with h2 | h2
      · exact hH.2.2 ⟨v₂, hall_sd v₂, u_B, hall_sd u_B,
          by rw [hmin₂, hmin_uB]; exact h2, by rw [hmax_uB, hmax₂]; exact hm'_gt⟩
      · exact hH.2.2 ⟨v₂, hall_sd v₂, u_A, hall_sd u_A,
          by rw [hmin₂, hmin_uA]; exact h2, by rw [hmax_uA, hmax₂]; exact hm'_gt⟩
  have hor : n' < f n' ∨ n' < f.symm n' := by
    have hnot := hm_min n' hn'_lt_m
    rcases lt_or_gt_of_ne (hf_ne n') with h1 | h1
    · rcases lt_or_gt_of_ne (hfsymm_ne n') with h2 | h2
      · exact (hnot ⟨h1, h2⟩).elim
      · exact Or.inr h2
    · exact Or.inl h1
  rcases hor with hfn' | hfsymmn'
  · let v₂ : V := M_B.symm n'
    have hMA₂ : M_A v₂ = f n' := rfl
    have hMB₂ : M_B v₂ = n' := M_B.apply_symm_apply n'
    have hfn'_ne : f n' ≠ m := fun he ↦ hn'_ne_fsymm (by rw [← he, f.symm_apply_apply])
    exact hcontra v₂ (f n') (by rw [hMA₂, hMB₂, min_eq_right hfn'.le])
      (by rw [hMA₂, hMB₂, max_eq_left hfn'.le]) hfn'_ne
  · let v₂ : V := M_A.symm n'
    have hMA₂ : M_A v₂ = n' := M_A.apply_symm_apply n'
    have hMB₂ : M_B v₂ = f.symm n' := rfl
    have hfsymmn'_ne : f.symm n' ≠ m := fun he ↦ hn'_ne_fm (by rw [← he, f.apply_symm_apply])
    exact hcontra v₂ (f.symm n') (by rw [hMA₂, hMB₂, min_eq_left hfsymmn'.le])
      (by rw [hMA₂, hMB₂, max_eq_right hfsymmn'.le]) hfsymmn'_ne

/-! ### Cardinality preservation helpers -/

private lemma card_subtype_inter_ne {V : Type*} [DecidableEq V] (S C : Finset V) (v : V) :
    ((S.subtype (· ≠ v)) ∩ (C.subtype (· ≠ v))).card = ((S ∩ C).erase v).card := by
  have heq : (S.subtype (· ≠ v)) ∩ (C.subtype (· ≠ v)) = (S ∩ C).subtype (· ≠ v) := by
    ext x; simp
  rw [heq, card_subtype, filter_ne']

private lemma card_subtype_inter_ne₂ {V : Type*} [DecidableEq V] (S C : Finset V) (u₁ u₂ : V) :
    ((S.subtype (fun x ↦ x ≠ u₁ ∧ x ≠ u₂)) ∩ (C.subtype (fun x ↦ x ≠ u₁ ∧ x ≠ u₂))).card =
      (((S ∩ C).erase u₁).erase u₂).card := by
  have heq : (S.subtype (fun x ↦ x ≠ u₁ ∧ x ≠ u₂)) ∩ (C.subtype (fun x ↦ x ≠ u₁ ∧ x ≠ u₂)) =
      (S ∩ C).subtype (fun x ↦ x ≠ u₁ ∧ x ≠ u₂) := by
    ext x; simp
  have hfilt : (S ∩ C).filter (fun x ↦ x ≠ u₁ ∧ x ≠ u₂) = ((S ∩ C).erase u₁).erase u₂ := by
    ext x; simp only [mem_filter, mem_erase]; tauto
  rw [heq, card_subtype, hfilt]

private lemma abs_sub_card_erase_eq {V : Type*} [DecidableEq V] {A B C : Finset V} {v : V}
    (hv : v ∉ symmDiff A B) :
    ((A ∩ C).card : ℤ) - ((B ∩ C).card : ℤ) =
      (((A ∩ C).erase v).card : ℤ) - (((B ∩ C).erase v).card : ℤ) := by
  have hvAB : v ∈ A ↔ v ∈ B := by
    simp only [mem_symmDiff] at hv
    tauto
  by_cases hvAC : v ∈ A ∩ C
  · have hvBC : v ∈ B ∩ C := by
      rw [mem_inter] at hvAC ⊢
      exact ⟨hvAB.mp hvAC.1, hvAC.2⟩
    have h1 := card_erase_add_one hvAC
    have h2 := card_erase_add_one hvBC
    omega
  · have hvBC : v ∉ B ∩ C := by
      rw [mem_inter] at hvAC ⊢
      tauto
    rw [erase_eq_of_notMem hvAC, erase_eq_of_notMem hvBC]

private lemma abs_sub_card_erase₂_eq {V : Type*} [DecidableEq V] {A B C : Finset V} {u_B u_A : V}
    (hu_B : u_B ∈ A \ B) (hu_A : u_A ∈ B \ A)
    (hC_iff : u_B ∈ C ↔ u_A ∈ C) :
    ((A ∩ C).card : ℤ) - ((B ∩ C).card : ℤ) =
      ((((A ∩ C).erase u_B).erase u_A).card : ℤ) -
        ((((B ∩ C).erase u_B).erase u_A).card : ℤ) := by
  obtain ⟨huBA, huBB⟩ := mem_sdiff.mp hu_B
  obtain ⟨huAB, huAA⟩ := mem_sdiff.mp hu_A
  by_cases huC : u_B ∈ C
  · have huAC : u_A ∈ C := hC_iff.mp huC
    have h1 : u_B ∈ A ∩ C := mem_inter.mpr ⟨huBA, huC⟩
    have h2 : u_A ∉ (A ∩ C).erase u_B := fun h ↦ huAA (mem_inter.mp (mem_of_mem_erase h)).1
    have h3 : u_B ∉ B ∩ C := fun h ↦ huBB (mem_inter.mp h).1
    have h4 : u_A ∈ B ∩ C := mem_inter.mpr ⟨huAB, huAC⟩
    rw [erase_eq_of_notMem h2, erase_eq_of_notMem h3]
    have hc1 := card_erase_add_one h1
    have hc2 := card_erase_add_one h4
    omega
  · have huAC : u_A ∉ C := mt hC_iff.mpr huC
    have h1 : u_B ∉ A ∩ C := fun h ↦ huC (mem_inter.mp h).2
    have h2 : u_A ∉ A ∩ C := fun h ↦ huAC (mem_inter.mp h).2
    have h3 : u_B ∉ B ∩ C := fun h ↦ huC (mem_inter.mp h).2
    have h4 : u_A ∉ B ∩ C := fun h ↦ huAC (mem_inter.mp h).2
    rw [erase_eq_of_notMem h1, erase_eq_of_notMem h2,
      erase_eq_of_notMem h3, erase_eq_of_notMem h4]

/-! ### Individual contraction step lemmas -/

private lemma step_fixed_point {V : Type} [DecidableEq V] {m : ℕ}
    {A B C : Finset V} {M_A M_B : V ≃ Fin (m + 1)}
    (hH : SatisfiesCycleContractionHyp A B M_A M_B)
    {v₀ v : V} (hv : M_A v = M_B v)
    (hC : ∀ x : V, x ∈ C ↔ Perm.SameCycle (M_A.trans M_B.symm) v₀ x)
    (ih : ∀ {W : Type} [DecidableEq W] {A' B' C' : Finset W} {M_A' M_B' : W ≃ Fin m},
      SatisfiesCycleContractionHyp A' B' M_A' M_B' →
      ∀ {w₀ : W}, (∀ w : W, w ∈ C' ↔ Perm.SameCycle (M_A'.trans M_B'.symm) w₀ w) →
      |((A' ∩ C').card : ℤ) - ((B' ∩ C').card : ℤ)| ≤ 1) :
    |((A ∩ C).card : ℤ) - ((B ∩ C).card : ℤ)| ≤ 1 := by
  by_cases hv₀ : v₀ = v
  · subst hv₀
    have hτv : (M_A.trans M_B.symm) v₀ = v₀ := by simp [hv]
    have hC_eq : C = {v₀} := by
      ext x
      rw [hC, mem_singleton]
      exact ⟨fun h ↦ (h.eq_of_left hτv).symm, fun h ↦ h ▸ Perm.SameCycle.refl _ _⟩
    subst hC_eq
    have hAC : (A ∩ {v₀}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
    have hBC : (B ∩ {v₀}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
    rw [abs_le]
    omega
  · let W := {u : V // u ≠ v}
    let p : Fin (m + 1) := M_A v
    let A' : Finset W := A.subtype (· ≠ v)
    let B' : Finset W := B.subtype (· ≠ v)
    let C' : Finset W := C.subtype (· ≠ v)
    let eA : W ≃ {j : Fin (m + 1) // j ≠ p} :=
      M_A.subtypeEquiv fun _ ↦ M_A.injective.ne_iff.symm
    let eB : W ≃ {j : Fin (m + 1) // j ≠ p} :=
      M_B.subtypeEquiv fun u ↦ by rw [show p = M_B v from hv]; exact M_B.injective.ne_iff.symm
    let M_A' : W ≃ Fin m := eA.trans (eraseIdxEquiv p)
    let M_B' : W ≃ Fin m := eB.trans (eraseIdxEquiv p)
    have hH' : SatisfiesCycleContractionHyp A' B' M_A' M_B' := by
      refine ⟨fun u hu ↦ ?_, ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
      · have hu' : u.1 ∉ symmDiff A B := mt (mem_symmDiff_subtype _ A B u).mpr hu
        exact (abs_sub_eraseIdxEquiv_le p (eA u) (eB u)).trans (hH.1 u.1 hu')
      · exact eraseIdxEquiv_mono p (hH.2.1.1 u.1 ((mem_sdiff_subtype _ A B u).mp hu))
      · exact eraseIdxEquiv_mono p (hH.2.1.2 u.1 ((mem_sdiff_subtype _ B A u).mp hu))
      · refine not_nested_of_mono hH.2.2 Subtype.val
          (fun u hu ↦ (mem_symmDiff_subtype _ A B u).mp hu)
          (fun _ _ h ↦ eraseIdxEquiv_mono p h) (fun _ _ h ↦ eraseIdxEquiv_mono p h)
          (fun _ _ h ↦ eraseIdxEquiv_mono p h) (fun _ _ h ↦ eraseIdxEquiv_mono p h)
    let τ : Perm V := M_A.trans M_B.symm
    have hτv : τ v = v := by simp [τ, hv]
    have hinv : ∀ x : V, τ x ≠ v ↔ x ≠ v :=
      fun x ↦ ⟨fun h he ↦ h (by rw [he, hτv]), fun h he ↦ h (τ.injective (he.trans hτv.symm))⟩
    have hτ'_eq : M_A'.trans M_B'.symm = τ.subtypePerm hinv := by
      ext u
      have hMB' : M_B' ⟨τ u.1, (hinv u.1).mpr u.2⟩ = M_A' u :=
        congrArg (eraseIdxEquiv p) (Subtype.ext (by
          dsimp [eA, eB, Equiv.subtypeEquiv, τ]
          exact M_B.apply_symm_apply (M_A u.1)))
      have happ : (M_A'.trans M_B'.symm) u = ⟨τ u.1, (hinv u.1).mpr u.2⟩ := by
        simpa using congrArg M_B'.symm hMB'.symm
      exact congrArg Subtype.val happ
    let w₀ : W := ⟨v₀, hv₀⟩
    have hC' : ∀ w : W, w ∈ C' ↔ Perm.SameCycle (M_A'.trans M_B'.symm) w₀ w := by
      intro w
      rw [mem_subtype, hC, hτ'_eq, Perm.sameCycle_subtypePerm]
    have hnot_vC : v ∉ C := by
      rw [hC]
      exact fun hsc ↦ hv₀ (hsc.eq_of_right hτv)
    have hAC_eq : (A' ∩ C').card = (A ∩ C).card := by
      rw [card_subtype_inter_ne, erase_eq_of_notMem (fun h ↦ hnot_vC (mem_inter.mp h).2)]
    have hBC_eq : (B' ∩ C').card = (B ∩ C).card := by
      rw [card_subtype_inter_ne, erase_eq_of_notMem (fun h ↦ hnot_vC (mem_inter.mp h).2)]
    rw [← hAC_eq, ← hBC_eq]
    exact ih hH' hC'

private lemma step_outside_symmDiff {V : Type} [DecidableEq V] {m : ℕ}
    {A B C : Finset V} {M_A M_B : V ≃ Fin (m + 1)}
    (hH : SatisfiesCycleContractionHyp A B M_A M_B)
    (hfix : ∀ x : V, M_A x ≠ M_B x)
    {v₀ v : V} (hv_sd : v ∉ symmDiff A B)
    (hC : ∀ x : V, x ∈ C ↔ Perm.SameCycle (M_A.trans M_B.symm) v₀ x)
    (ih : ∀ {W : Type} [DecidableEq W] {A' B' C' : Finset W} {M_A' M_B' : W ≃ Fin m},
      SatisfiesCycleContractionHyp A' B' M_A' M_B' →
      ∀ {w₀ : W}, (∀ w : W, w ∈ C' ↔ Perm.SameCycle (M_A'.trans M_B'.symm) w₀ w) →
      |((A' ∩ C').card : ℤ) - ((B' ∩ C').card : ℤ)| ≤ 1) :
    |((A ∩ C).card : ℤ) - ((B ∩ C).card : ℤ)| ≤ 1 := by
  obtain ⟨hd1, hd2⟩ := abs_le.mp (hH.1 v hv_sd)
  have hne_val : (M_A v).val ≠ (M_B v).val := Fin.val_ne_of_ne (hfix v)
  let a : ℕ := min (M_A v).val (M_B v).val
  have ha_lt : a < m := by
    have := (M_A v).isLt
    have := (M_B v).isLt
    dsimp [a]; omega
  have hMAv_pair : (M_A v).val = a ∨ (M_A v).val = a + 1 := by dsimp [a]; omega
  have hMBv_pair : (M_B v).val = a ∨ (M_B v).val = a + 1 := by dsimp [a]; omega
  let τ : Perm V := M_A.trans M_B.symm
  have hτv_ne : τ v ≠ v := fun he ↦ hfix v (by simpa [τ] using congrArg M_B he)
  let v₁ : V := if v₀ = v then τ v else v₀
  have hv₁_ne : v₁ ≠ v := by dsimp [v₁]; split_ifs with h; exacts [hτv_ne, h]
  have hC₁ : ∀ x : V, x ∈ C ↔ τ.SameCycle v₁ x := by
    intro x; rw [hC]; dsimp [v₁]; split_ifs with h
    · subst h; exact τ.sameCycle_apply_left.symm
    · rfl
  let W := {u : V // u ≠ v}
  let A' : Finset W := A.subtype (· ≠ v)
  let B' : Finset W := B.subtype (· ≠ v)
  let C' : Finset W := C.subtype (· ≠ v)
  let eA : W ≃ {j : Fin (m + 1) // j ≠ M_A v} :=
    M_A.subtypeEquiv fun _ ↦ M_A.injective.ne_iff.symm
  let eB : W ≃ {j : Fin (m + 1) // j ≠ M_B v} :=
    M_B.subtypeEquiv fun _ ↦ M_B.injective.ne_iff.symm
  let M_A' : W ≃ Fin m := eA.trans (mergeAdjEquiv a ha_lt (M_A v) hMAv_pair)
  let M_B' : W ≃ Fin m := eB.trans (mergeAdjEquiv a ha_lt (M_B v) hMBv_pair)
  have hMA'_apply : ∀ u : W, M_A' u = mergeAdj a ha_lt (M_A u.1) := fun _ ↦ rfl
  have hMB'_apply : ∀ u : W, M_B' u = mergeAdj a ha_lt (M_B u.1) := fun _ ↦ rfl
  have hH' : SatisfiesCycleContractionHyp A' B' M_A' M_B' := by
    refine ⟨fun u hu ↦ ?_, ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
    · have hu' : u.1 ∉ symmDiff A B := mt (mem_symmDiff_subtype _ A B u).mpr hu
      rw [hMA'_apply, hMB'_apply]
      exact (abs_sub_mergeAdj_le a ha_lt (M_A u.1) (M_B u.1)).trans (hH.1 u.1 hu')
    · rw [hMA'_apply, hMB'_apply]
      exact mergeAdj_mono a ha_lt (hH.2.1.1 u.1 ((mem_sdiff_subtype _ A B u).mp hu))
    · rw [hMA'_apply, hMB'_apply]
      exact mergeAdj_mono a ha_lt (hH.2.1.2 u.1 ((mem_sdiff_subtype _ B A u).mp hu))
    · refine not_nested_of_mono hH.2.2 Subtype.val
        (fun u hu ↦ (mem_symmDiff_subtype _ A B u).mp hu)
        (fun _ _ h ↦ mergeAdj_mono a ha_lt h) (fun _ _ h ↦ mergeAdj_mono a ha_lt h)
        (fun _ _ h ↦ mergeAdj_mono a ha_lt h) (fun _ _ h ↦ mergeAdj_mono a ha_lt h)
  let φ : Perm V := Equiv.swap v (τ v) * τ
  have hφv : φ v = v := by simp [φ]
  have hφ_inv : ∀ x : V, φ x ≠ v ↔ x ≠ v :=
    fun x ↦ ⟨fun h he ↦ h (by rw [he, hφv]), fun h he ↦ h (φ.injective (he.trans hφv.symm))⟩
  have hτ'_eq : M_A'.trans M_B'.symm = φ.subtypePerm hφ_inv := by
    ext u
    have hMB' : M_B' ⟨φ u.1, (hφ_inv u.1).mpr u.2⟩ = M_A' u := by
      rw [hMA'_apply, hMB'_apply]
      dsimp only
      by_cases hτu : τ u.1 = v
      · have hφu : φ u.1 = τ v := by simp [φ, hτu]
        have hMAu : M_A u.1 = M_B v := by simpa [τ] using congrArg M_B hτu
        have hMBτv : M_B (τ v) = M_A v := by simp [τ]
        rw [hφu, hMAu, hMBτv]
        exact mergeAdj_eq_of_pair a ha_lt hMAv_pair hMBv_pair
      · have hτu_ne_τv : τ u.1 ≠ τ v := fun he ↦ u.2 (τ.injective he)
        have hφu : φ u.1 = τ u.1 := by
          simp [φ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hτu hτu_ne_τv]
        rw [hφu]
        simp [τ]
    have happ : (M_A'.trans M_B'.symm) u = ⟨φ u.1, (hφ_inv u.1).mpr u.2⟩ := by
      simpa using congrArg M_B'.symm hMB'.symm
    exact congrArg Subtype.val happ
  let w₀ : W := ⟨v₁, hv₁_ne⟩
  have hC' : ∀ w : W, w ∈ C' ↔ Perm.SameCycle (M_A'.trans M_B'.symm) w₀ w := by
    intro w
    rw [mem_subtype, hC₁, hτ'_eq, Perm.sameCycle_subtypePerm,
      sameCycle_swap_mul_self_apply_iff w₀.2 w.2]
  have hih := ih hH' hC'
  rw [card_subtype_inter_ne, card_subtype_inter_ne] at hih
  rwa [abs_sub_card_erase_eq hv_sd]

private lemma step_isolated_two_cycle {V : Type} [DecidableEq V] {m₂ : ℕ}
    {A B C : Finset V} {M_A M_B : V ≃ Fin (m₂ + 2)}
    (hH : SatisfiesCycleContractionHyp A B M_A M_B)
    (hall_sd : ∀ x : V, x ∈ symmDiff A B)
    (m_pk : Fin (m₂ + 2))
    (hfm_lt : (M_B.symm.trans M_A) m_pk < m_pk)
    (hu_B_mem : M_B.symm m_pk ∈ A \ B)
    (hu_A_mem : M_A.symm m_pk ∈ B \ A)
    (hfeq : (M_B.symm.trans M_A) m_pk = (M_B.symm.trans M_A).symm m_pk)
    {v₀ : V} (hC : ∀ x : V, x ∈ C ↔ Perm.SameCycle (M_A.trans M_B.symm) v₀ x)
    (ih : ∀ {W : Type} [DecidableEq W] {A' B' C' : Finset W} {M_A' M_B' : W ≃ Fin m₂},
      SatisfiesCycleContractionHyp A' B' M_A' M_B' →
      ∀ {w₀ : W}, (∀ w : W, w ∈ C' ↔ Perm.SameCycle (M_A'.trans M_B'.symm) w₀ w) →
      |((A' ∩ C').card : ℤ) - ((B' ∩ C').card : ℤ)| ≤ 1) :
    |((A ∩ C).card : ℤ) - ((B ∩ C).card : ℤ)| ≤ 1 := by
  have hfin : Finite V := Finite.of_equiv (Fin (m₂ + 2)) M_A.symm
  let u_B : V := M_B.symm m_pk
  let u_A : V := M_A.symm m_pk
  let j_star : Fin (m₂ + 2) := (M_B.symm.trans M_A) m_pk
  have hj_ne_m : j_star ≠ m_pk := hfm_lt.ne
  let τ : Perm V := M_A.trans M_B.symm
  have hτ_uA : τ u_A = u_B := by simp [τ, u_A, u_B]
  have hτ_uB : τ u_B = u_A := by
    have h1 : M_A u_B = j_star := rfl
    have h2 : M_B u_A = j_star := hfeq.symm
    calc τ u_B = M_B.symm j_star := by simp [τ, h1]
      _ = u_A := by rw [← h2, M_B.symm_apply_apply]
  have hpair_orbit : ∀ k : ℕ, (τ ^ k) u_B = u_B ∨ (τ ^ k) u_B = u_A := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ihk =>
      rw [pow_succ', Perm.mul_apply]
      rcases ihk with hk | hk
      · rw [hk, hτ_uB]; exact Or.inr rfl
      · rw [hk, hτ_uA]; exact Or.inl rfl
  have hsc_uB_iff : ∀ x : V, τ.SameCycle u_B x ↔ x = u_B ∨ x = u_A := by
    intro x
    refine ⟨fun hsc ↦ ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
      exact hpair_orbit k
    · rintro (rfl | rfl)
      · exact Perm.SameCycle.refl _ _
      · exact ⟨1, by simpa using hτ_uB⟩
  by_cases hv₀_pair : v₀ = u_B ∨ v₀ = u_A
  · have hC_pair : C = {u_B, u_A} := by
      ext x; rw [hC, mem_insert, mem_singleton]
      rcases hv₀_pair with rfl | rfl
      · exact hsc_uB_iff x
      · have hsc_AB : τ.SameCycle u_A u_B := ⟨1, by simpa using hτ_uA⟩
        exact ⟨fun h ↦ (hsc_uB_iff x).mp (hsc_AB.symm.trans h),
          fun h ↦ hsc_AB.trans ((hsc_uB_iff x).mpr h)⟩
    subst hC_pair
    obtain ⟨huBA, huBB⟩ := mem_sdiff.mp hu_B_mem
    obtain ⟨huAB, huAA⟩ := mem_sdiff.mp hu_A_mem
    have hAC_eq : A ∩ {u_B, u_A} = {u_B} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨hxA, rfl | rfl⟩
        · rfl
        · exact (huAA hxA).elim
      · rintro rfl; exact ⟨huBA, Or.inl rfl⟩
    have hBC_eq : B ∩ {u_B, u_A} = {u_A} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨hxB, rfl | rfl⟩
        · exact (huBB hxB).elim
        · rfl
      · rintro rfl; exact ⟨huAB, Or.inr rfl⟩
    rw [hAC_eq, hBC_eq, card_singleton, card_singleton]
    simp
  · push Not at hv₀_pair
    let W := {u : V // u ≠ u_B ∧ u ≠ u_A}
    let A' : Finset W := A.subtype (fun x ↦ x ≠ u_B ∧ x ≠ u_A)
    let B' : Finset W := B.subtype (fun x ↦ x ≠ u_B ∧ x ≠ u_A)
    let C' : Finset W := C.subtype (fun x ↦ x ≠ u_B ∧ x ≠ u_A)
    let j_star' : Fin (m₂ + 1) := eraseIdxEquiv m_pk ⟨j_star, hj_ne_m⟩
    let φ₁ : {j : Fin (m₂ + 2) // j ≠ m_pk ∧ j ≠ j_star} ≃ {k : Fin (m₂ + 1) // k ≠ j_star'} :=
      { toFun := fun j ↦ ⟨eraseIdxEquiv m_pk ⟨j.1, j.2.1⟩,
          fun he ↦ j.2.2 (congrArg Subtype.val ((eraseIdxEquiv m_pk).injective he))⟩
        invFun := fun k ↦
          let k₂ := (eraseIdxEquiv m_pk).symm k.1
          ⟨k₂.1, k₂.2, fun he ↦ k.2 (by
            have hk₂ : k₂ = ⟨j_star, hj_ne_m⟩ := Subtype.ext he
            exact ((eraseIdxEquiv m_pk).symm_apply_eq.mp hk₂))⟩
        left_inv := fun j ↦ by ext; simp
        right_inv := fun k ↦ by ext; simp }
    let φ₂ : {j : Fin (m₂ + 2) // j ≠ m_pk ∧ j ≠ j_star} ≃ Fin m₂ :=
      φ₁.trans (eraseIdxEquiv j_star')
    have hφ₂_mono : ∀ x y : {j : Fin (m₂ + 2) // j ≠ m_pk ∧ j ≠ j_star},
        x.1 ≤ y.1 → φ₂ x ≤ φ₂ y := fun _ _ hxy ↦
      eraseIdxEquiv_mono j_star' (eraseIdxEquiv_mono m_pk hxy)
    let eA : W ≃ {j : Fin (m₂ + 2) // j ≠ m_pk ∧ j ≠ j_star} :=
      M_A.subtypeEquiv fun u ↦ by
        have h1 : M_A u_A = m_pk := M_A.apply_symm_apply m_pk
        have h2 : M_A u_B = j_star := rfl
        rw [← h1, ← h2, M_A.injective.ne_iff, M_A.injective.ne_iff, and_comm]
    let eB : W ≃ {j : Fin (m₂ + 2) // j ≠ m_pk ∧ j ≠ j_star} :=
      M_B.subtypeEquiv fun u ↦ by
        have h1 : M_B u_B = m_pk := M_B.apply_symm_apply m_pk
        have h2 : M_B u_A = j_star := hfeq.symm
        rw [← h1, ← h2, M_B.injective.ne_iff, M_B.injective.ne_iff]
    let M_A' : W ≃ Fin m₂ := eA.trans φ₂
    let M_B' : W ≃ Fin m₂ := eB.trans φ₂
    have hH' : SatisfiesCycleContractionHyp A' B' M_A' M_B' := by
      refine ⟨fun u hu ↦ ?_, ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
      · exact (hu ((mem_symmDiff_subtype _ A B u).mpr (hall_sd u.1))).elim
      · exact hφ₂_mono (eA u) (eB u) (hH.2.1.1 u.1 ((mem_sdiff_subtype _ A B u).mp hu))
      · exact hφ₂_mono (eB u) (eA u) (hH.2.1.2 u.1 ((mem_sdiff_subtype _ B A u).mp hu))
      · refine not_nested_of_mono hH.2.2 Subtype.val
          (fun u hu ↦ (mem_symmDiff_subtype _ A B u).mp hu)
          (fun _ _ h ↦ hφ₂_mono _ _ h) (fun _ _ h ↦ hφ₂_mono _ _ h)
          (fun _ _ h ↦ hφ₂_mono _ _ h) (fun _ _ h ↦ hφ₂_mono _ _ h)
    have hinv : ∀ x : V, (τ x ≠ u_B ∧ τ x ≠ u_A) ↔ (x ≠ u_B ∧ x ≠ u_A) := fun x ↦
      ⟨fun h ↦ ⟨fun he ↦ h.2 (he ▸ hτ_uB), fun he ↦ h.1 (he ▸ hτ_uA)⟩,
        fun h ↦ ⟨fun he ↦ h.2 (τ.injective (he.trans hτ_uA.symm)),
          fun he ↦ h.1 (τ.injective (he.trans hτ_uB.symm))⟩⟩
    have hτ'_eq : M_A'.trans M_B'.symm = τ.subtypePerm hinv := by
      ext u
      have hMB' : M_B' ⟨τ u.1, (hinv u.1).mpr u.2⟩ = M_A' u := by
        have heq : eB ⟨τ u.1, (hinv u.1).mpr u.2⟩ = eA u := Subtype.ext (by
          dsimp [eA, eB, Equiv.subtypeEquiv, τ]
          exact M_B.apply_symm_apply (M_A u.1))
        simp [M_A', M_B', heq]
      have happ : (M_A'.trans M_B'.symm) u = ⟨τ u.1, (hinv u.1).mpr u.2⟩ := by
        simpa using congrArg M_B'.symm hMB'.symm
      exact congrArg Subtype.val happ
    let w₀ : W := ⟨v₀, hv₀_pair⟩
    have hC' : ∀ w : W, w ∈ C' ↔ Perm.SameCycle (M_A'.trans M_B'.symm) w₀ w := by
      intro w; rw [mem_subtype, hC, hτ'_eq, Perm.sameCycle_subtypePerm]
    have huB_notC : u_B ∉ C := by
      rw [hC]; intro hsc
      rcases (hsc_uB_iff v₀).mp hsc.symm with h1 | h1
      · exact hv₀_pair.1 h1
      · exact hv₀_pair.2 h1
    have huA_notC : u_A ∉ C := by
      rw [hC]; intro hsc
      have hsc_BA : τ.SameCycle u_B u_A := ⟨1, by simpa using hτ_uB⟩
      rcases (hsc_uB_iff v₀).mp (hsc_BA.trans hsc.symm) with h1 | h1
      · exact hv₀_pair.1 h1
      · exact hv₀_pair.2 h1
    have hih := ih hH' hC'
    rw [card_subtype_inter_ne₂, card_subtype_inter_ne₂] at hih
    rwa [abs_sub_card_erase₂_eq hu_B_mem hu_A_mem
      ⟨fun h ↦ (huB_notC h).elim, fun h ↦ (huA_notC h).elim⟩]

private lemma step_adjacent_peak {V : Type} [DecidableEq V] {m₃ : ℕ}
    {A B C : Finset V} {M_A M_B : V ≃ Fin (m₃ + 3)}
    (hH : SatisfiesCycleContractionHyp A B M_A M_B)
    (hall_sd : ∀ x : V, x ∈ symmDiff A B)
    (m_pk : Fin (m₃ + 3))
    (hfm_lt : (M_B.symm.trans M_A) m_pk < m_pk)
    (hfsymm_lt : (M_B.symm.trans M_A).symm m_pk < m_pk)
    (hu_B_mem : M_B.symm m_pk ∈ A \ B)
    (hu_A_mem : M_A.symm m_pk ∈ B \ A)
    (hkey : |((((M_B.symm.trans M_A) m_pk : Fin (m₃ + 3)) : ℕ) : ℤ) -
      ((((M_B.symm.trans M_A).symm m_pk : Fin (m₃ + 3)) : ℕ) : ℤ)| ≤ 1)
    (hfeq : (M_B.symm.trans M_A) m_pk ≠ (M_B.symm.trans M_A).symm m_pk)
    {v₀ : V} (hC : ∀ x : V, x ∈ C ↔ Perm.SameCycle (M_A.trans M_B.symm) v₀ x)
    (ih : ∀ {W : Type} [DecidableEq W] {A' B' C' : Finset W} {M_A' M_B' : W ≃ Fin (m₃ + 1)},
      SatisfiesCycleContractionHyp A' B' M_A' M_B' →
      ∀ {w₀ : W}, (∀ w : W, w ∈ C' ↔ Perm.SameCycle (M_A'.trans M_B'.symm) w₀ w) →
      |((A' ∩ C').card : ℤ) - ((B' ∩ C').card : ℤ)| ≤ 1) :
    |((A ∩ C).card : ℤ) - ((B ∩ C).card : ℤ)| ≤ 1 := by
  let f : Perm (Fin (m₃ + 3)) := M_B.symm.trans M_A
  let u_B : V := M_B.symm m_pk
  let u_A : V := M_A.symm m_pk
  have hu_ne : u_B ≠ u_A := by
    intro he
    have h1 : u_B ∉ B := (mem_sdiff.mp hu_B_mem).2
    have h2 : u_A ∈ B := (mem_sdiff.mp hu_A_mem).1
    rw [he] at h1
    exact h1 h2
  obtain ⟨hk1, hk2⟩ := abs_le.mp hkey
  have hfne_val : (f m_pk).val ≠ (f.symm m_pk).val := Fin.val_ne_of_ne hfeq
  have hfm_val : (f m_pk).val < m_pk.val := Fin.lt_def.mp hfm_lt
  have hfsymm_val : (f.symm m_pk).val < m_pk.val := Fin.lt_def.mp hfsymm_lt
  let a : ℕ := min (f m_pk).val (f.symm m_pk).val
  have ha_lt_m : a + 1 < m_pk.val := by dsimp [a, f] at *; omega
  have ha_lt : a < m₃ + 1 := by have := m_pk.isLt; omega
  let q_A : Fin (m₃ + 2) := eraseIdxEquiv m_pk ⟨f m_pk, hfm_lt.ne⟩
  let q_B : Fin (m₃ + 2) := eraseIdxEquiv m_pk ⟨f.symm m_pk, hfsymm_lt.ne⟩
  have hqA_val : q_A.val = (f m_pk).val :=
    eraseIdxEquiv_val_of_lt m_pk ⟨f m_pk, hfm_lt.ne⟩ hfm_lt
  have hqB_val : q_B.val = (f.symm m_pk).val :=
    eraseIdxEquiv_val_of_lt m_pk ⟨f.symm m_pk, hfsymm_lt.ne⟩ hfsymm_lt
  have hqA_pair : q_A.val = a ∨ q_A.val = a + 1 := by rw [hqA_val]; dsimp [a, f] at *; omega
  have hqB_pair : q_B.val = a ∨ q_B.val = a + 1 := by rw [hqB_val]; dsimp [a, f] at *; omega
  let τ : Perm V := M_A.trans M_B.symm
  have hτ_uA : τ u_A = u_B := by simp [τ, u_A, u_B]
  have hτ_uB_ne_B : τ u_B ≠ u_B := fun he ↦ hfm_lt.ne (by simpa [τ, u_B] using congrArg M_B he)
  have hτ_uB_ne_A : τ u_B ≠ u_A := fun he ↦ hfeq (by simpa [τ, u_B, u_A] using congrArg M_B he)
  let v₁ : V := if v₀ = u_B ∨ v₀ = u_A then τ u_B else v₀
  have hv₁_ne : v₁ ≠ u_B ∧ v₁ ≠ u_A := by
    dsimp [v₁]; split_ifs with h
    · exact ⟨hτ_uB_ne_B, hτ_uB_ne_A⟩
    · push Not at h; exact h
  have hC₁ : ∀ x : V, x ∈ C ↔ τ.SameCycle v₁ x := by
    intro x; rw [hC]; dsimp [v₁]; split_ifs with h
    · rcases h with rfl | rfl
      · exact τ.sameCycle_apply_left.symm
      · rw [← τ.sameCycle_apply_left, hτ_uA, τ.sameCycle_apply_left]
    · rfl
  let W := {u : V // u ≠ u_B ∧ u ≠ u_A}
  let A' : Finset W := A.subtype (fun x ↦ x ≠ u_B ∧ x ≠ u_A)
  let B' : Finset W := B.subtype (fun x ↦ x ≠ u_B ∧ x ≠ u_A)
  let C' : Finset W := C.subtype (fun x ↦ x ≠ u_B ∧ x ≠ u_A)
  let dA : W ≃ {j : Fin (m₃ + 3) // j ≠ m_pk ∧ j ≠ f m_pk} :=
    M_A.subtypeEquiv fun u ↦ by
      have h1 : M_A u_A = m_pk := M_A.apply_symm_apply m_pk
      have h2 : M_A u_B = f m_pk := rfl
      exact ⟨fun ⟨hB, hA⟩ ↦ ⟨fun he ↦ hA (M_A.injective (he.trans h1.symm)),
          fun he ↦ hB (M_A.injective (he.trans h2.symm))⟩,
        fun ⟨hm, hf⟩ ↦ ⟨fun he ↦ hf (he ▸ h2), fun he ↦ hm (he ▸ h1)⟩⟩
  let gA : {j : Fin (m₃ + 3) // j ≠ m_pk ∧ j ≠ f m_pk} ≃ {k : Fin (m₃ + 2) // k ≠ q_A} :=
    { toFun := fun j ↦ ⟨eraseIdxEquiv m_pk ⟨j.1, j.2.1⟩,
        fun he ↦ j.2.2 (congrArg Subtype.val ((eraseIdxEquiv m_pk).injective he))⟩
      invFun := fun k ↦
        let j := (eraseIdxEquiv m_pk).symm k.1
        ⟨j.1, j.2, fun he ↦ k.2 (((eraseIdxEquiv m_pk).symm_apply_eq).mp (Subtype.ext he))⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun k ↦ by ext; simp }
  let dB : W ≃ {j : Fin (m₃ + 3) // j ≠ m_pk ∧ j ≠ f.symm m_pk} :=
    M_B.subtypeEquiv fun u ↦ by
      have h1 : M_B u_B = m_pk := M_B.apply_symm_apply m_pk
      have h2 : M_B u_A = f.symm m_pk := rfl
      exact ⟨fun ⟨hB, hA⟩ ↦ ⟨fun he ↦ hB (M_B.injective (he.trans h1.symm)),
          fun he ↦ hA (M_B.injective (he.trans h2.symm))⟩,
        fun ⟨hm, hf⟩ ↦ ⟨fun he ↦ hm (he ▸ h1), fun he ↦ hf (he ▸ h2)⟩⟩
  let gB : {j : Fin (m₃ + 3) // j ≠ m_pk ∧ j ≠ f.symm m_pk} ≃ {k : Fin (m₃ + 2) // k ≠ q_B} :=
    { toFun := fun j ↦ ⟨eraseIdxEquiv m_pk ⟨j.1, j.2.1⟩,
        fun he ↦ j.2.2 (congrArg Subtype.val ((eraseIdxEquiv m_pk).injective he))⟩
      invFun := fun k ↦
        let j := (eraseIdxEquiv m_pk).symm k.1
        ⟨j.1, j.2, fun he ↦ k.2 (((eraseIdxEquiv m_pk).symm_apply_eq).mp (Subtype.ext he))⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun k ↦ by ext; simp }
  let M_A' : W ≃ Fin (m₃ + 1) := (dA.trans gA).trans (mergeAdjEquiv a ha_lt q_A hqA_pair)
  let M_B' : W ≃ Fin (m₃ + 1) := (dB.trans gB).trans (mergeAdjEquiv a ha_lt q_B hqB_pair)
  let ψ₂ : {j : Fin (m₃ + 3) // j ≠ m_pk} → Fin (m₃ + 1) :=
    fun j ↦ mergeAdj a ha_lt (eraseIdxEquiv m_pk j)
  have hψ₂_mono : ∀ x y : {j : Fin (m₃ + 3) // j ≠ m_pk}, x.1 ≤ y.1 → ψ₂ x ≤ ψ₂ y :=
    fun _ _ h ↦ mergeAdj_mono a ha_lt (eraseIdxEquiv_mono m_pk h)
  have hMA'_apply : ∀ u : W, M_A' u = ψ₂ ⟨M_A u.1, (dA u).2.1⟩ := fun _ ↦ rfl
  have hMB'_apply : ∀ u : W, M_B' u = ψ₂ ⟨M_B u.1, (dB u).2.1⟩ := fun _ ↦ rfl
  have hH' : SatisfiesCycleContractionHyp A' B' M_A' M_B' := by
    refine ⟨fun u hu ↦ ?_, ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
    · exact (hu ((mem_symmDiff_subtype _ A B u).mpr (hall_sd u.1))).elim
    · rw [hMA'_apply, hMB'_apply]
      exact hψ₂_mono _ _ (hH.2.1.1 u.1 ((mem_sdiff_subtype _ A B u).mp hu))
    · rw [hMA'_apply, hMB'_apply]
      exact hψ₂_mono _ _ (hH.2.1.2 u.1 ((mem_sdiff_subtype _ B A u).mp hu))
    · refine not_nested_of_mono hH.2.2 Subtype.val
        (fun u hu ↦ (mem_symmDiff_subtype _ A B u).mp hu)
        (fun _ _ h ↦ hψ₂_mono _ _ h) (fun _ _ h ↦ hψ₂_mono _ _ h)
        (fun _ _ h ↦ hψ₂_mono _ _ h) (fun _ _ h ↦ hψ₂_mono _ _ h)
  let φ₁ : Perm V := Equiv.swap u_A (τ u_A) * τ
  have hφ₁_uA : φ₁ u_A = u_A := by simp [φ₁]
  have hφ₁_uB : φ₁ u_B = τ u_B := by
    simp [φ₁, hτ_uA, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hτ_uB_ne_A hτ_uB_ne_B]
  let φ₂_perm : Perm V := Equiv.swap u_B (φ₁ u_B) * φ₁
  have hφ₂_uB : φ₂_perm u_B = u_B := by simp [φ₂_perm]
  have hφ₂_uA : φ₂_perm u_A = u_A := by
    simp [φ₂_perm, hφ₁_uA, hφ₁_uB, Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hu_ne.symm hτ_uB_ne_A.symm]
  have hφ₂_inv : ∀ x : V, (φ₂_perm x ≠ u_B ∧ φ₂_perm x ≠ u_A) ↔ (x ≠ u_B ∧ x ≠ u_A) :=
    fun x ↦ ⟨fun h ↦ ⟨fun he ↦ h.1 (he ▸ hφ₂_uB), fun he ↦ h.2 (he ▸ hφ₂_uA)⟩,
      fun h ↦ ⟨fun he ↦ h.1 (φ₂_perm.injective (he.trans hφ₂_uB.symm)),
        fun he ↦ h.2 (φ₂_perm.injective (he.trans hφ₂_uA.symm))⟩⟩
  have hτ'_eq : M_A'.trans M_B'.symm = φ₂_perm.subtypePerm hφ₂_inv := by
    ext u
    have hτu_ne_B : τ u.1 ≠ u_B := fun he ↦ u.2.2 (τ.injective (he.trans hτ_uA.symm))
    have hMB' : M_B' ⟨φ₂_perm u.1, (hφ₂_inv u.1).mpr u.2⟩ = M_A' u := by
      rw [hMA'_apply, hMB'_apply]
      by_cases hτu : τ u.1 = u_A
      · have hφ₁u : φ₁ u.1 = u_B := by simp [φ₁, hτ_uA, hτu]
        have hφ₂u : φ₂_perm u.1 = τ u_B := by simp [φ₂_perm, hφ₁u, hφ₁_uB]
        have hMAu : M_A u.1 = f.symm m_pk := by simpa [τ, u_A, f] using congrArg M_B hτu
        have hMBτuB : M_B (τ u_B) = f m_pk := by simp [τ, u_B, f]
        dsimp [ψ₂]
        have h1 : eraseIdxEquiv m_pk
            ⟨M_B (φ₂_perm u.1), (dB ⟨φ₂_perm u.1, (hφ₂_inv u.1).mpr u.2⟩).2.1⟩ = q_A :=
          congrArg (eraseIdxEquiv m_pk) (Subtype.ext (by dsimp; rw [hφ₂u, hMBτuB]))
        have h2 : eraseIdxEquiv m_pk ⟨M_A u.1, (dA u).2.1⟩ = q_B :=
          congrArg (eraseIdxEquiv m_pk) (Subtype.ext hMAu)
        rw [h1, h2]
        exact mergeAdj_eq_of_pair a ha_lt hqA_pair hqB_pair
      · have hφ₁u : φ₁ u.1 = τ u.1 := by
          simp [φ₁, hτ_uA, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hτu hτu_ne_B]
        have hτu_ne_τuB : τ u.1 ≠ τ u_B := fun he ↦ u.2.1 (τ.injective he)
        have hφ₂u : φ₂_perm u.1 = τ u.1 := by
          simp [φ₂_perm, hφ₁u, hφ₁_uB, Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hτu_ne_B hτu_ne_τuB]
        have heq_sub : (⟨M_B (φ₂_perm u.1), (dB ⟨φ₂_perm u.1, (hφ₂_inv u.1).mpr u.2⟩).2.1⟩ :
            {j : Fin (m₃ + 3) // j ≠ m_pk}) = ⟨M_A u.1, (dA u).2.1⟩ :=
          Subtype.ext (by dsimp; rw [hφ₂u]; simp [τ])
        exact congrArg ψ₂ heq_sub
    have happ : (M_A'.trans M_B'.symm) u = ⟨φ₂_perm u.1, (hφ₂_inv u.1).mpr u.2⟩ := by
      simpa using congrArg M_B'.symm hMB'.symm
    exact congrArg Subtype.val happ
  let w₀ : W := ⟨v₁, hv₁_ne⟩
  have hC' : ∀ w : W, w ∈ C' ↔ Perm.SameCycle (M_A'.trans M_B'.symm) w₀ w := by
    intro w
    rw [mem_subtype, hC₁, hτ'_eq, Perm.sameCycle_subtypePerm,
      sameCycle_swap_mul_self_apply_iff w₀.2.1 w.2.1,
      sameCycle_swap_mul_self_apply_iff w₀.2.2 w.2.2]
  have hC_iff : u_B ∈ C ↔ u_A ∈ C := by
    rw [hC, hC, ← hτ_uA, τ.sameCycle_apply_right]
  have hih := ih hH' hC'
  rw [card_subtype_inter_ne₂, card_subtype_inter_ne₂] at hih
  rwa [abs_sub_card_erase₂_eq hu_B_mem hu_A_mem hC_iff]

/-! ### Strong induction on `n` over `Type 0` -/

private theorem abs_card_inter_sameCycle_sub_le_one_type0 :
    ∀ (n : ℕ) {V : Type} [DecidableEq V]
      {A B C : Finset V} {M_A M_B : V ≃ Fin n},
      SatisfiesCycleContractionHyp A B M_A M_B →
      ∀ {v₀ : V}, (∀ v : V, v ∈ C ↔ Perm.SameCycle (M_A.trans M_B.symm) v₀ v) →
      |((A ∩ C).card : ℤ) - ((B ∩ C).card : ℤ)| ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ A B C M_A M_B hH v₀ hC
    by_cases hn1 : n ≤ 1
    · have hcard_le : ∀ S : Finset V, S.card ≤ 1 := fun S ↦ by
        rw [← card_map M_A.toEmbedding]
        exact (card_le_univ _).trans (by rw [Fintype.card_fin]; exact hn1)
      have hAC := hcard_le (A ∩ C)
      have hBC := hcard_le (B ∩ C)
      rw [abs_le]
      omega
    push Not at hn1
    by_cases hfix : ∃ v : V, M_A v = M_B v
    · obtain ⟨v, hv⟩ := hfix
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact step_fixed_point hH hv hC (ih m (Nat.lt_succ_self m))
    push Not at hfix
    by_cases hph1 : ∃ v : V, v ∉ symmDiff A B
    · obtain ⟨v, hv_sd⟩ := hph1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact step_outside_symmDiff hH hfix hv_sd hC (ih m (Nat.lt_succ_self m))
    have hall_sd : ∀ v : V, v ∈ symmDiff A B := fun v ↦ by
      by_contra hnot; exact hph1 ⟨v, hnot⟩
    obtain ⟨m_pk, hfm_lt, hfsymm_lt, hu_B_mem, hu_A_mem, hkey⟩ :=
      exists_min_peak_adjacent hn1 hH hfix hall_sd
    by_cases hfeq : (M_B.symm.trans M_A) m_pk = (M_B.symm.trans M_A).symm m_pk
    · obtain ⟨m₂, rfl⟩ : ∃ m₂, n = m₂ + 2 := ⟨n - 2, by omega⟩
      exact step_isolated_two_cycle hH hall_sd m_pk hfm_lt hu_B_mem hu_A_mem hfeq hC
        (ih m₂ (by omega))
    · have hfne_val : ((M_B.symm.trans M_A) m_pk).val ≠ ((M_B.symm.trans M_A).symm m_pk).val :=
        Fin.val_ne_of_ne hfeq
      have hfm_val : ((M_B.symm.trans M_A) m_pk).val < m_pk.val := Fin.lt_def.mp hfm_lt
      have hfsymm_val : ((M_B.symm.trans M_A).symm m_pk).val < m_pk.val := Fin.lt_def.mp hfsymm_lt
      have hn3 : 3 ≤ n := by have := m_pk.isLt; omega
      obtain ⟨m₃, rfl⟩ : ∃ m₃, n = m₃ + 3 := ⟨n - 3, by omega⟩
      exact step_adjacent_peak hH hall_sd m_pk hfm_lt hfsymm_lt hu_B_mem hu_A_mem hkey hfeq hC
        (ih (m₃ + 1) (by omega))

/-! ### Main cycle balance theorems -/

private lemma sameCycle_conj_equiv {V W : Type*} (e : V ≃ W) (τ : Perm V) (v₁ v₂ : V) :
    Perm.SameCycle (e.symm.trans (τ.trans e)) (e v₁) (e v₂) ↔ τ.SameCycle v₁ v₂ := by
  let τ' : Perm W := e.symm.trans (τ.trans e)
  have hpow_nat : ∀ (k : ℕ) (v : V), (τ' ^ k) (e v) = e ((τ ^ k) v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ihk =>
      intro v
      rw [pow_succ', Perm.mul_apply, ihk, pow_succ', Perm.mul_apply]
      simp [τ']
  have hpow_int : ∀ (k : ℤ) (v : V), (τ' ^ k) (e v) = e ((τ ^ k) v) := by
    intro k v
    rcases k with m | m
    · exact hpow_nat m v
    · apply (τ' ^ (m + 1)).injective
      have h1 : (τ' ^ (m + 1)) ((τ' ^ Int.negSucc m) (e v)) = e v := by
        rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add]
        have hz : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
        rw [hz, zpow_zero, Perm.one_apply]
      have h2 : (τ ^ (m + 1)) ((τ ^ Int.negSucc m) v) = v := by
        rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add]
        have hz : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
        rw [hz, zpow_zero, Perm.one_apply]
      rw [h1, hpow_nat, h2]
  exact exists_congr fun k ↦ by rw [hpow_int, e.injective.eq_iff]

/-- Every `SameCycle` orbit `C` of `M_A.trans M_B.symm` under `SatisfiesCycleContractionHyp`
contains within one as many elements of `A` as of `B`: `||A ∩ C| - |B ∩ C|| ≤ 1`. -/
theorem abs_card_inter_sameCycle_sub_le_one {V : Type*} [DecidableEq V] {n : ℕ}
    {A B C : Finset V} {M_A M_B : V ≃ Fin n}
    (hH : SatisfiesCycleContractionHyp A B M_A M_B)
    {v₀ : V} (hC : ∀ v : V, v ∈ C ↔ Perm.SameCycle (M_A.trans M_B.symm) v₀ v) :
    |((A ∩ C).card : ℤ) - ((B ∩ C).card : ℤ)| ≤ 1 := by
  let e : V ≃ Fin n := M_B
  let A' : Finset (Fin n) := A.map e.toEmbedding
  let B' : Finset (Fin n) := B.map e.toEmbedding
  let C' : Finset (Fin n) := C.map e.toEmbedding
  let M_A' : Fin n ≃ Fin n := e.symm.trans M_A
  let M_B' : Fin n ≃ Fin n := e.symm.trans M_B
  have hmem_map : ∀ (S : Finset V) (j : Fin n), j ∈ S.map e.toEmbedding ↔ e.symm j ∈ S := by
    intro S j
    simp only [mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨v, hv, hev⟩ ↦ by rw [← hev, e.symm_apply_apply]; exact hv,
      fun hj ↦ ⟨e.symm j, hj, e.apply_symm_apply j⟩⟩
  have hsd_map : ∀ j : Fin n, j ∈ symmDiff A' B' ↔ e.symm j ∈ symmDiff A B := by
    intro j
    simp only [mem_symmDiff, A', B', hmem_map]
  have hH' : SatisfiesCycleContractionHyp A' B' M_A' M_B' := by
    refine ⟨fun j hj ↦ ?_, ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
    · exact hH.1 (e.symm j) (mt (hsd_map j).mpr hj)
    · rw [mem_sdiff, hmem_map, hmem_map, ← mem_sdiff] at hj
      exact hH.2.1.1 (e.symm j) hj
    · rw [mem_sdiff, hmem_map, hmem_map, ← mem_sdiff] at hj
      exact hH.2.1.2 (e.symm j) hj
    · exact not_nested_of_mono hH.2.2 e.symm (fun j hj ↦ (hsd_map j).mp hj)
        (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ h ↦ h)
  have hτ_conj : M_A'.trans M_B'.symm = e.symm.trans ((M_A.trans M_B.symm).trans e) := by
    ext j; simp [M_A', M_B']
  have hC' : ∀ j : Fin n, j ∈ C' ↔ Perm.SameCycle (M_A'.trans M_B'.symm) (e v₀) j := by
    intro j
    rw [hmem_map, hC, hτ_conj, ← e.apply_symm_apply j, sameCycle_conj_equiv]
    simp
  have hAC : (A' ∩ C').card = (A ∩ C).card := by rw [← map_inter, card_map]
  have hBC : (B' ∩ C').card = (B ∩ C).card := by rw [← map_inter, card_map]
  rw [← hAC, ← hBC]
  exact abs_card_inter_sameCycle_sub_le_one_type0 n hH' hC'

/-- For every vertex `v₀ : V`, the support of the cycle
`Equiv.Perm.cycleOf (M_A.trans M_B.symm) v₀` under `SatisfiesCycleContractionHyp` contains within
one as many elements of `A` as of `B`. -/
theorem abs_card_inter_cycle_sub_le_one {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {A B : Finset V} {M_A M_B : V ≃ Fin n}
    (hH : SatisfiesCycleContractionHyp A B M_A M_B) (v₀ : V) :
    |(((A ∩ (Perm.cycleOf (M_A.trans M_B.symm) v₀).support).card : ℤ) -
      ((B ∩ (Perm.cycleOf (M_A.trans M_B.symm) v₀).support).card : ℤ))| ≤ 1 := by
  let τ : Perm V := M_A.trans M_B.symm
  by_cases hfix : τ v₀ = v₀
  · have hc : Perm.cycleOf (M_A.trans M_B.symm) v₀ = 1 :=
      (Perm.cycleOf_eq_one_iff τ).mpr hfix
    simp [hc]
  · exact abs_card_inter_sameCycle_sub_le_one hH (fun v ↦ Perm.mem_support_cycleOf_iff' hfix)

/-! ### Non-vacuity and sharpness sanity check -/

/-- Concrete matching `M_A : Fin 4 ≃ Fin 4` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 3, 3 ↦ 1`) for the four-vertex
non-vacuity witness. -/
def cycleContractionExampleMA : Fin 4 ≃ Fin 4 :=
  (Equiv.swap (0 : Fin 4) 1).trans ((Equiv.swap 1 2).trans (Equiv.swap 1 3))

/-- Concrete matching `M_B : Fin 4 ≃ Fin 4` (`0 ↦ 3, 1 ↦ 2, 2 ↦ 1, 3 ↦ 0`) for the four-vertex
non-vacuity witness. -/
def cycleContractionExampleMB : Fin 4 ≃ Fin 4 :=
  (Equiv.swap (0 : Fin 4) 3).trans (Equiv.swap 1 2)

/-- Non-vacuity and sharpness witness on `Fin 4` with `A = {0, 1, 3}` and `B = {2, 3}`:
`SatisfiesCycleContractionHyp` holds with nonempty `V \ symmDiff A B = {3}`, nonempty `A \ B` and
`B \ A`, and `M_A.trans M_B.symm` forms a single four-cycle achieving the upper bound
`||A ∩ C| - |B ∩ C|| = 1`. -/
theorem satisfiesCycleContractionHyp_fin4_example :
    let A : Finset (Fin 4) := {0, 1, 3}
    let B : Finset (Fin 4) := {2, 3}
    let τ : Perm (Fin 4) := cycleContractionExampleMA.trans cycleContractionExampleMB.symm
    SatisfiesCycleContractionHyp A B cycleContractionExampleMA cycleContractionExampleMB ∧
      (Perm.cycleOf τ 0).support.card = 4 ∧
      |(((A ∩ (Perm.cycleOf τ 0).support).card : ℤ) -
        ((B ∩ (Perm.cycleOf τ 0).support).card : ℤ))| = 1 := by
  dsimp only
  let τ : Perm (Fin 4) := cycleContractionExampleMA.trans cycleContractionExampleMB.symm
  have hτ0 : τ 0 ≠ 0 := by
    unfold τ cycleContractionExampleMA cycleContractionExampleMB
    decide
  have hsupp : (Perm.cycleOf τ 0).support = univ := by
    ext x
    simp only [Perm.mem_support_cycleOf_iff' hτ0, mem_univ, iff_true]
    fin_cases x
    · exact ⟨(0 : ℕ), by unfold τ cycleContractionExampleMA cycleContractionExampleMB; decide⟩
    · exact ⟨(1 : ℕ), by unfold τ cycleContractionExampleMA cycleContractionExampleMB; decide⟩
    · exact ⟨(3 : ℕ), by unfold τ cycleContractionExampleMA cycleContractionExampleMB; decide⟩
    · exact ⟨(2 : ℕ), by unfold τ cycleContractionExampleMA cycleContractionExampleMB; decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesCycleContractionHyp_iff]
    unfold cycleContractionExampleMA cycleContractionExampleMB
    decide
  · change (Perm.cycleOf τ 0).support.card = 4
    rw [hsupp]
    decide
  · change |((({0, 1, 3} ∩ (Perm.cycleOf τ 0).support).card : ℤ) -
        (({2, 3} ∩ (Perm.cycleOf τ 0).support).card : ℤ))| = 1
    rw [hsupp]
    decide

end Papers.arxiv_2504_07663
