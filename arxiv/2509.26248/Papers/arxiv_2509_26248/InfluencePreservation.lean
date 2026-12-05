module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.PullbackDistribution
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Influence Preservation under Random 2-to-1 Minors (Proposition 1.22, §4.3)

This module proves **Proposition 1.22** (`proposition:influence:our_main_result`,
`s.introduction.tex:293-299`, `s.influence.tex:222-314`): for `p ∈ (λ, 1 - λ)`, bounded total
influence `I^{(p)}[f] ≤ γ · n` implies that any coordinate of influence at least `δ` retains
influence at least `τ` under a uniformly random 2-to-1 minor with probability at least `τ`.
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Function Cslib.BitString
open scoped BigOperators

/-! ### Proposition 1.22: Influence preservation under 2-to-1 minors (`s.influence.tex:222-314`) -/

/-- Reverse Markov inequality on `[0, 1]`: if `0 ≤ X a ≤ 1` on a finite set `s` and
`μ * |s| ≤ ∑ a ∈ s, X a`, then `(μ / 2) * |s| ≤ |{a ∈ s | μ / 2 ≤ X a}|`. -/
private theorem card_ge_half_of_sum_ge {α : Type*} (s : Finset α) (X : α → ℝ) {μ : ℝ}
    (hX1 : ∀ a ∈ s, X a ≤ 1) (hsum : μ * (s.card : ℝ) ≤ ∑ a ∈ s, X a) :
    (μ / 2) * (s.card : ℝ) ≤ ((s.filter (fun a ↦ μ / 2 ≤ X a)).card : ℝ) := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (s := s) (p := fun a ↦ μ / 2 ≤ X a)
    (f := X)).symm
  have h1 : ∑ a ∈ s.filter (fun a ↦ μ / 2 ≤ X a), X a ≤
      ((s.filter (fun a ↦ μ / 2 ≤ X a)).card : ℝ) := by
    calc ∑ a ∈ s.filter (fun a ↦ μ / 2 ≤ X a), X a
        ≤ ∑ _a ∈ s.filter (fun a ↦ μ / 2 ≤ X a), (1 : ℝ) :=
          Finset.sum_le_sum fun a ha ↦ hX1 a (Finset.mem_filter.1 ha).1
      _ = ((s.filter (fun a ↦ μ / 2 ≤ X a)).card : ℝ) := by simp
  have h2 : ∑ a ∈ s.filter (fun a ↦ ¬ μ / 2 ≤ X a), X a ≤
      (μ / 2) * ((s.filter (fun a ↦ ¬ μ / 2 ≤ X a)).card : ℝ) := by
    calc ∑ a ∈ s.filter (fun a ↦ ¬ μ / 2 ≤ X a), X a
        ≤ ∑ _a ∈ s.filter (fun a ↦ ¬ μ / 2 ≤ X a), (μ / 2) :=
          Finset.sum_le_sum fun a ha ↦ le_of_lt (not_le.1 (Finset.mem_filter.1 ha).2)
      _ = (μ / 2) * ((s.filter (fun a ↦ ¬ μ / 2 ≤ X a)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_le : ((s.filter (fun a ↦ ¬ μ / 2 ≤ X a)).card : ℝ) ≤ (s.card : ℝ) :=
    Nat.cast_le.2 (Finset.card_filter_le _ _)
  by_cases hμ : 0 ≤ μ
  · have h2' : (μ / 2) * ((s.filter (fun a ↦ ¬ μ / 2 ≤ X a)).card : ℝ) ≤ (μ / 2) * (s.card : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_le (by linarith)
    linarith
  · have hneg : (μ / 2) * (s.card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith [Nat.cast_nonneg (α := ℝ) (s.filter (fun a ↦ μ / 2 ≤ X a)).card]

/-- Extending a 2-to-1 map `π' : Fin (2 * m) → Fin m` to `Fin (2 * m + 1) → Fin (m + 1)`
by fixing the last coordinate. -/
private def extendTwoToOne {m : ℕ} (π' : Fin (2 * m) → Fin m) :
    Fin (2 * m + 1) → Fin (m + 1) :=
  fun i ↦ if h : i.1 < 2 * m then (π' ⟨i.1, h⟩).castSucc else Fin.last m

/-- Two-step decomposition of `twoToOneMaps (m + 1)`:
choosing the partner `j : Fin (2 * m + 1)` of `Fin.last (2 * m + 1)`, its image `y₀ : Fin (m + 1)`,
and a 2-to-1 map `π' ∈ twoToOneMaps m` on the remaining `2 * m` coordinates. -/
private def twoToOneStep {m : ℕ} (j : Fin (2 * m + 1)) (y₀ : Fin (m + 1))
    (π' : Fin (2 * m) → Fin m) : Fin (2 * (m + 1)) → Fin (m + 1) :=
  let σ : Equiv.Perm (Fin (2 * m + 2)) :=
    Equiv.swap (⟨j.1, by omega⟩ : Fin (2 * m + 2)) ⟨2 * m, by omega⟩
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap y₀ (Fin.last m)
  τ ∘ extendTwoToOne π' ∘ glueLastPair (2 * m) ∘ σ

/-- `twoToOneStep j y₀ π'` is 2-to-1 whenever `π'` is 2-to-1. -/
private theorem isTwoToOne_twoToOneStep {m : ℕ} (j : Fin (2 * m + 1)) (y₀ : Fin (m + 1))
    {π' : Fin (2 * m) → Fin m} (hπ' : IsTwoToOne π') :
    IsTwoToOne (twoToOneStep j y₀ π') := by
  dsimp only [twoToOneStep]
  refine IsTwoToOne.perm_comp ?_ _
  have hcomp : extendTwoToOne π' ∘ glueLastPair (2 * m) ∘
      Equiv.swap (⟨j.1, by omega⟩ : Fin (2 * m + 2)) ⟨2 * m, by omega⟩ =
      (extendTwoToOne π' ∘ glueLastPair (2 * m)) ∘
        Equiv.swap (⟨j.1, by omega⟩ : Fin (2 * m + 2)) ⟨2 * m, by omega⟩ := rfl
  rw [hcomp]
  refine IsTwoToOne.comp_perm ?_ _
  intro y
  by_cases hy : y = Fin.last m
  · subst hy
    have hEq : Finset.univ.filter
        (fun a : Fin (2 * (m + 1)) ↦ (extendTwoToOne π' ∘ glueLastPair (2 * m)) a = Fin.last m) =
        {⟨2 * m, by omega⟩, ⟨2 * m + 1, by omega⟩} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      by_cases ha : a.1 < 2 * m
      · have h1 : (glueLastPair (2 * m) a).1 = a.1 := by
          rw [glueLastPair_of_lt (by omega)]
        simp only [extendTwoToOne, h1, ha, dite_true, Fin.val_castSucc, Fin.val_last]
        have hlt : (π' ⟨a.1, ha⟩).1 < m := (π' ⟨a.1, ha⟩).2
        omega
      · have h1 : glueLastPair (2 * m) a = Fin.last (2 * m) := glueLastPair_of_ge (by omega)
        simp only [h1, extendTwoToOne, Fin.val_last, lt_irrefl, dite_false, true_iff]
        omega
    rw [hEq, Finset.card_pair]
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  · have hylt : y.1 < m := by have := y.2; have : y.1 ≠ m := fun h ↦ hy (Fin.ext h); omega
    let y' : Fin m := ⟨y.1, hylt⟩
    have hcard : (Finset.univ.filter
        (fun a : Fin (2 * (m + 1)) ↦ (extendTwoToOne π' ∘ glueLastPair (2 * m)) a = y)).card =
        (Finset.univ.filter (fun b : Fin (2 * m) ↦ π' b = y')).card := by
      refine Finset.card_bij
        (fun a ha ↦ ⟨a.1, by
          have heq := (Finset.mem_filter.1 ha).2
          by_contra hge
          push Not at hge
          have h1 : glueLastPair (2 * m) a = Fin.last (2 * m) := glueLastPair_of_ge hge
          simp [Function.comp, h1, extendTwoToOne] at heq
          exact hy heq.symm⟩)
        ?_ ?_ ?_
      · intro a ha
        have heq := (Finset.mem_filter.1 ha).2
        have halt : a.1 < 2 * m := by
          by_contra hge; push Not at hge
          have h1 : glueLastPair (2 * m) a = Fin.last (2 * m) := glueLastPair_of_ge hge
          simp [Function.comp, h1, extendTwoToOne] at heq
          exact hy heq.symm
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext ?_⟩
        have h1 : (glueLastPair (2 * m) a).1 = a.1 := by
          rw [glueLastPair_of_lt (by omega)]
        have := congrArg Fin.val heq
        simp only [Function.comp, extendTwoToOne, h1, halt, dite_true, Fin.val_castSucc] at this
        exact this
      · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h)
      · intro b hb
        refine ⟨⟨b.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        have h1 : (glueLastPair (2 * m) ⟨b.1, by omega⟩).1 = b.1 := by
          rw [glueLastPair_of_lt (by dsimp; have := b.2; omega)]
        ext
        simp only [Function.comp, extendTwoToOne, h1, b.2, dite_true, Fin.val_castSucc]
        exact congrArg Fin.val (Finset.mem_filter.1 hb).2
    exact hcard.trans (hπ' y')

/-- `twoToOneStep` is a bijection from `Fin (2 * m + 1) × Fin (m + 1) × twoToOneMaps m`
onto `twoToOneMaps (m + 1)`. -/
private theorem sum_twoToOneMaps_succ {m : ℕ} (F : (Fin (2 * (m + 1)) → Fin (m + 1)) → ℝ) :
    ∑ π ∈ twoToOneMaps (m + 1), F π =
      ∑ j : Fin (2 * m + 1), ∑ y₀ : Fin (m + 1), ∑ π' ∈ twoToOneMaps m,
        F (twoToOneStep j y₀ π') := by
  classical
  have hprod_sum :
      ∑ j : Fin (2 * m + 1), ∑ y₀ : Fin (m + 1), ∑ π' ∈ twoToOneMaps m,
        F (twoToOneStep j y₀ π') =
      ∑ t ∈ (Finset.univ : Finset (Fin (2 * m + 1))) ×ˢ
          ((Finset.univ : Finset (Fin (m + 1))) ×ˢ twoToOneMaps m),
        F (twoToOneStep t.1 t.2.1 t.2.2) := by
    simp only [Finset.sum_product]
  rw [hprod_sum]
  refine (Finset.sum_nbij (fun t ↦ twoToOneStep t.1 t.2.1 t.2.2) ?_ ?_ ?_ ?_).symm
  · intro t ht
    rw [Finset.mem_product, Finset.mem_product] at ht
    exact mem_twoToOneMaps_iff.2 (isTwoToOne_twoToOneStep t.1 t.2.1 (mem_twoToOneMaps_iff.1 ht.2.2))
  · intro t₁ ht₁ t₂ ht₂ hEq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product] at ht₁ ht₂
    -- Recover `y₀ = π (Fin.last (2 * m + 1))`.
    have hy_val : ∀ (j : Fin (2 * m + 1)) (y₀ : Fin (m + 1)) (π' : Fin (2 * m) → Fin m),
        twoToOneStep j y₀ π' (Fin.last (2 * m + 1)) = y₀ := by
      intro j y₀ π'
      have hne1 : Fin.last (2 * m + 1) ≠ (⟨j.1, by omega⟩ : Fin (2 * m + 2)) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : Fin.last (2 * m + 1) ≠ (⟨2 * m, by omega⟩ : Fin (2 * m + 2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [twoToOneStep, Equiv.swap_apply_of_ne_of_ne hne1 hne2, glueLastPair_last, extendTwoToOne]
    have hy0 : t₁.2.1 = t₂.2.1 := by
      have h := congrFun hEq (Fin.last (2 * m + 1))
      dsimp only at h
      rwa [hy_val, hy_val] at h
    -- Recover `j` as the unique index `< 2 * m + 1` mapped to `y₀`.
    have hj_val : ∀ (j : Fin (2 * m + 1)) (y₀ : Fin (m + 1)) (π' : Fin (2 * m) → Fin m),
        twoToOneStep j y₀ π' ⟨j.1, by omega⟩ = y₀ := by
      intro j y₀ π'
      have h1 : glueLastPair (2 * m) ⟨2 * m, by omega⟩ = Fin.last (2 * m) :=
        glueLastPair_of_ge le_rfl
      simp [twoToOneStep, h1, extendTwoToOne]
    have hj_ne : ∀ (j k : Fin (2 * m + 1)) (y₀ : Fin (m + 1)) (π' : Fin (2 * m) → Fin m),
        k ≠ j → twoToOneStep j y₀ π' ⟨k.1, by omega⟩ ≠ y₀ := by
      intro j k y₀ π' hkj heq
      have h21 := isTwoToOne_twoToOneStep j y₀ (mem_twoToOneMaps_iff.1 ht₁.2.2)
      -- Directly check `extendTwoToOne π' (glueLastPair (2*m) (swap j (2m) k)) ≠ last m`.
      dsimp only [twoToOneStep, Function.comp] at heq
      have hlast : extendTwoToOne π' (glueLastPair (2 * m)
          (Equiv.swap (⟨j.1, by omega⟩ : Fin (2 * m + 2)) ⟨2 * m, by omega⟩ ⟨k.1, by omega⟩)) =
          Fin.last m := by
        have := congrArg (Equiv.swap y₀ (Fin.last m)) heq
        simpa using this
      have hk_swap_lt : (Equiv.swap (⟨j.1, by omega⟩ : Fin (2 * m + 2))
          ⟨2 * m, by omega⟩ ⟨k.1, by omega⟩).1 < 2 * m := by
        by_cases hkm : k.1 = 2 * m
        · have hjlt : j.1 < 2 * m := by
            have := j.2; have : j.1 ≠ 2 * m := fun h ↦ hkj (Fin.ext (by omega)); omega
          have hkeq : (⟨k.1, by omega⟩ : Fin (2 * m + 2)) = ⟨2 * m, by omega⟩ := Fin.ext hkm
          rw [hkeq, Equiv.swap_apply_right]; exact hjlt
        · have hne1 : (⟨k.1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨j.1, by omega⟩ :=
            fun h ↦ hkj (Fin.ext (congrArg (Fin.val : Fin (2 * m + 2) → ℕ) h))
          have hne2 : (⟨k.1, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * m, by omega⟩ :=
            fun h ↦ hkm (congrArg (Fin.val : Fin (2 * m + 2) → ℕ) h)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; dsimp; omega
      have hg : (glueLastPair (2 * m) (Equiv.swap (⟨j.1, by omega⟩ : Fin (2 * m + 2))
          ⟨2 * m, by omega⟩ ⟨k.1, by omega⟩)).1 < 2 * m := by
        have hlt : (Equiv.swap (⟨j.1, by omega⟩ : Fin (2 * m + 2))
            ⟨2 * m, by omega⟩ ⟨k.1, by omega⟩).1 < 2 * m + 1 := by omega
        rw [glueLastPair_of_lt hlt]
        exact hk_swap_lt
      simp only [extendTwoToOne, hg, dite_true] at hlast
      have := congrArg Fin.val hlast
      simp only [Fin.val_castSucc, Fin.val_last] at this
      exact absurd this (Nat.ne_of_lt (Fin.is_lt _))
    have hj : t₁.1 = t₂.1 := by
      by_contra hne
      have h1 := hj_val t₁.1 t₁.2.1 t₁.2.2
      have hEq' : twoToOneStep t₁.1 t₁.2.1 t₁.2.2 = twoToOneStep t₂.1 t₂.2.1 t₂.2.2 := hEq
      rw [hEq', hy0] at h1
      exact hj_ne t₂.1 t₁.1 t₂.2.1 t₂.2.2 hne h1
    -- Recover `π'`.
    have hπ' : t₁.2.2 = t₂.2.2 := by
      funext a
      have h1 := congrFun hEq (Equiv.swap (⟨t₁.1.1, by omega⟩ : Fin (2 * m + 2))
        ⟨2 * m, by omega⟩ ⟨a.1, by omega⟩)
      dsimp only [twoToOneStep, Function.comp] at h1
      have hsw : (⟨t₁.1.1, by omega⟩ : Fin (2 * m + 2)) = ⟨t₂.1.1, by omega⟩ :=
        Fin.ext (congrArg (Fin.val : Fin (2 * m + 1) → ℕ) hj)
      rw [hsw, hy0] at h1
      have h2 := (Equiv.swap t₂.2.1 (Fin.last m)).injective h1
      simp only [Equiv.swap_apply_self] at h2
      have hgl : glueLastPair (2 * m) ⟨a.1, by omega⟩ = ⟨a.1, by omega⟩ :=
        glueLastPair_of_lt (by dsimp; have := a.2; omega)
      rw [hgl] at h2
      simp only [extendTwoToOne, a.2, dite_true] at h2
      exact Fin.castSucc_injective m h2
    exact Prod.ext hj (Prod.ext hy0 hπ')
  · intro π hπ
    have hπ2 : IsTwoToOne π := mem_twoToOneMaps_iff.1 hπ
    let y₀ : Fin (m + 1) := π (Fin.last (2 * m + 1))
    -- Fiber of `y₀` has cardinality 2, so there is a unique `j < 2 * m + 1` with `π j = y₀`.
    have hfib : (Finset.univ.filter (fun a : Fin (2 * (m + 1)) ↦ π a = y₀)).card = 2 := hπ2 y₀
    have hlast_mem : Fin.last (2 * m + 1) ∈
        Finset.univ.filter (fun a : Fin (2 * (m + 1)) ↦ π a = y₀) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have hrest_ne : ((Finset.univ.filter (fun a : Fin (2 * (m + 1)) ↦ π a = y₀)).erase
        (Fin.last (2 * m + 1))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hlast_mem, hfib]; norm_num
    obtain ⟨a₀, ha₀⟩ := hrest_ne
    have ha₀_ne : a₀ ≠ Fin.last (2 * m + 1) := Finset.ne_of_mem_erase ha₀
    have ha₀_eq : π a₀ = y₀ := (Finset.mem_filter.1 (Finset.mem_of_mem_erase ha₀)).2
    have ha₀_lt : a₀.1 < 2 * m + 1 := by
      have := a₀.2; have : a₀.1 ≠ 2 * m + 1 := fun h ↦ ha₀_ne (Fin.ext h); omega
    let j : Fin (2 * m + 1) := ⟨a₀.1, ha₀_lt⟩
    let σ : Equiv.Perm (Fin (2 * m + 2)) :=
      Equiv.swap (⟨j.1, by omega⟩ : Fin (2 * m + 2)) ⟨2 * m, by omega⟩
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap y₀ (Fin.last m)
    -- Every `b : Fin (2 * m)` satisfies `(τ ∘ π ∘ σ) b ≠ Fin.last m`.
    have hne_last : ∀ b : Fin (2 * m), (τ ∘ π ∘ σ) ⟨b.1, by omega⟩ ≠ Fin.last m := by
      intro b heq
      have hπb : π (σ ⟨b.1, by omega⟩) = y₀ := by
        have := congrArg τ heq; simpa [τ, Function.comp] using this
      have hmem : σ ⟨b.1, by omega⟩ ∈ Finset.univ.filter (fun a : Fin (2 * (m + 1)) ↦ π a = y₀) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hπb⟩
      have hpair : Finset.univ.filter (fun a : Fin (2 * (m + 1)) ↦ π a = y₀) =
          {a₀, Fin.last (2 * m + 1)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_of_mem_erase ha₀
          · exact hlast_mem
        · rw [hfib, Finset.card_pair ha₀_ne]
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · have h1' : (⟨b.1, by omega⟩ : Fin (2 * m + 2)) = σ a₀ := by
          have := congrArg σ h1; simpa [σ] using this
        have hσa₀ : σ a₀ = ⟨2 * m, by omega⟩ := by
          have ha₀_eq' : a₀ = (⟨j.1, by omega⟩ : Fin (2 * m + 2)) := Fin.ext rfl
          simp only [σ, ha₀_eq', Equiv.swap_apply_left]
        rw [hσa₀] at h1'
        have := congrArg Fin.val h1'; dsimp at this; omega
      · have h2' : (⟨b.1, by omega⟩ : Fin (2 * m + 2)) = σ (Fin.last (2 * m + 1)) := by
          have := congrArg σ h2; simpa [σ] using this
        have hne1 : Fin.last (2 * m + 1) ≠ (⟨j.1, by omega⟩ : Fin (2 * m + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : Fin.last (2 * m + 1) ≠ (⟨2 * m, by omega⟩ : Fin (2 * m + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at h2'
        have := congrArg Fin.val h2'; simp at this; omega
    let π' : Fin (2 * m) → Fin m := fun b ↦
      ⟨((τ ∘ π ∘ σ) ⟨b.1, by omega⟩).1, by
        have hlt := ((τ ∘ π ∘ σ) ⟨b.1, by omega⟩).2
        have hne : ((τ ∘ π ∘ σ) ⟨b.1, by omega⟩).1 ≠ m := fun h ↦ hne_last b (Fin.ext h)
        omega⟩
    have hπ'_2to1 : IsTwoToOne π' := by
      intro y
      have h21' : IsTwoToOne (τ ∘ π ∘ σ) := (hπ2.comp_perm σ).perm_comp τ
      have hcard : (Finset.univ.filter (fun b : Fin (2 * m) ↦ π' b = y)).card =
          (Finset.univ.filter (fun a : Fin (2 * (m + 1)) ↦ (τ ∘ π ∘ σ) a = y.castSucc)).card := by
        refine Finset.card_bij (fun b _ ↦ ⟨b.1, by omega⟩) ?_ ?_ ?_
        · intro b hb
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext ?_⟩
          exact congrArg (Fin.val : Fin m → ℕ) (Finset.mem_filter.1 hb).2
        · intro b₁ _ b₂ _ h
          exact Fin.ext (congrArg (Fin.val : Fin (2 * (m + 1)) → ℕ) h)
        · intro a ha
          have ha_eq := (Finset.mem_filter.1 ha).2
          have halt : a.1 < 2 * m := by
            by_contra hge; push Not at hge
            have ha_cases : a = ⟨2 * m, by omega⟩ ∨ a = Fin.last (2 * m + 1) := by
              have := a.2; rcases Nat.eq_or_lt_of_le hge with h | h
              · left; exact Fin.ext h.symm
              · right; exact Fin.ext (by simp; omega)
            rcases ha_cases with ha1 | ha2
            · rw [ha1] at ha_eq
              have hlast : (τ ∘ π ∘ σ) ⟨2 * m, by omega⟩ = Fin.last m := by
                have ha₀_eq' : (⟨j.1, by omega⟩ : Fin (2 * m + 2)) = a₀ := Fin.ext rfl
                simp [σ, τ, Function.comp, ha₀_eq', ha₀_eq]
              rw [hlast] at ha_eq
              have := congrArg Fin.val ha_eq; simp at this; omega
            · rw [ha2] at ha_eq
              have hne1 : Fin.last (2 * m + 1) ≠ (⟨j.1, by omega⟩ : Fin (2 * m + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              have hne2 : Fin.last (2 * m + 1) ≠ (⟨2 * m, by omega⟩ : Fin (2 * m + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              have hlast : (τ ∘ π ∘ σ) (Fin.last (2 * m + 1)) = Fin.last m := by
                simp [σ, τ, Function.comp, Equiv.swap_apply_of_ne_of_ne hne1 hne2, y₀]
              rw [hlast] at ha_eq
              have := congrArg Fin.val ha_eq; simp at this; omega
          refine ⟨⟨a.1, halt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext ?_⟩, Fin.ext rfl⟩
          exact congrArg (Fin.val : Fin (m + 1) → ℕ) ha_eq
      exact hcard.trans (h21' y.castSucc)
    refine ⟨(j, y₀, π'), Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_product.2 ⟨Finset.mem_univ _, mem_twoToOneMaps_iff.2 hπ'_2to1⟩⟩, ?_⟩
    funext a
    dsimp only [twoToOneStep, Function.comp]
    have hσa := σ a
    by_cases hlt : (σ a).1 < 2 * m
    · have hgl : glueLastPair (2 * m) (σ a) = ⟨(σ a).1, by omega⟩ :=
        glueLastPair_of_lt (by omega)
      rw [hgl]
      simp only [extendTwoToOne, hlt, dite_true]
      have hcast : (π' ⟨(σ a).1, hlt⟩).castSucc = τ (π (σ (σ a))) := by
        ext; simp [π', Function.comp]
      rw [hcast]
      simp [σ, τ]
    · have hgl : glueLastPair (2 * m) (σ a) = Fin.last (2 * m) :=
        glueLastPair_of_ge (by omega)
      rw [hgl]
      simp only [extendTwoToOne, Fin.val_last, lt_irrefl, dite_false]
      have hτlast : τ (Fin.last m) = y₀ := by simp [τ]
      rw [hτlast]
      have hcases : σ a = ⟨2 * m, by omega⟩ ∨ σ a = Fin.last (2 * m + 1) := by
        have := (σ a).2; rcases Nat.eq_or_lt_of_le (not_lt.1 hlt) with h | h
        · left; exact Fin.ext h.symm
        · right; exact Fin.ext (by simp; omega)
      rcases hcases with h1 | h2
      · have ha : a = a₀ := by
          have := congrArg σ h1
          have ha₀_eq' : (⟨j.1, by omega⟩ : Fin (2 * m + 2)) = a₀ := Fin.ext rfl
          simpa [σ, ha₀_eq'] using this
        rw [ha, ha₀_eq]
      · have hne1 : Fin.last (2 * m + 1) ≠ (⟨j.1, by omega⟩ : Fin (2 * m + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : Fin.last (2 * m + 1) ≠ (⟨2 * m, by omega⟩ : Fin (2 * m + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this
        have ha : a = Fin.last (2 * m + 1) := by
          have := congrArg σ h2
          simpa [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2] using this
        rw [ha]
  · intro t _; rfl

/-- Cardinality recursion `|twoToOneMaps (m + 1)| = (2m + 1)(m + 1)|twoToOneMaps m|`. -/
private theorem card_twoToOneMaps_succ (m : ℕ) :
    ((twoToOneMaps (m + 1)).card : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((twoToOneMaps m).card : ℝ) := by
  have h := sum_twoToOneMaps_succ (m := m) (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  linarith

/-- Total influence bound after gluing the last two coordinates (Claim 1 of Prop 1.22,
`s.influence.tex:252-266`). -/
private theorem totalInfluence_glueLastPair_le {m : ℕ} {p lam : ℝ}
    (hlam0 : 0 < lam) (hp_lo : lam < p) (hp_hi : p < 1 - lam)
    (f : (Fin (m + 2) → Bool) → Bool) :
    biasedTotalInfluence p (fun x ↦ bitVal ℝ (minor f (glueLastPair m) x)) ≤
      1 + (1 / lam) * biasedTotalInfluence p (fun x ↦ bitVal ℝ (f x)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  rw [biasedTotalInfluence_eq_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m))]
  have hlast_le :
      biasedInfluence p (fun x ↦ bitVal ℝ (minor f (glueLastPair m) x)) (Fin.last m) ≤ 1 :=
    biasedInfluence_bool_le_one hp0.le hp1.le _ _
  have hother : ∀ l ∈ Finset.univ.erase (Fin.last m),
      biasedInfluence p (fun x ↦ bitVal ℝ (minor f (glueLastPair m) x)) l ≤
        (1 / lam) * biasedInfluence p (fun x ↦ bitVal ℝ (f x)) ⟨l.1, by omega⟩ := by
    intro l hl
    have hl_ne : l ≠ Fin.last m := Finset.ne_of_mem_erase hl
    have hl_lt : l.1 < m := by have := l.2; have : l.1 ≠ m := fun h ↦ hl_ne (Fin.ext h); omega
    let l' : Fin (m + 2) := ⟨l.1, by omega⟩
    rw [biasedInfluence_bool_eq_mul_prob_flip, biasedInfluence_bool_eq_mul_prob_flip]
    conv_rhs => rw [← mul_assoc, mul_comm (1 / lam), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp0.le h1p.le)
    unfold bernoulliAverage
    rw [Finset.mul_sum]
    -- Map `y : Fin (m + 1) → Bool` injectively into `Fin (m + 2) → Bool` via pullback.
    have hinj : ∑ y : Fin (m + 1) → Bool,
        bernoulliWeight p y *
          (if minor f (glueLastPair m) y ≠ minor f (glueLastPair m) (update y l (!y l))
           then (1 : ℝ) else 0) ≤
        ∑ y : Fin (m + 1) → Bool,
          (1 / lam) * bernoulliWeight p (y ∘ glueLastPair m) *
            (if f (y ∘ glueLastPair m) ≠
                f (update (y ∘ glueLastPair m) l' (!(y ∘ glueLastPair m) l'))
             then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hupd : (update y l (!y l)) ∘ glueLastPair m =
          update (y ∘ glueLastPair m) l' (!(y ∘ glueLastPair m) l') := by
        funext a
        by_cases ha : a = l'
        · subst ha
          have hg : glueLastPair m l' = l := by
            rw [glueLastPair_of_lt (show l'.1 < m + 1 by dsimp [l']; omega)]
          simp [Function.comp, hg]
        · have hga : glueLastPair m a ≠ l := by
            intro heq
            by_cases hlt : a.1 < m + 1
            · have hval : a.1 = l.1 := by
                rw [glueLastPair_of_lt hlt] at heq
                exact congrArg Fin.val heq
              exact ha (Fin.ext hval)
            · have hge : glueLastPair m a = Fin.last m := glueLastPair_of_ge (by omega)
              rw [hge] at heq
              exact hl_ne heq.symm
          simp [Function.comp, update_of_ne ha, update_of_ne hga]
      dsimp only [minor]
      simp only [hupd]
      refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
      -- Pullback weight factorizes at `Fin.last m`.
      have hwt : bernoulliWeight p (y ∘ glueLastPair m) =
          (if y (Fin.last m) then p else 1 - p) * bernoulliWeight p y := by
        rw [bernoulliWeight_split p (Fin.last (m + 1)) (y ∘ glueLastPair m)]
        have hg2 : (y ∘ glueLastPair m) (Fin.last (m + 1)) = y (Fin.last m) := by
          simp only [Function.comp, glueLastPair_last]
        rw [hg2]
        congr 1
        unfold bernoulliWeight
        refine Finset.prod_bij (fun (j : Fin (m + 2)) hj ↦
            ⟨j.1, by
              have hne : j ≠ Fin.last (m + 1) := Finset.ne_of_mem_erase hj
              have : j.1 ≠ m + 1 := fun h ↦ hne (Fin.ext h)
              omega⟩)
          ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h)
        · intro k _
          refine ⟨⟨k.1, by omega⟩, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, Fin.ext rfl⟩
          intro h; have := congrArg Fin.val h; simp at this; omega
        · intro j hj
          have hne : j ≠ Fin.last (m + 1) := Finset.ne_of_mem_erase hj
          have hlt : j.1 < m + 1 := by
            have : j.1 ≠ m + 1 := fun h ↦ hne (Fin.ext h); omega
          simp only [Function.comp, glueLastPair_of_lt hlt]
      rw [hwt, one_div, le_inv_mul_iff₀ hlam0]
      have hy_nn : 0 ≤ bernoulliWeight p y := bernoulliWeight_nonneg hp0.le hp1.le y
      have hfac : lam ≤ if y (Fin.last m) then p else 1 - p := by split_ifs <;> linarith
      nlinarith
    have hsum_img : ∑ y : Fin (m + 1) → Bool,
          (1 / lam) * bernoulliWeight p (y ∘ glueLastPair m) *
            (if f (y ∘ glueLastPair m) ≠
                f (update (y ∘ glueLastPair m) l' (!(y ∘ glueLastPair m) l'))
             then (1 : ℝ) else 0) ≤
        ∑ z : Fin (m + 2) → Bool,
          (1 / lam) * (bernoulliWeight p z *
            (if f z ≠ f (update z l' (!z l')) then (1 : ℝ) else 0)) := by
      have hmap : ∑ y : Fin (m + 1) → Bool,
            (1 / lam) * bernoulliWeight p (y ∘ glueLastPair m) *
              (if f (y ∘ glueLastPair m) ≠
                  f (update (y ∘ glueLastPair m) l' (!(y ∘ glueLastPair m) l'))
               then (1 : ℝ) else 0) =
          ∑ z ∈ Finset.univ.image (fun y : Fin (m + 1) → Bool ↦ y ∘ glueLastPair m),
            (1 / lam) * (bernoulliWeight p z *
              (if f z ≠ f (update z l' (!z l')) then (1 : ℝ) else 0)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun y _ ↦ by ring
        · intro y₁ _ y₂ _ h
          funext k
          have hg : glueLastPair m ⟨k.1, by omega⟩ = k := by
            rw [glueLastPair_of_lt k.2]
          have := congrFun h ⟨k.1, by omega⟩
          simpa only [Function.comp, hg] using this
      rw [hmap]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ ↦ ?_
      have := bernoulliWeight_nonneg hp0.le hp1.le z
      split_ifs <;> positivity
    exact hinj.trans hsum_img
  have hsum_other : ∑ l ∈ Finset.univ.erase (Fin.last m),
      biasedInfluence p (fun x ↦ bitVal ℝ (minor f (glueLastPair m) x)) l ≤
      (1 / lam) * biasedTotalInfluence p (fun x ↦ bitVal ℝ (f x)) := by
    calc ∑ l ∈ Finset.univ.erase (Fin.last m),
          biasedInfluence p (fun x ↦ bitVal ℝ (minor f (glueLastPair m) x)) l
        ≤ ∑ l ∈ Finset.univ.erase (Fin.last m),
            (1 / lam) * biasedInfluence p (fun x ↦ bitVal ℝ (f x)) ⟨l.1, by omega⟩ :=
          Finset.sum_le_sum hother
      _ = (1 / lam) * ∑ l ∈ Finset.univ.erase (Fin.last m),
            biasedInfluence p (fun x ↦ bitVal ℝ (f x)) ⟨l.1, by omega⟩ := (Finset.mul_sum ..).symm
      _ ≤ (1 / lam) * biasedTotalInfluence p (fun x ↦ bitVal ℝ (f x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [biasedTotalInfluence_eq_sum]
          have hmap : ∑ l ∈ Finset.univ.erase (Fin.last m),
              biasedInfluence p (fun x ↦ bitVal ℝ (f x)) ⟨l.1, by omega⟩ =
            ∑ i ∈ (Finset.univ.erase (Fin.last m)).image
                (fun l : Fin (m + 1) ↦ (⟨l.1, by omega⟩ : Fin (m + 2))),
              biasedInfluence p (fun x ↦ bitVal ℝ (f x)) i := by
            rw [Finset.sum_image]
            intro l₁ _ l₂ _ h
            exact Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) h)
          rw [hmap]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ ↦ biasedInfluence_nonneg hp0.le hp1.le _ _
  linarith

/-- Total influence bound for the last-bit pivot indicator `h(x) = [g(x0) ≠ g(x1)]`
(Claim 2 of Prop 1.22, `s.influence.tex:277-294`). -/
private theorem totalInfluence_pivotIndicator_le {k : ℕ} {p lam : ℝ}
    (hlam0 : 0 < lam) (hp_lo : lam < p) (hp_hi : p < 1 - lam)
    (g : (Fin (k + 1) → Bool) → Bool) :
    let h : (Fin k → Bool) → Bool := fun x ↦
      decide (g (Fin.snoc x false) ≠ g (Fin.snoc x true))
    biasedTotalInfluence p (fun x ↦ bitVal ℝ (h x)) ≤
      (2 / lam) * biasedTotalInfluence p (fun x ↦ bitVal ℝ (g x)) := by
  intro h
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  rw [biasedTotalInfluence_eq_sum, biasedTotalInfluence_eq_sum, Finset.mul_sum]
  have hcoord : ∀ l : Fin k,
      (lam / 2) * biasedInfluence p (fun x ↦ bitVal ℝ (h x)) l ≤
        biasedInfluence p (fun x ↦ bitVal ℝ (g x)) l.castSucc := by
    intro l
    rw [biasedInfluence_bool_eq_mul_prob_flip, biasedInfluence_bool_eq_mul_prob_flip]
    rw [← mul_assoc, mul_comm (lam / 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp0.le h1p.le)
    -- Split `bernoulliAverage p` on `Fin (k + 1) → Bool` by the last bit via `Fin.snoc`.
    have hsnoc_avg : ∀ F : (Fin (k + 1) → Bool) → ℝ,
        bernoulliAverage p F =
          bernoulliAverage p (fun x : Fin k → Bool ↦
            (1 - p) * F (Fin.snoc x false) + p * F (Fin.snoc x true)) := by
      intro F
      unfold bernoulliAverage
      let eSnoc : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun xb ↦ Fin.snoc xb.1 xb.2
          invFun := fun y ↦ (Fin.init y, y (Fin.last k))
          left_inv := fun ⟨x, b⟩ ↦ by
            refine Prod.ext ?_ (by simp)
            funext i; simp [Fin.init]
          right_inv := fun y ↦ by
            funext i
            refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i }
      refine (Equiv.sum_comp eSnoc (fun y ↦ bernoulliWeight p y * F y)).symm.trans ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_bool]
      have hwt : ∀ b : Bool, bernoulliWeight p (Fin.snoc x b) =
          (if b then p else 1 - p) * bernoulliWeight p x := by
        intro b
        unfold bernoulliWeight
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        ring
      simp only [eSnoc, Equiv.coe_fn_mk, hwt, ite_true, Bool.false_eq_true, ite_false]
      ring
    rw [hsnoc_avg, ← bernoulliAverage_const_mul]
    refine bernoulliAverage_mono hp0.le hp1.le fun x ↦ ?_
    have hsnoc_upd : ∀ b : Bool,
        update (Fin.snoc (α := fun _ ↦ Bool) x b) l.castSucc
            (!(Fin.snoc (α := fun _ ↦ Bool) x b l.castSucc)) =
          Fin.snoc (α := fun _ ↦ Bool) (update x l (!x l)) b := by
      intro b
      funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [update_of_ne (Fin.castSucc_ne_last l).symm]
      · by_cases hil : i = l
        · subst hil; simp
        · simp [update_of_ne hil, update_of_ne (Fin.castSucc_injective k |>.ne hil)]
    rw [hsnoc_upd false, hsnoc_upd true]
    by_cases hh : h x ≠ h (update x l (!x l))
    · simp only [ne_eq, hh, not_false_eq_true, ite_true, mul_one]
      have hor : g (Fin.snoc x false) ≠ g (Fin.snoc (update x l (!x l)) false) ∨
          g (Fin.snoc x true) ≠ g (Fin.snoc (update x l (!x l)) true) := by
        by_contra hnor
        push Not at hnor
        apply hh
        simp only [h, hnor.1, hnor.2]
      rcases hor with h0 | h1
      · simp only [h0, not_false_eq_true, ite_true, mul_one]
        have hnn : 0 ≤ p * (if g (Fin.snoc x true) ≠ g (Fin.snoc (update x l (!x l)) true)
            then (1 : ℝ) else 0) := by split_ifs <;> linarith
        linarith
      · simp only [h1, not_false_eq_true, ite_true, mul_one]
        have hnn : 0 ≤ (1 - p) * (if g (Fin.snoc x false) ≠ g (Fin.snoc (update x l (!x l)) false)
            then (1 : ℝ) else 0) := by split_ifs <;> linarith
        linarith
    · simp only [ne_eq, hh, ite_false, mul_zero]
      split_ifs <;> linarith
  calc ∑ l : Fin k, biasedInfluence p (fun x ↦ bitVal ℝ (h x)) l
      ≤ ∑ l : Fin k, (2 / lam) * biasedInfluence p (fun x ↦ bitVal ℝ (g x)) l.castSucc := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have h1 := hcoord l
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / lam by positivity)
        have hcancel : (2 / lam) * (lam / 2) = 1 := by field_simp [hlam0.ne']
        linarith [show (2 / lam) * ((lam / 2) * biasedInfluence p (fun x ↦ bitVal ℝ (h x)) l) =
          biasedInfluence p (fun x ↦ bitVal ℝ (h x)) l by rw [← mul_assoc, hcancel, one_mul]]
    _ ≤ ∑ i : Fin (k + 1), (2 / lam) * biasedInfluence p (fun x ↦ bitVal ℝ (g x)) i := by
        rw [Fin.sum_univ_castSucc]
        have hlast_nn : 0 ≤ (2 / lam) * biasedInfluence p (fun x ↦ bitVal ℝ (g x)) (Fin.last k) :=
          mul_nonneg (by positivity) (biasedInfluence_nonneg hp0.le hp1.le _ _)
        linarith

/-- **Proposition 1.22** (`proposition:influence:our_main_result`, `s.introduction.tex:293-299`,
`s.influence.tex:222-314`): for `λ ∈ (0, 1/2)` and `δ > 0`, there exist `γ, τ > 0` and `n₀ ≥ 1`
such that for any `n ≥ n₀`, `p ∈ (λ, 1 - λ)`, and `f : {0, 1}^{2n} → {0, 1}` with
`I^{(p)}[f] ≤ γ · n`, every coordinate `i` with `Inf^{(p)}_i[f] ≥ δ` satisfies
`Pr_π[Inf^{(p)}_{π(i)}[f^π] ≥ τ] ≥ τ` for a uniformly random 2-to-1 minor map `π`. -/
theorem influence_preservation_twoToOne {lam δ : ℝ} (hlam0 : 0 < lam)
    (hlam_half : lam < 1 / 2) (hδ0 : 0 < δ) :
    ∃ (γ τ : ℝ) (n₀ : ℕ), 0 < γ ∧ 0 < τ ∧ 0 < n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (p : ℝ), lam < p → p < 1 - lam →
        ∀ (f : (Fin (2 * n) → Bool) → Bool),
          biasedTotalInfluence p (fun x ↦ bitVal ℝ (f x)) ≤ γ * n →
          ∀ (i : Fin (2 * n)),
            δ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (f x)) i →
            τ * ((twoToOneMaps n).card : ℝ) ≤
              (((twoToOneMaps n).filter (fun π ↦
                τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f π x)) (π i))).card : ℝ) := by
  have h1lam : 0 < 1 - lam := by linarith
  let δ₀ : ℝ := lam * δ / 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨γ_pb, β, hγ_pb_pos, hβ_pos, hpb⟩ :=
    pullbackAverage_ge_of_totalInfluence_le hlam0 hlam_half (show 0 < δ₀ / 2 by positivity)
  -- Choose `γ` and `n₀` small/large enough for both Step 1 and Step 2.
  let γ : ℝ := min (lam ^ 2 * δ / 2) (lam ^ 2 * γ_pb / 8)
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  let n₀ : ℕ := max 2 (Nat.ceil (4 / (lam * γ_pb)) + 2)
  have hn₀_pos : 0 < n₀ := by omega
  let τ : ℝ := min (lam * (1 - lam) * β / 2) ((δ₀ / 4) * lam * (1 - lam) * β)
  have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
  refine ⟨γ, τ, n₀, hγ_pos, hτ_pos, hn₀_pos, fun n hn p hp_lo hp_hi f hI i hi_inf ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hpp_ge : lam * (1 - lam) ≤ p * (1 - p) := by nlinarith
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  -- WLOG `i = Fin.last (2 * m + 1)` via `Equiv.swap i (Fin.last (2 * m + 1))`.
  let swapI : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap i (Fin.last (2 * m + 1))
  let f₀ : (Fin (2 * (m + 1)) → Bool) → Bool := minor f swapI
  have hI₀ : biasedTotalInfluence p (fun x ↦ bitVal ℝ (f₀ x)) ≤ γ * ((m + 1 : ℕ) : ℝ) := by
    have hperm := biasedTotalInfluence_minor_perm p (fun x ↦ bitVal ℝ (f x)) swapI
    exact hperm.le.trans hI
  have hi₀_inf : δ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) (Fin.last (2 * m + 1)) := by
    have heq := biasedInfluence_minor_perm p (fun x ↦ bitVal ℝ (f x)) swapI i
    have hsw : swapI i = Fin.last (2 * m + 1) := Equiv.swap_apply_left _ _
    rw [hsw] at heq
    exact hi_inf.trans heq.symm.le
  -- Suffices to bound the filtered cardinality for `f₀` at `Fin.last (2 * m + 1)`.
  have hcard_eq :
      ((twoToOneMaps (m + 1)).filter (fun π ↦
        τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f π x)) (π i))).card =
      ((twoToOneMaps (m + 1)).filter (fun π ↦
        τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ π x))
          (π (Fin.last (2 * m + 1))))).card := by
    refine Finset.card_bij (fun π _ ↦ π ∘ swapI) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨mem_twoToOneMaps_iff.2 ((mem_twoToOneMaps_iff.1 hπ.1).comp_perm swapI), ?_⟩
      have hmin : minor f₀ (π ∘ swapI) = minor f π := by
        funext x; simp only [f₀, minor, Function.comp_assoc, swapI]
        congr 1; funext a; simp [Function.comp]
      have harg : (π ∘ swapI) (Fin.last (2 * m + 1)) = π i := by simp [Function.comp, swapI]
      rw [hmin, harg]
      exact hπ.2
    · intro π₁ _ π₂ _ h
      funext a
      have := congrFun h (swapI a)
      simpa [Function.comp, swapI] using this
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine ⟨π ∘ swapI, Finset.mem_filter.2
        ⟨mem_twoToOneMaps_iff.2 ((mem_twoToOneMaps_iff.1 hπ.1).comp_perm swapI), ?_⟩, ?_⟩
      · have hmin : minor f (π ∘ swapI) = minor f₀ π := by
          funext x; rfl
        have harg : (π ∘ swapI) i = π (Fin.last (2 * m + 1)) := by simp [Function.comp, swapI]
        rw [hmin, harg]
        exact hπ.2
      · funext a; simp [Function.comp, swapI]
  rw [hcard_eq]
  -- Define Step-1 functions `g_j = f₀^{glue ∘ swap(j, 2m)}`.
  let g (j : Fin (2 * m + 1)) : (Fin (2 * m + 1) → Bool) → Bool :=
    minor (minor f₀ (Equiv.swap (⟨j.1, by omega⟩ : Fin (2 * m + 2)) ⟨2 * m, by omega⟩))
      (glueLastPair (2 * m))
  -- Step 1: Average influence of `Fin.last (2 * m)` in `g j` over `j : Fin (2 * m + 1)` is `≥ δ₀`.
  have hstep1_sum : δ₀ * ((2 * m + 1 : ℕ) : ℝ) ≤
      ∑ j : Fin (2 * m + 1),
        biasedInfluence p (fun x ↦ bitVal ℝ (g j x)) (Fin.last (2 * m)) := by
    have hgj_lb : ∀ j : Fin (2 * m + 1),
        lam * biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) (Fin.last (2 * m + 1)) -
          (1 / lam) * biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) ⟨j.1, by omega⟩ ≤
          biasedInfluence p (fun x ↦ bitVal ℝ (g j x)) (Fin.last (2 * m)) := by
      intro j
      let sw := Equiv.swap (⟨j.1, by omega⟩ : Fin (2 * m + 2)) ⟨2 * m, by omega⟩
      have h1 : biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ sw x)) ⟨2 * m, by omega⟩ =
          biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) ⟨j.1, by omega⟩ := by
        have hperm := biasedInfluence_minor_perm p (fun x ↦ bitVal ℝ (f₀ x)) sw ⟨j.1, by omega⟩
        have hsw : sw ⟨j.1, by omega⟩ = ⟨2 * m, by omega⟩ := Equiv.swap_apply_left _ _
        rw [hsw] at hperm
        exact hperm
      have h2 : biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ sw x)) (Fin.last (2 * m + 1)) =
          biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) (Fin.last (2 * m + 1)) := by
        have hne1 : Fin.last (2 * m + 1) ≠ (⟨j.1, by omega⟩ : Fin (2 * m + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : Fin.last (2 * m + 1) ≠ (⟨2 * m, by omega⟩ : Fin (2 * m + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this
        have hperm := biasedInfluence_minor_perm p (fun x ↦ bitVal ℝ (f₀ x)) sw
          (Fin.last (2 * m + 1))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hperm
        exact hperm
      -- Swap `2m` and `2m + 1` so Lemma 4.7 weights `Fin.last (2m + 1)` positively.
      let sw2 := Equiv.swap (⟨2 * m, by omega⟩ : Fin (2 * m + 2)) (Fin.last (2 * m + 1))
      have hglue' := biasedInfluence_glueLastPair hp0 hp1 (minor (minor f₀ sw) sw2)
      have hmin_eq : minor (minor (minor f₀ sw) sw2) (glueLastPair (2 * m)) = g j := by
        funext x
        simp only [g, minor]
        congr 1
        funext a
        change x (glueLastPair (2 * m) (sw2 (sw a))) = x (glueLastPair (2 * m) (sw a))
        congr 1
        set b := sw a
        by_cases h1b : b = ⟨2 * m, by omega⟩
        · rw [h1b]
          have hsw2 : sw2 ⟨2 * m, by omega⟩ = Fin.last (2 * m + 1) := Equiv.swap_apply_left _ _
          rw [hsw2, glueLastPair_last, glueLastPair_of_ge le_rfl]
        · by_cases h2b : b = Fin.last (2 * m + 1)
          · rw [h2b]
            have hsw2 : sw2 (Fin.last (2 * m + 1)) = ⟨2 * m, by omega⟩ := Equiv.swap_apply_right _ _
            rw [hsw2, glueLastPair_of_ge le_rfl, glueLastPair_last]
          · rw [Equiv.swap_apply_of_ne_of_ne h1b h2b]
      rw [hmin_eq] at hglue'
      have ha1 : biasedInfluence p (fun x ↦ bitVal ℝ (minor (minor f₀ sw) sw2 x))
            ⟨2 * m, by omega⟩ =
          biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) (Fin.last (2 * m + 1)) := by
        have hperm := biasedInfluence_minor_perm p
          (fun x ↦ bitVal ℝ (minor f₀ sw x)) sw2 (Fin.last (2 * m + 1))
        have hsw2 : sw2 (Fin.last (2 * m + 1)) = ⟨2 * m, by omega⟩ := Equiv.swap_apply_right _ _
        rw [hsw2] at hperm
        exact hperm.trans h2
      have ha2 : biasedInfluence p (fun x ↦ bitVal ℝ (minor (minor f₀ sw) sw2 x))
            (Fin.last (2 * m + 1)) =
          biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) ⟨j.1, by omega⟩ := by
        have hperm := biasedInfluence_minor_perm p
          (fun x ↦ bitVal ℝ (minor f₀ sw x)) sw2 ⟨2 * m, by omega⟩
        have hsw2 : sw2 ⟨2 * m, by omega⟩ = Fin.last (2 * m + 1) := Equiv.swap_apply_left _ _
        rw [hsw2] at hperm
        exact hperm.trans h1
      rw [ha1, ha2] at hglue'
      have hmin_ge : lam ≤ min p (1 - p) := le_min hp_lo.le (by linarith)
      have hmin_pos : 0 < min p (1 - p) := lt_of_lt_of_le hlam0 hmin_ge
      have hinv_le : 1 / min p (1 - p) ≤ 1 / lam := one_div_le_one_div_of_le hlam0 hmin_ge
      have hnn1 : 0 ≤ biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) (Fin.last (2 * m + 1)) :=
        biasedInfluence_nonneg hp0.le hp1.le _ _
      have hnn2 : 0 ≤ biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) ⟨j.1, by omega⟩ :=
        biasedInfluence_nonneg hp0.le hp1.le _ _
      have hm1 := mul_le_mul_of_nonneg_right hmin_ge hnn1
      have hm2 := mul_le_mul_of_nonneg_right hinv_le hnn2
      linarith
    have hsum_j : ∑ j : Fin (2 * m + 1),
        biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) ⟨j.1, by omega⟩ ≤
        biasedTotalInfluence p (fun x ↦ bitVal ℝ (f₀ x)) := by
      rw [biasedTotalInfluence_eq_sum]
      have hmap : ∑ j : Fin (2 * m + 1),
          biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) ⟨j.1, by omega⟩ =
          ∑ a ∈ Finset.univ.erase (Fin.last (2 * m + 1)),
            biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) a := by
        refine Finset.sum_nbij (fun j ↦ ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro j _
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
          intro h; have := congrArg Fin.val h; simp at this; omega
        · intro j₁ _ j₂ _ h
          exact Fin.ext (congrArg (Fin.val : Fin (2 * (m + 1)) → ℕ) h)
        · intro a ha
          have hne : a ≠ Fin.last (2 * m + 1) := Finset.ne_of_mem_erase ha
          have halt : a.1 < 2 * m + 1 := by
            have := a.2; have : a.1 ≠ 2 * m + 1 := fun h ↦ hne (Fin.ext h); omega
          exact ⟨⟨a.1, halt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [hmap]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun a _ _ ↦ biasedInfluence_nonneg hp0.le hp1.le _ _
    calc δ₀ * ((2 * m + 1 : ℕ) : ℝ)
        ≤ (lam * δ) * ((2 * m + 1 : ℕ) : ℝ) - (1 / lam) * (γ * ((m + 1 : ℕ) : ℝ)) := by
          have hγ1 : γ ≤ lam ^ 2 * δ / 2 := min_le_left _ _
          have hm_cast : ((m + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m + 1 ≤ 2 * m + 1)
          have h1 : (1 / lam) * (γ * ((m + 1 : ℕ) : ℝ)) ≤
              (lam * δ / 2) * ((2 * m + 1 : ℕ) : ℝ) := by
            have hγ' : (1 / lam) * γ ≤ lam * δ / 2 := by
              rw [one_div, inv_mul_le_iff₀ hlam0]
              linarith [show lam * (lam * δ / 2) = lam ^ 2 * δ / 2 by ring]
            calc (1 / lam) * (γ * ((m + 1 : ℕ) : ℝ))
                = ((1 / lam) * γ) * ((m + 1 : ℕ) : ℝ) := by ring
              _ ≤ (lam * δ / 2) * ((2 * m + 1 : ℕ) : ℝ) :=
                  mul_le_mul hγ' hm_cast (Nat.cast_nonneg _) (by positivity)
          dsimp only [δ₀]; linarith
      _ ≤ ∑ j : Fin (2 * m + 1),
            (lam * biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) (Fin.last (2 * m + 1)) -
              (1 / lam) * biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) ⟨j.1, by omega⟩) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_fin, ← Finset.mul_sum]
          have hA : (lam * δ) * ((2 * m + 1 : ℕ) : ℝ) ≤
              ((2 * m + 1 : ℕ) : ℝ) *
                (lam * biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) (Fin.last (2 * m + 1))) := by
            have := mul_le_mul_of_nonneg_left hi₀_inf hlam0.le
            nlinarith [Nat.cast_nonneg (α := ℝ) (2 * m + 1)]
          have hB : (1 / lam) * ∑ j : Fin (2 * m + 1),
              biasedInfluence p (fun x ↦ bitVal ℝ (f₀ x)) ⟨j.1, by omega⟩ ≤
              (1 / lam) * (γ * ((m + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsum_j.trans hI₀) (by positivity)
          linarith
      _ ≤ ∑ j : Fin (2 * m + 1),
            biasedInfluence p (fun x ↦ bitVal ℝ (g j x)) (Fin.last (2 * m)) :=
          Finset.sum_le_sum fun j _ ↦ hgj_lb j
  -- Good `j` set has size `≥ (δ₀ / 2) * (2m + 1)`.
  let GoodJ : Finset (Fin (2 * m + 1)) :=
    Finset.univ.filter (fun j ↦
      δ₀ / 2 ≤ biasedInfluence p (fun x ↦ bitVal ℝ (g j x)) (Fin.last (2 * m)))
  have hGoodJ : (δ₀ / 2) * ((2 * m + 1 : ℕ) : ℝ) ≤ (GoodJ.card : ℝ) := by
    have := card_ge_half_of_sum_ge Finset.univ
      (fun j : Fin (2 * m + 1) ↦ biasedInfluence p (fun x ↦ bitVal ℝ (g j x)) (Fin.last (2 * m)))
      (fun j _ ↦ biasedInfluence_bool_le_one hp0.le hp1.le _ _)
      (by simpa [Finset.card_univ, Fintype.card_fin] using hstep1_sum)
    simpa [GoodJ, Finset.card_univ, Fintype.card_fin] using this
  -- Step 2: For every `j ∈ GoodJ` and `y₀`, at least `(λ(1-λ)β/2) * |twoToOneMaps m|` choices work.
  have hstep2 : ∀ j ∈ GoodJ, ∀ y₀ : Fin (m + 1),
      (lam * (1 - lam) * β / 2) * ((twoToOneMaps m).card : ℝ) ≤
        (((twoToOneMaps m).filter (fun π' ↦
          τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ (twoToOneStep j y₀ π') x))
            (twoToOneStep j y₀ π' (Fin.last (2 * m + 1))))).card : ℝ) := by
    intro j hj y₀
    have hgj_inf : δ₀ / 2 ≤ biasedInfluence p (fun x ↦ bitVal ℝ (g j x)) (Fin.last (2 * m)) :=
      (Finset.mem_filter.1 hj).2
    let h : (Fin (2 * m) → Bool) → Bool :=
      fun x ↦ decide (g j (Fin.snoc x false) ≠ g j (Fin.snoc x true))
    -- `E_p[h] ≥ Inf_{2m}[g j] ≥ δ₀ / 2`.
    have hEh : δ₀ / 2 ≤ bernoulliAverage p (fun x ↦ bitVal ℝ (h x)) := by
      have hInf_eq : biasedInfluence p (fun x ↦ bitVal ℝ (g j x)) (Fin.last (2 * m)) =
          p * (1 - p) * bernoulliAverage p (fun x ↦ bitVal ℝ (h x)) := by
        rw [biasedInfluence_bool_eq_mul_prob_flip]
        congr 1
        unfold bernoulliAverage
        let eSnoc : (Fin (2 * m) → Bool) × Bool ≃ (Fin (2 * m + 1) → Bool) :=
          { toFun := fun xb ↦ Fin.snoc xb.1 xb.2
            invFun := fun y ↦ (Fin.init y, y (Fin.last (2 * m)))
            left_inv := fun ⟨x, b⟩ ↦ by
              refine Prod.ext ?_ (by simp)
              funext a; simp [Fin.init]
            right_inv := fun y ↦ by
              funext a
              refine Fin.lastCases (by simp) (fun a' ↦ by simp [Fin.init]) a }
        refine (Equiv.sum_comp eSnoc (fun y ↦ bernoulliWeight p y *
          (if g j y ≠ g j (update y (Fin.last (2 * m)) (!y (Fin.last (2 * m))))
           then (1 : ℝ) else 0))).symm.trans ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Fintype.sum_bool]
        have hwt : ∀ b : Bool, bernoulliWeight p (Fin.snoc x b) =
            (if b then p else 1 - p) * bernoulliWeight p x := by
          intro b
          unfold bernoulliWeight
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          ring
        have hupd : ∀ b : Bool,
            update (Fin.snoc (α := fun _ ↦ Bool) x b) (Fin.last (2 * m))
                (!(Fin.snoc (α := fun _ ↦ Bool) x b (Fin.last (2 * m)))) =
              Fin.snoc (α := fun _ ↦ Bool) x (!b) := by
          intro b; funext a
          refine Fin.lastCases (by simp) (fun _ ↦ by simp) a
        simp only [eSnoc, Equiv.coe_fn_mk, hwt, hupd, Bool.not_true, Bool.not_false,
          ite_true, Bool.false_eq_true, ite_false, h]
        by_cases hne : g j (Fin.snoc x false) ≠ g j (Fin.snoc x true)
        · simp [hne, hne.symm, bitVal]; ring
        · push Not at hne; simp [hne, bitVal]
      have hEh_nn : 0 ≤ bernoulliAverage p (fun x ↦ bitVal ℝ (h x)) := by
        unfold bernoulliAverage
        refine Finset.sum_nonneg fun x _ ↦
          mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x)
            (by cases hhx : h x <;> simp [bitVal, hhx])
      have hpp1 : p * (1 - p) ≤ 1 := by nlinarith
      nlinarith
    -- `I^{(p)}[h] ≤ γ_pb * m` by Claim 1 + Claim 2.
    have hIh : biasedTotalInfluence p (fun x ↦ bitVal ℝ (h x)) ≤ γ_pb * m := by
      have hIg : biasedTotalInfluence p (fun x ↦ bitVal ℝ (g j x)) ≤
          1 + (1 / lam) * (γ * ((m + 1 : ℕ) : ℝ)) := by
        let sw := Equiv.swap (⟨j.1, by omega⟩ : Fin (2 * m + 2)) ⟨2 * m, by omega⟩
        have h1 := totalInfluence_glueLastPair_le hlam0 hp_lo hp_hi (minor f₀ sw)
        have h2 := biasedTotalInfluence_minor_perm p (fun x ↦ bitVal ℝ (f₀ x)) sw
        have h2' : biasedTotalInfluence p (fun x ↦ bitVal ℝ (minor f₀ sw x)) ≤
            γ * ((m + 1 : ℕ) : ℝ) := h2.le.trans hI₀
        have hmul := mul_le_mul_of_nonneg_left h2' (show 0 ≤ 1 / lam by positivity)
        exact h1.trans (by linarith)
      have hIh_le := totalInfluence_pivotIndicator_le hlam0 hp_lo hp_hi (g j)
      have h1 : (2 / lam) * 1 ≤ (γ_pb / 2) * (m : ℝ) := by
        have hm_ceil : (4 / (lam * γ_pb)) ≤ (m : ℝ) := by
          have : Nat.ceil (4 / (lam * γ_pb)) ≤ m := by
            have := le_trans (le_max_right 2 _) hn
            omega
          exact le_trans (Nat.le_ceil _) (Nat.cast_le.2 this)
        have hmul := mul_le_mul_of_nonneg_left hm_ceil (show 0 ≤ γ_pb / 2 by positivity)
        have hcancel : (γ_pb / 2) * (4 / (lam * γ_pb)) = 2 / lam := by
          field_simp [hlam0.ne', hγ_pb_pos.ne']; ring
        linarith
      have h2 : (2 / lam) * ((1 / lam) * (γ * ((m + 1 : ℕ) : ℝ))) ≤ (γ_pb / 2) * (m : ℝ) := by
        have hγ2 : γ ≤ lam ^ 2 * γ_pb / 8 := min_le_right _ _
        have hm2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
          have : m + 1 ≤ 2 * m := by omega
          exact_mod_cast this
        have hcoeff : (2 / lam) * ((1 / lam) * γ) ≤ γ_pb / 4 := by
          have hfac : (2 / lam) * (1 / lam) = 2 / lam ^ 2 := by ring
          rw [← mul_assoc, hfac]
          have h' := mul_le_mul_of_nonneg_left hγ2 (show 0 ≤ 2 / lam ^ 2 by positivity)
          have hc : (2 / lam ^ 2) * (lam ^ 2 * γ_pb / 8) = γ_pb / 4 := by
            field_simp [hlam0.ne']; ring
          linarith
        calc (2 / lam) * ((1 / lam) * (γ * ((m + 1 : ℕ) : ℝ)))
            = ((2 / lam) * ((1 / lam) * γ)) * ((m + 1 : ℕ) : ℝ) := by ring
          _ ≤ (γ_pb / 4) * (2 * (m : ℝ)) :=
              mul_le_mul hcoeff hm2 (Nat.cast_nonneg _) (by positivity)
          _ = (γ_pb / 2) * (m : ℝ) := by ring
      have h3 : (2 / lam) * biasedTotalInfluence p (fun x ↦ bitVal ℝ (g j x)) ≤
          (2 / lam) * (1 + (1 / lam) * (γ * ((m + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hIg (by positivity)
      linarith
    -- Apply Lemma 4.8 to `h`!
    have hpull_ge : β ≤ pullbackAverage p (fun z ↦ bitVal ℝ (h z)) :=
      hpb m hm_pos p hp_lo hp_hi h hEh hIh
    -- Rewrite `pullbackAverage p h` via the average over `π' ∈ twoToOneMaps m`.
    have hpull_eq : p * (1 - p) * pullbackAverage p (fun z ↦ bitVal ℝ (h z)) *
        ((twoToOneMaps m).card : ℝ) =
        ∑ π' ∈ twoToOneMaps m,
          biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ (twoToOneStep j y₀ π') x))
            (twoToOneStep j y₀ π' (Fin.last (2 * m + 1))) := by
      have h21_pos : (0 : ℝ) < ((twoToOneMaps m).card : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2 (twoToOneMaps_nonempty m))
      have hrew : pullbackAverage p (fun z ↦ bitVal ℝ (h z)) * ((twoToOneMaps m).card : ℝ) =
          ∑ π' ∈ twoToOneMaps m, bernoulliAverage p (fun x ↦ bitVal ℝ (h (x ∘ π'))) := by
        rw [pullbackAverage_eq]
        simp_rw [pullbackWeight_eq, div_mul_eq_mul_div, ← Finset.sum_div]
        rw [div_mul_cancel₀ _ h21_pos.ne']
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π' _ ↦ ?_
        rw [Finset.sum_comm]
        unfold bernoulliAverage
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single (x ∘ π')]
        · simp
        · intro z _ hne; simp [Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [mul_assoc, hrew, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π' _ ↦ ?_
      -- Show `p * (1 - p) * bernoulliAverage p (h ∘ π') = Inf_{y₀}[f₀^{twoToOneStep j y₀ π'}]`.
      have harg : twoToOneStep j y₀ π' (Fin.last (2 * m + 1)) = y₀ := by
        have hne1 : Fin.last (2 * m + 1) ≠ (⟨j.1, by omega⟩ : Fin (2 * m + 2)) := by
          intro h'; have := congrArg Fin.val h'; simp at this; omega
        have hne2 : Fin.last (2 * m + 1) ≠ (⟨2 * m, by omega⟩ : Fin (2 * m + 2)) := by
          intro h'; have := congrArg Fin.val h'; simp at this
        simp [twoToOneStep, Equiv.swap_apply_of_ne_of_ne hne1 hne2, glueLastPair_last,
          extendTwoToOne]
      rw [harg]
      let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap y₀ (Fin.last m)
      have hminor_eq : minor f₀ (twoToOneStep j y₀ π') =
          minor (minor (g j) (extendTwoToOne π')) τ := by
        funext x; rfl
      rw [hminor_eq]
      have hperm := biasedInfluence_minor_perm p
        (fun x ↦ bitVal ℝ (minor (g j) (extendTwoToOne π') x)) τ (Fin.last m)
      have hτ_last : τ (Fin.last m) = y₀ := Equiv.swap_apply_right _ _
      rw [hτ_last] at hperm
      change p * (1 - p) * bernoulliAverage p (fun x ↦ bitVal ℝ (h (x ∘ π'))) =
        biasedInfluence p (fun x ↦ bitVal ℝ (minor (minor (g j) (extendTwoToOne π')) τ x)) y₀
      rw [show (fun x ↦ bitVal ℝ (minor (minor (g j) (extendTwoToOne π')) τ x)) =
          minor (fun x ↦ bitVal ℝ (minor (g j) (extendTwoToOne π') x)) τ from rfl, hperm]
      rw [biasedInfluence_bool_eq_mul_prob_flip]
      congr 1
      unfold bernoulliAverage
      let eSnoc : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun xb ↦ Fin.snoc xb.1 xb.2
          invFun := fun y ↦ (Fin.init y, y (Fin.last m))
          left_inv := fun ⟨x, b⟩ ↦ by
            refine Prod.ext ?_ (by simp)
            funext a; simp [Fin.init]
          right_inv := fun y ↦ by
            funext a
            refine Fin.lastCases (by simp) (fun a' ↦ by simp [Fin.init]) a }
      refine ((Equiv.sum_comp eSnoc (fun y ↦ bernoulliWeight p y *
        (if minor (g j) (extendTwoToOne π') y ≠
            minor (g j) (extendTwoToOne π') (update y (Fin.last m) (!y (Fin.last m)))
         then (1 : ℝ) else 0))).symm.trans ?_).symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_bool]
      have hwt : ∀ b : Bool, bernoulliWeight p (Fin.snoc x b) =
          (if b then p else 1 - p) * bernoulliWeight p x := by
        intro b
        unfold bernoulliWeight
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        ring
      have hupd : ∀ b : Bool,
          update (Fin.snoc (α := fun _ ↦ Bool) x b) (Fin.last m)
              (!(Fin.snoc (α := fun _ ↦ Bool) x b (Fin.last m))) =
            Fin.snoc (α := fun _ ↦ Bool) x (!b) := by
        intro b; funext a
        refine Fin.lastCases (by simp) (fun _ ↦ by simp) a
      have hcomp_snoc : ∀ b : Bool,
          (Fin.snoc x b) ∘ extendTwoToOne π' = Fin.snoc (x ∘ π') b := by
        intro b; funext a
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a
        · simp [Function.comp, extendTwoToOne]
        · simp [Function.comp, extendTwoToOne, a'.2]
      simp only [eSnoc, Equiv.coe_fn_mk, hwt, hupd, minor, hcomp_snoc, Bool.not_true,
        Bool.not_false, ite_true, Bool.false_eq_true, ite_false, h]
      by_cases hne : g j (Fin.snoc (x ∘ π') false) ≠ g j (Fin.snoc (x ∘ π') true)
      · simp [hne, hne.symm, bitVal]; ring
      · push Not at hne; simp [hne, bitVal]
    -- Reverse Markov on `twoToOneMaps m`.
    have hsum_lb : (lam * (1 - lam) * β) * ((twoToOneMaps m).card : ℝ) ≤
        ∑ π' ∈ twoToOneMaps m,
          biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ (twoToOneStep j y₀ π') x))
            (twoToOneStep j y₀ π' (Fin.last (2 * m + 1))) := by
      rw [← hpull_eq]
      have h1 : lam * (1 - lam) * β ≤ p * (1 - p) * pullbackAverage p (fun z ↦ bitVal ℝ (h z)) :=
        mul_le_mul hpp_ge hpull_ge hβ_pos.le (mul_nonneg hp0.le h1p.le)
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    have hmk := card_ge_half_of_sum_ge (twoToOneMaps m)
      (fun π' ↦ biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ (twoToOneStep j y₀ π') x))
        (twoToOneStep j y₀ π' (Fin.last (2 * m + 1))))
      (fun π' _ ↦ biasedInfluence_bool_le_one hp0.le hp1.le _ _)
      hsum_lb
    have hτ_le : τ ≤ lam * (1 - lam) * β / 2 := min_le_left _ _
    have hsub : (twoToOneMaps m).filter (fun π' ↦
          lam * (1 - lam) * β / 2 ≤
            biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ (twoToOneStep j y₀ π') x))
              (twoToOneStep j y₀ π' (Fin.last (2 * m + 1)))) ⊆
        (twoToOneMaps m).filter (fun π' ↦
          τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ (twoToOneStep j y₀ π') x))
            (twoToOneStep j y₀ π' (Fin.last (2 * m + 1)))) := by
      intro π' hπ'
      rw [Finset.mem_filter] at hπ' ⊢
      exact ⟨hπ'.1, hτ_le.trans hπ'.2⟩
    exact hmk.trans (Nat.cast_le.2 (Finset.card_le_card hsub))
  -- Combine Step 1 and Step 2 via `sum_twoToOneMaps_succ`.
  have htotal :
      (((twoToOneMaps (m + 1)).filter (fun π ↦
        τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ π x))
          (π (Fin.last (2 * m + 1))))).card : ℝ) =
      ∑ j : Fin (2 * m + 1), ∑ y₀ : Fin (m + 1),
        (((twoToOneMaps m).filter (fun π' ↦
          τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ (twoToOneStep j y₀ π') x))
            (twoToOneStep j y₀ π' (Fin.last (2 * m + 1))))).card : ℝ) := by
    have hL : (((twoToOneMaps (m + 1)).filter (fun π ↦
        τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ π x))
          (π (Fin.last (2 * m + 1))))).card : ℝ) =
        ∑ π ∈ twoToOneMaps (m + 1),
          if τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ π x)) (π (Fin.last (2 * m + 1)))
          then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hL, sum_twoToOneMaps_succ]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [htotal, card_twoToOneMaps_succ]
  have hsum_good :
      (GoodJ.card : ℝ) * (((m + 1 : ℕ) : ℝ) *
        ((lam * (1 - lam) * β / 2) * ((twoToOneMaps m).card : ℝ))) ≤
      ∑ j : Fin (2 * m + 1), ∑ y₀ : Fin (m + 1),
        (((twoToOneMaps m).filter (fun π' ↦
          τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ (twoToOneStep j y₀ π') x))
            (twoToOneStep j y₀ π' (Fin.last (2 * m + 1))))).card : ℝ) := by
    calc (GoodJ.card : ℝ) * (((m + 1 : ℕ) : ℝ) *
            ((lam * (1 - lam) * β / 2) * ((twoToOneMaps m).card : ℝ)))
        = ∑ _j ∈ GoodJ, ∑ _y₀ : Fin (m + 1),
            (lam * (1 - lam) * β / 2) * ((twoToOneMaps m).card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ j ∈ GoodJ, ∑ y₀ : Fin (m + 1),
            (((twoToOneMaps m).filter (fun π' ↦
              τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ (twoToOneStep j y₀ π') x))
                (twoToOneStep j y₀ π' (Fin.last (2 * m + 1))))).card : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun y₀ _ ↦ hstep2 j hj y₀
      _ ≤ ∑ j : Fin (2 * m + 1), ∑ y₀ : Fin (m + 1),
            (((twoToOneMaps m).filter (fun π' ↦
              τ ≤ biasedInfluence p (fun x ↦ bitVal ℝ (minor f₀ (twoToOneStep j y₀ π') x))
                (twoToOneStep j y₀ π' (Fin.last (2 * m + 1))))).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hτ2 : τ ≤ (δ₀ / 4) * lam * (1 - lam) * β := min_le_right _ _
  have hmult : ((δ₀ / 4) * lam * (1 - lam) * β) *
      (((2 * m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((twoToOneMaps m).card : ℝ)) ≤
      (GoodJ.card : ℝ) * (((m + 1 : ℕ) : ℝ) *
        ((lam * (1 - lam) * β / 2) * ((twoToOneMaps m).card : ℝ))) := by
    have hfac_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) *
        ((lam * (1 - lam) * β / 2) * ((twoToOneMaps m).card : ℝ)) := by
      positivity
    have h := mul_le_mul_of_nonneg_right hGoodJ hfac_nn
    linarith [show ((δ₀ / 4) * lam * (1 - lam) * β) *
        (((2 * m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((twoToOneMaps m).card : ℝ)) =
        ((δ₀ / 2) * ((2 * m + 1 : ℕ) : ℝ)) *
          (((m + 1 : ℕ) : ℝ) * ((lam * (1 - lam) * β / 2) * ((twoToOneMaps m).card : ℝ))) by ring]
  have hprod_nn : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((twoToOneMaps m).card : ℝ) := by
    positivity
  exact (mul_le_mul_of_nonneg_right hτ2 hprod_nn).trans (hmult.trans hsum_good)

end Papers.arxiv_2509_26248
