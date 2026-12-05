/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lev Stambler, "Quantum One-Time Memories
   from Stateless Hardware, Random Access Codes, and Simple Nonconvex Optimization",
   arXiv:2501.04168, https://arxiv.org/abs/2501.04168. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04168.Adversary

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# Adaptive Quantum Soundness of Protocol 1 (Theorem 4.3)

This module combines the adaptive quantum adversary and simulator coupling in `Adversary.lean` with
the tensorized dual SDP extraction bound in `DualSDP.lean` to prove unconditional statistical
soundness of Protocol 1 (`thm:otmSound`, `main.tex:741-844`) under standard Lean axioms, together
with concrete non-degenerate joint non-vacuity witnesses.

## Main definitions

* `Papers.arxiv_2501_04168.honestAdversary`: Concrete 1-query honest adversary witness.

## Main results

* `Papers.arxiv_2501_04168.otm_soundness_concrete`: Concrete statistical closeness bound
  `dist (realExec adv m₀ m₁) ((otmSimulator adv).run (idealOTMOracle m₀ m₁)) ≤ q² · (19 / 20)^n`.
* `Papers.arxiv_2501_04168.otm_soundness`: Theorem 4.3 (`thm:otmSound`, `main.tex:741-755`).
* `Papers.arxiv_2501_04168.otm_soundness_distinguisher`: Distinguisher-advantage form of
  Theorem 4.3.
* `Papers.arxiv_2501_04168.honestAdversary_realExec_eq_eval`,
  `Papers.arxiv_2501_04168.otm_soundness_nonvacuous`: Joint non-vacuity witnesses.

## References

* L. Stambler, *Quantum One-Time Memories from Stateless Hardware, Random Access Codes, and Simple
  Nonconvex Optimization*, arXiv:2501.04168, Section 4.
-/

public section

namespace Papers.arxiv_2501_04168

open Cslib.Quantum Cslib.Probability.PMF
open scoped Matrix MatrixOrder ComplexOrder NNReal Cslib.Probability.PMF

section SoundnessProof

variable {Msg Out Work KrausInit Kraus : Type*}
  [Fintype Out] [Fintype Work] [DecidableEq Work] [Fintype KrausInit] [Fintype Kraus]
  {n q : ℕ}

/-! ### Pullback of the Bad Event to Two-Stage Quantum Extraction -/

/-- Helper: Loewner order `A ⪯ B` for a subset sum of positive semidefinite matrices. -/
private theorem sum_ite_le_sum_psd {α ι : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ a, P a → Q a)
    (M : α → Matrix ι ι ℂ) (hM : ∀ a, (M a).PosSemidef) :
    ((∑ a : α, if Q a then M a else 0) - (∑ a : α, if P a then M a else 0)).PosSemidef := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine Matrix.posSemidef_sum _ fun a _ ↦ ?_
  by_cases hP : P a
  · simp [hP, hPQ a hP, Matrix.PosSemidef.zero]
  · by_cases hQ : Q a
    · simp [hP, hQ, hM a]
    · simp [hP, hQ, Matrix.PosSemidef.zero]

/-- Helper: counting ordered pairs `(j₁, j₂) : Fin q × Fin q` with `j₁ < j₂`. -/
private theorem two_mul_card_lt_pairs (q : ℕ) :
    2 * (Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2).card ≤ q ^ 2 := by
  let S₁ := Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2
  let S₂ := Finset.univ.filter fun p : Fin q × Fin q ↦ p.2 < p.1
  have hdisj : Disjoint S₁ S₂ := by
    refine Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
  have hcard : S₁.card = S₂.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact hp
  have hunion : (S₁ ∪ S₂).card ≤ q ^ 2 := by
    calc (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (Fin q × Fin q)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = q ^ 2 := by simp [sq]
  rw [Finset.card_union_of_disjoint hdisj, ← hcard] at hunion
  change 2 * S₁.card ≤ q ^ 2
  omega

/-- For fixed `(α, j₁, j₂)` with `j₁ < j₂ < q`, the probability that `j₁` is the first accepting
query overall (hitting `O_α`) and `j₂` is the first accepting query to `O_{!α}` is at most
`(19 / 20)^n`. -/
private theorem badPair_prob_le
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (m₀ m₁ : Msg) (α : Bool) (j₁ j₂ : Fin q) (h12 : j₁ < j₂) :
    ((4 : ℝ) ^ n)⁻¹ *
      ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
        ∑ qs : Fin q → Bool × (Fin n → Bool),
          (if firstAcc r₀ r₁ qs = some j₁ ∧ (qs j₁).1 = α ∧
              (qs j₂).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j₂).2 ∧
              (∀ i : Fin q, i < j₂ →
                ¬ ((qs i).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs i).2)) then
            (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
          else 0) ≤ (19 / 20 : ℝ) ^ n := by
  let m : Msg := idealOTMOracle m₀ m₁ α
  let lockOnly : (Fin n → Bool) → Bool → (Fin n → Bool) → Option Msg :=
    fun rα β x ↦ if β = α then fuzzyLock rα m x else none
  have h1_le : j₁.1 + 1 ≤ q := Nat.succ_le_of_lt j₁.2
  have h2_le : j₂.1 + 1 ≤ q := Nat.succ_le_of_lt j₂.2
  have h12_le : j₁.1 + 1 ≤ j₂.1 + 1 := Nat.succ_le_succ (le_of_lt h12)
  -- Construct the two-stage adaptive sub-POVM `(P, Q)` on `ℂ^{Fin n → Bool}`:
  -- `P x₀` depends only on `nullOracle` (independent of `r₀, r₁`).
  -- `Q x₀ rα x₁` depends only on `lockOnly rα` (independent of `r_{!α}`).
  let P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    fun x₀ ↦ ∑ p : Fin (j₁.1 + 1) → Bool × (Fin n → Bool),
      if p (Fin.last j₁.1) = (α, x₀) then
        dualSubState adv (nullOracle Msg n) (j₁.1 + 1) h1_le p 1
      else 0
  let noEarlyAcc (rα : Fin n → Bool) (p : Fin (j₁.1 + 1) → Bool × (Fin n → Bool)) : Prop :=
    ∀ i : Fin j₁.1, ¬ ((p i.castSucc).1 = α ∧ fuzzyAccept rα (p i.castSucc).2)
  let Q : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) →
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    fun x₀ rα x₁ ↦ ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
      if noEarlyAcc rα (takePrefix h12_le p) ∧
          (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀) ∧
          p (Fin.last j₂.1) = (!α, x₁) then
        dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1
      else 0
  have hQ_psd : ∀ x₀ rα x₁, (Q x₀ rα x₁).PosSemidef := by
    intro x₀ rα x₁
    refine Matrix.posSemidef_sum _ fun p _ ↦ ?_
    split_ifs
    · exact dualSubState_posSemidef adv _ _ h2_le p Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  have hP_le : (1 - ∑ x₀ : Fin n → Bool, P x₀).PosSemidef := by
    have hsumP : ∑ x₀ : Fin n → Bool, P x₀ =
        ∑ p : Fin (j₁.1 + 1) → Bool × (Fin n → Bool),
          if (p (Fin.last j₁.1)).1 = α then
            dualSubState adv (nullOracle Msg n) (j₁.1 + 1) h1_le p 1
          else 0 := by
      dsimp only [P]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hβ : (p (Fin.last j₁.1)).1 = α
      · rw [Finset.sum_eq_single (p (Fin.last j₁.1)).2]
        · have heq : p (Fin.last j₁.1) = (α, (p (Fin.last j₁.1)).2) := Prod.ext hβ rfl
          simp only [hβ, ↓reduceIte]
          exact ite_eq_left_iff.mpr fun h ↦ absurd heq h
        · intro x _ hx
          have hne : p (Fin.last j₁.1) ≠ (α, x) := fun h ↦ hx (congrArg Prod.snd h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hβ, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : p (Fin.last j₁.1) ≠ (α, x) := fun h ↦ hβ (congrArg Prod.fst h)
        simp [hne]
    rw [hsumP, ← sum_dualSubState_all adv (nullOracle Msg n) (j₁.1 + 1) h1_le]
    have h1 := sum_ite_le_sum_psd
      (fun p : Fin (j₁.1 + 1) → Bool × (Fin n → Bool) ↦ (p (Fin.last j₁.1)).1 = α)
      (fun _ ↦ True) (fun _ _ ↦ trivial)
      (fun p ↦ dualSubState adv (nullOracle Msg n) (j₁.1 + 1) h1_le p 1)
      (fun p ↦ dualSubState_posSemidef adv _ _ h1_le p Matrix.PosSemidef.one)
    simpa only [↓reduceIte] using h1
  have hQ_le : ∀ x₀ rα, (P x₀ - ∑ x₁ : Fin n → Bool, Q x₀ rα x₁).PosSemidef := by
    intro x₀ rα
    have hsumQ : ∑ x₁ : Fin n → Bool, Q x₀ rα x₁ =
        ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
          if noEarlyAcc rα (takePrefix h12_le p) ∧
              (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀) ∧
              (p (Fin.last j₂.1)).1 = !α then
            dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1
          else 0 := by
      dsimp only [Q]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : noEarlyAcc rα (takePrefix h12_le p) ∧
          (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀)
      · by_cases h2 : (p (Fin.last j₂.1)).1 = !α
        · rw [Finset.sum_eq_single (p (Fin.last j₂.1)).2]
          · have heq : p (Fin.last j₂.1) = (!α, (p (Fin.last j₂.1)).2) := Prod.ext h2 rfl
            have hall : noEarlyAcc rα (takePrefix h12_le p) ∧
                (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀) ∧
                p (Fin.last j₂.1) = (!α, (p (Fin.last j₂.1)).2) := ⟨h1.1, h1.2, heq⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.1, h1.2, h2⟩ h]
          · intro x _ hx
            have hne : p (Fin.last j₂.1) ≠ (!α, x) := fun h ↦ hx (congrArg Prod.snd h).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [h1, h2, and_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hne : p (Fin.last j₂.1) ≠ (!α, x) := fun h ↦ h2 (congrArg Prod.fst h)
          simp [hne]
      · have hnot1 : ∀ x : Fin n → Bool, ¬ (noEarlyAcc rα (takePrefix h12_le p) ∧
            (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀) ∧ p (Fin.last j₂.1) = (!α, x)) :=
          fun _ h ↦ h1 ⟨h.1, h.2.1⟩
        have hnot2 : ¬ (noEarlyAcc rα (takePrefix h12_le p) ∧
            (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀) ∧ (p (Fin.last j₂.1)).1 = !α) :=
          fun h ↦ h1 ⟨h.1, h.2.1⟩
        simp only [hnot1, hnot2, ↓reduceIte, Finset.sum_const_zero]
    -- Drop `(p (Fin.last j₂.1)).1 = !α` and collapse extensions back to `j₁ + 1`.
    let M_mid : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
        if noEarlyAcc rα (takePrefix h12_le p) ∧
            (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀) then
          dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1
        else 0
    have hstep1 : (M_mid - ∑ x₁ : Fin n → Bool, Q x₀ rα x₁).PosSemidef := by
      rw [hsumQ]
      exact sum_ite_le_sum_psd _ _ (fun _ h ↦ ⟨h.1, h.2.1⟩) _
        (fun p ↦ dualSubState_posSemidef adv _ _ h2_le p Matrix.PosSemidef.one)
    have hM_mid_eq : M_mid =
        ∑ p₀ : Fin (j₁.1 + 1) → Bool × (Fin n → Bool),
          if noEarlyAcc rα p₀ ∧ p₀ (Fin.last j₁.1) = (α, x₀) then
            dualSubState adv (nullOracle Msg n) (j₁.1 + 1) h1_le p₀ 1
          else 0 := by
      -- Group `p : Fin (j₂.1 + 1) → ...` by its prefix `p₀ = takePrefix h12_le p`.
      have hgroup : M_mid =
          ∑ p₀ : Fin (j₁.1 + 1) → Bool × (Fin n → Bool),
            if noEarlyAcc rα p₀ ∧ p₀ (Fin.last j₁.1) = (α, x₀) then
              ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
                if takePrefix h12_le p = p₀ then
                  dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1
                else 0
            else 0 := by
        have hpart (p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool)) :
            (if noEarlyAcc rα (takePrefix h12_le p) ∧
                (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀) then
              dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1 else 0) =
            ∑ p₀ : Fin (j₁.1 + 1) → Bool × (Fin n → Bool),
              if noEarlyAcc rα p₀ ∧ p₀ (Fin.last j₁.1) = (α, x₀) then
                (if takePrefix h12_le p = p₀ then
                  dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1 else 0)
              else 0 := by
          rw [Finset.sum_eq_single (takePrefix h12_le p)]
          · simp
          · intro p₀ _ hp₀; simp [Ne.symm hp₀]
          · intro h; exact absurd (Finset.mem_univ _) h
        dsimp only [M_mid]
        simp_rw [hpart]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
        by_cases hcond : noEarlyAcc rα p₀ ∧ p₀ (Fin.last j₁.1) = (α, x₀) <;> simp [hcond]
      rw [hgroup]
      refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
      split_ifs with hcond
      · -- Collapse extensions to `j₁ + 1`, then switch `lockOnly` to `nullOracle`.
        have hcollapse :
            ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
              (if takePrefix h12_le p = p₀ then
                dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1 else 0) =
            dualSubState adv (lockOnly rα) (j₁.1 + 1) h1_le p₀ 1 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h12_le
          have haux : ∀ (m' : ℕ) (hm : m' = j₁.1 + 1 + d) (hm_le : m' ≤ q)
              (h1m : j₁.1 + 1 ≤ m'),
              ∑ p : Fin m' → Bool × (Fin n → Bool),
                (if takePrefix h1m p = p₀ then
                  dualSubState adv (lockOnly rα) m' hm_le p 1 else 0) =
              dualSubState adv (lockOnly rα) (j₁.1 + 1) h1_le p₀ 1 := by
            intro m' hm hm_le h1m
            subst hm
            exact sum_dualSubState_ext adv (lockOnly rα) (j₁.1 + 1) d hm_le p₀
          exact haux (j₂.1 + 1) hd h2_le h12_le
        rw [hcollapse]
        refine dualSubState_congr_oracle adv _ _ (j₁.1 + 1) h1_le p₀ 1 ?_
        intro i hi
        have hi' : i.1 < j₁.1 := Nat.lt_of_succ_lt_succ hi
        have hno := hcond.1 ⟨i.1, hi'⟩
        have hpeq : p₀ (Fin.castSucc ⟨i.1, hi'⟩) = p₀ i := by congr 1
        rw [hpeq] at hno
        rw [nullOracle_apply]
        dsimp only [lockOnly]
        split_ifs with hβ
        · rw [fuzzyLock_eq_none_iff]
          exact fun hacc ↦ hno ⟨hβ, hacc⟩
        · rfl
      · rfl
    have hstep2 : (P x₀ - M_mid).PosSemidef := by
      rw [hM_mid_eq]
      exact sum_ite_le_sum_psd _ _ (fun _ h ↦ h.2) _
        (fun p₀ ↦ dualSubState_posSemidef adv _ _ h1_le p₀ Matrix.PosSemidef.one)
    have hsplit : P x₀ - ∑ x₁ : Fin n → Bool, Q x₀ rα x₁ =
        (P x₀ - M_mid) + (M_mid - ∑ x₁ : Fin n → Bool, Q x₀ rα x₁) := by abel
    rw [hsplit]
    exact hstep2.add hstep1
  -- Pointwise bound per `(r₀, r₁)`: collapse full `qs` to `p : Fin (j₂.1 + 1) → ...`, switch
  -- `realOracle` to `lockOnly r_α`, and group by `(x₀, x₁)`.
  have hpoint (r₀ r₁ : Fin n → Bool) :
      ∑ qs : Fin q → Bool × (Fin n → Bool),
        (if firstAcc r₀ r₁ qs = some j₁ ∧ (qs j₁).1 = α ∧
            (qs j₂).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j₂).2 ∧
            (∀ i : Fin q, i < j₂ →
              ¬ ((qs i).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs i).2)) then
          (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
        else 0) ≤
      ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
        if fuzzyAccept (if α then r₁ else r₀) x₀ ∧ fuzzyAccept (if α then r₀ else r₁) x₁ then
          (Q x₀ (if α then r₁ else r₀) x₁ * qracState r₀ r₁).trace.re
        else 0 := by
    let rα := if α then r₁ else r₀
    let rOther := if α then r₀ else r₁
    -- The bad-pair event depends only on `p = takePrefix h2_le qs`, and `realOracle`
    -- agrees with `lockOnly rα` on `p 0 .. j₂ - 1`.
    let goodP (p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool)) : Prop :=
      noEarlyAcc rα (takePrefix h12_le p) ∧
      ((takePrefix h12_le p) (Fin.last j₁.1)).1 = α ∧
      fuzzyAccept rα ((takePrefix h12_le p) (Fin.last j₁.1)).2 ∧
      (p (Fin.last j₂.1)).1 = !α ∧
      fuzzyAccept rOther (p (Fin.last j₂.1)).2 ∧
      (∀ i : Fin j₂.1, ¬ ((p i.castSucc).1 = !α ∧ fuzzyAccept rOther (p i.castSucc).2))
    have himp (qs : Fin q → Bool × (Fin n → Bool)) :
        (firstAcc r₀ r₁ qs = some j₁ ∧ (qs j₁).1 = α ∧
          (qs j₂).1 = !α ∧ fuzzyAccept rOther (qs j₂).2 ∧
          (∀ i : Fin q, i < j₂ → ¬ ((qs i).1 = !α ∧ fuzzyAccept rOther (qs i).2))) →
        goodP (takePrefix h2_le qs) := by
      rintro ⟨hfirst, hα1, hα2, hacc2, hnoOther⟩
      have hpre := (isFirstAccPrefix_iff r₀ r₁ j₁ _).mp
        ((firstAcc_eq_some_iff_prefix r₀ r₁ qs j₁).mp hfirst)
      have htake_eq : takePrefix h12_le (takePrefix h2_le qs) = takePrefix h1_le qs :=
        takePrefix_takePrefix h12_le h2_le qs
      have hlast1 : takePrefix h1_le qs (Fin.last j₁.1) = qs j₁ := by
        rw [takePrefix_apply]; congr 1
      have hlast2 : takePrefix h2_le qs (Fin.last j₂.1) = qs j₂ := by
        rw [takePrefix_apply]; congr 1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htake_eq]
        intro i ⟨hbi, hacci⟩
        apply hpre.2 i
        rw [isAcc_iff, hbi]
        simpa only [rα] using hacci
      · rw [htake_eq, hlast1]; exact hα1
      · have h1 := (isAcc_iff r₀ r₁ _).mp hpre.1
        rw [htake_eq, hlast1]
        rw [hlast1, hα1] at h1
        exact h1
      · rw [hlast2]; exact hα2
      · rw [hlast2]; exact hacc2
      · intro i
        rw [takePrefix_apply]
        exact hnoOther (Fin.castLE h2_le i.castSucc) i.2
    have hstepA :
        ∑ qs : Fin q → Bool × (Fin n → Bool),
          (if firstAcc r₀ r₁ qs = some j₁ ∧ (qs j₁).1 = α ∧
              (qs j₂).1 = !α ∧ fuzzyAccept rOther (qs j₂).2 ∧
              (∀ i : Fin q, i < j₂ → ¬ ((qs i).1 = !α ∧ fuzzyAccept rOther (qs i).2)) then
            (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
          else 0) ≤
        ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
          if goodP p then
            (dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1 * qracState r₀ r₁).trace.re
          else 0 := by
      calc _ ≤ ∑ qs : Fin q → Bool × (Fin n → Bool),
            if goodP (takePrefix h2_le qs) then
              (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
            else 0 := by
            refine Finset.sum_le_sum fun qs _ ↦ ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd (himp qs h1) h2
            · exact (Complex.nonneg_iff.mp (subState_posSemidef adv _ q le_rfl qs
                (isDensityMatrix_qracState r₀ r₁).posSemidef).trace_nonneg).1
            · exact le_rfl
        _ = ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
              if goodP p then
                ∑ qs : Fin q → Bool × (Fin n → Bool),
                  if takePrefix h2_le qs = p then
                    (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
                  else 0
              else 0 := by
            have hpart (qs : Fin q → Bool × (Fin n → Bool)) :
                (if goodP (takePrefix h2_le qs) then
                  (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
                else 0) =
                ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
                  if goodP p then
                    (if takePrefix h2_le qs = p then
                      (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs
                        (qracState r₀ r₁)).trace.re else 0)
                  else 0 := by
              rw [Finset.sum_eq_single (takePrefix h2_le qs)]
              · simp
              · intro p _ hp; simp [Ne.symm hp]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hpart]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hg : goodP p <;> simp [hg]
        _ = ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
              if goodP p then
                (dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1 * qracState r₀ r₁).trace.re
              else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            split_ifs with hg
            · have hre := congrArg Complex.re
                (sum_subState_ext_trace adv (realOracle r₀ r₁ m₀ m₁) h2_le le_rfl p
                  (qracState r₀ r₁))
              rw [Complex.re_sum] at hre
              have heq_sum :
                  ∑ qs : Fin q → Bool × (Fin n → Bool),
                    (if takePrefix h2_le qs = p then
                      (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs
                        (qracState r₀ r₁)).trace.re else 0) =
                  (subState adv (realOracle r₀ r₁ m₀ m₁) (j₂.1 + 1) h2_le p
                    (qracState r₀ r₁)).trace.re := by
                rw [← hre]
                refine Finset.sum_congr rfl fun qs _ ↦ ?_
                split_ifs <;> simp
              rw [heq_sum]
              have hcongr :
                  subState adv (realOracle r₀ r₁ m₀ m₁) (j₂.1 + 1) h2_le p (qracState r₀ r₁) =
                  subState adv (lockOnly rα) (j₂.1 + 1) h2_le p (qracState r₀ r₁) := by
                refine subState_congr_oracle adv _ _ (j₂.1 + 1) h2_le p _ ?_
                intro i hi
                have hi' : i.1 < j₂.1 := Nat.lt_of_succ_lt_succ hi
                have hno := hg.2.2.2.2.2 ⟨i.1, hi'⟩
                have hpeq : p (Fin.castSucc ⟨i.1, hi'⟩) = p i := by congr 1
                rw [hpeq] at hno
                rw [realOracle_apply]
                dsimp only [lockOnly, m, rα]
                by_cases hbi : (p i).1 = α
                · simp only [hbi, ↓reduceIte]
                  cases α <;> simp
                · have hnot : (p i).1 = !α := by
                    cases h1 : (p i).1 <;> cases h2 : α <;> simp_all
                  simp only [hbi, ↓reduceIte]
                  have hna : ¬ fuzzyAccept rOther (p i).2 := fun hacc ↦ hno ⟨hnot, hacc⟩
                  cases hα : α
                  · simp only [hα, Bool.not_false] at hnot
                    simp only [hnot, ↓reduceIte]
                    exact (fuzzyLock_eq_none_iff r₁ m₁ (p i).2).mpr
                      (by simpa [rOther, hα] using hna)
                  · simp only [hα, Bool.not_true] at hnot
                    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
                    exact (fuzzyLock_eq_none_iff r₀ m₀ (p i).2).mpr
                      (by simpa [rOther, hα] using hna)
              rw [hcongr, trace_subState_eq_dual]
            · rfl
    refine hstepA.trans ?_
    have hstepB :
        ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
          (if fuzzyAccept rα x₀ ∧ fuzzyAccept rOther x₁ then
            (Q x₀ rα x₁ * qracState r₀ r₁).trace.re else 0) =
        ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
          if noEarlyAcc rα (takePrefix h12_le p) ∧
              ((takePrefix h12_le p) (Fin.last j₁.1)).1 = α ∧
              fuzzyAccept rα ((takePrefix h12_le p) (Fin.last j₁.1)).2 ∧
              (p (Fin.last j₂.1)).1 = !α ∧
              fuzzyAccept rOther (p (Fin.last j₂.1)).2 then
            (dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1 * qracState r₀ r₁).trace.re
          else 0 := by
      have hexpand (x₀ x₁ : Fin n → Bool) :
          (if fuzzyAccept rα x₀ ∧ fuzzyAccept rOther x₁ then
            (Q x₀ rα x₁ * qracState r₀ r₁).trace.re else 0) =
          ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
            if fuzzyAccept rα x₀ ∧ fuzzyAccept rOther x₁ ∧
                noEarlyAcc rα (takePrefix h12_le p) ∧
                (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀) ∧
                p (Fin.last j₂.1) = (!α, x₁) then
              (dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1 * qracState r₀ r₁).trace.re
            else 0 := by
        dsimp only [Q]
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        by_cases ha : fuzzyAccept rα x₀ ∧ fuzzyAccept rOther x₁
        · simp only [ha, ↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> simp
        · simp only [ha, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hfalse : ¬ (fuzzyAccept rα x₀ ∧ fuzzyAccept rOther x₁ ∧
              noEarlyAcc rα (takePrefix h12_le p) ∧
              (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀) ∧
              p (Fin.last j₂.1) = (!α, x₁)) := fun h ↦ ha ⟨h.1, h.2.1⟩
          simp [hfalse]
      simp_rw [hexpand]
      have hswap :
          ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
            ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
              (if fuzzyAccept rα x₀ ∧ fuzzyAccept rOther x₁ ∧
                  noEarlyAcc rα (takePrefix h12_le p) ∧
                  (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀) ∧
                  p (Fin.last j₂.1) = (!α, x₁) then
                (dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1 *
                  qracState r₀ r₁).trace.re
              else 0) =
          ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
            ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
              (if fuzzyAccept rα x₀ ∧ fuzzyAccept rOther x₁ ∧
                  noEarlyAcc rα (takePrefix h12_le p) ∧
                  (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀) ∧
                  p (Fin.last j₂.1) = (!α, x₁) then
                (dualSubState adv (lockOnly rα) (j₂.1 + 1) h2_le p 1 *
                  qracState r₀ r₁).trace.re
              else 0) := by
        calc _ = ∑ x₀ : Fin n → Bool, ∑ p : Fin (j₂.1 + 1) → Bool × (Fin n → Bool),
              ∑ x₁ : Fin n → Bool, _ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      set x₀p := ((takePrefix h12_le p) (Fin.last j₁.1)).2
      set x₁p := (p (Fin.last j₂.1)).2
      rw [Finset.sum_eq_single x₀p]
      · rw [Finset.sum_eq_single x₁p]
        · by_cases hc : noEarlyAcc rα (takePrefix h12_le p) ∧
              ((takePrefix h12_le p) (Fin.last j₁.1)).1 = α ∧
              fuzzyAccept rα x₀p ∧
              (p (Fin.last j₂.1)).1 = !α ∧
              fuzzyAccept rOther x₁p
          · have he1 : (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀p) := Prod.ext hc.2.1 rfl
            have he2 : p (Fin.last j₂.1) = (!α, x₁p) := Prod.ext hc.2.2.2.1 rfl
            have hall : fuzzyAccept rα x₀p ∧ fuzzyAccept rOther x₁p ∧
                noEarlyAcc rα (takePrefix h12_le p) ∧
                (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀p) ∧
                p (Fin.last j₂.1) = (!α, x₁p) := ⟨hc.2.2.1, hc.2.2.2.2, hc.1, he1, he2⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h,
              ite_eq_left_iff.mpr fun h ↦ absurd hc h]
          · simp only [hc, ↓reduceIte]
            have hnot : ¬ (fuzzyAccept rα x₀p ∧ fuzzyAccept rOther x₁p ∧
                noEarlyAcc rα (takePrefix h12_le p) ∧
                (takePrefix h12_le p) (Fin.last j₁.1) = (α, x₀p) ∧
                p (Fin.last j₂.1) = (!α, x₁p)) := fun h ↦
              hc ⟨h.2.2.1, congrArg Prod.fst h.2.2.2.1, h.1, congrArg Prod.fst h.2.2.2.2, h.2.1⟩
            simp [hnot]
        · intro x₁ _ hx₁
          have hne : p (Fin.last j₂.1) ≠ (!α, x₁) := fun h ↦ hx₁ (congrArg Prod.snd h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ x₁p) h
      · intro x₀ _ hx₀
        refine Finset.sum_eq_zero fun x₁ _ ↦ ?_
        have hne : (takePrefix h12_le p) (Fin.last j₁.1) ≠ (α, x₀) :=
          fun h ↦ hx₀ (congrArg Prod.snd h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ x₀p) h
    rw [hstepB]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩ h2
    · exact (Complex.nonneg_iff.mp ((dualSubState_posSemidef adv _ _ h2_le p
        Matrix.PosSemidef.one).trace_mul_nonneg (isDensityMatrix_qracState r₀ r₁).posSemidef)).1
    · exact le_rfl
  calc _ ≤ ((4 : ℝ) ^ n)⁻¹ *
          ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
            ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
              if fuzzyAccept (if α then r₁ else r₀) x₀ ∧ fuzzyAccept (if α then r₀ else r₁) x₁ then
                (Q x₀ (if α then r₁ else r₀) x₁ * qracState r₀ r₁).trace.re
              else 0 := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun r₀ _ ↦ Finset.sum_le_sum fun r₁ _ ↦ hpoint r₀ r₁)
            (by positivity)
    _ ≤ (19 / 20 : ℝ) ^ n := twoStage_win_prob_le_alpha α P Q hQ_psd hQ_le hP_le

/-- Union bound over `α ∈ Bool` and `0 ≤ j₁ < j₂ < q`: the probability that `adv` makes an
accepting query to both `O₀` and `O₁` is at most `q² · (19 / 20)^n`. -/
private theorem bothAccepted_prob_le
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q) (m₀ m₁ : Msg) :
    ((4 : ℝ) ^ n)⁻¹ *
      ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
        ∑ qs : Fin q → Bool × (Fin n → Bool),
          (if bothAccepted r₀ r₁ qs then
            (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
          else 0) ≤ (q : ℝ) ^ 2 * (19 / 20 : ℝ) ^ n := by
  have hpoint (r₀ r₁ : Fin n → Bool) (qs : Fin q → Bool × (Fin n → Bool)) :
      (if bothAccepted r₀ r₁ qs then
        (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
      else 0) ≤
      ∑ α : Bool, ∑ j₁ : Fin q, ∑ j₂ : Fin q,
        if j₁ < j₂ then
          (if firstAcc r₀ r₁ qs = some j₁ ∧ (qs j₁).1 = α ∧
              (qs j₂).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j₂).2 ∧
              (∀ i : Fin q, i < j₂ →
                ¬ ((qs i).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs i).2)) then
            (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
          else 0)
        else 0 := by
    have htr_nn : 0 ≤ (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs
        (qracState r₀ r₁)).trace.re :=
      (Complex.nonneg_iff.mp (subState_posSemidef adv _ q le_rfl qs
        (isDensityMatrix_qracState r₀ r₁).posSemidef).trace_nonneg).1
    by_cases hbad : bothAccepted r₀ r₁ qs
    · simp only [hbad, ↓reduceIte]
      have hbad' := (bothAccepted_iff r₀ r₁ qs).mp hbad
      have hexAcc : ∃ j : Fin q, isAcc r₀ r₁ (qs j) := by
        obtain ⟨⟨i₀, hbi₀, hacci₀⟩, _⟩ := hbad'
        exact ⟨i₀, (isAcc_iff r₀ r₁ (qs i₀)).mpr (by rw [hbi₀]; exact hacci₀)⟩
      obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin q, firstAcc r₀ r₁ qs = some j₁ := by
        cases h : firstAcc r₀ r₁ qs with
        | none =>
            have hno := (firstAcc_eq_none_iff r₀ r₁ qs).mp h
            obtain ⟨j, hj⟩ := hexAcc
            exact absurd hj (hno j)
        | some j₁ => exact ⟨j₁, rfl⟩
      set α := (qs j₁).1
      let SOther : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦
        (qs j).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j).2
      have hOtherNonempty : SOther.Nonempty := by
        cases hα : α
        · obtain ⟨_, ⟨i₁, hbi₁, hacci₁⟩⟩ := hbad'
          exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, by simpa [hα] using hbi₁,
            by simpa [hα] using hacci₁⟩⟩
        · obtain ⟨⟨i₀, hbi₀, hacci₀⟩, _⟩ := hbad'
          exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simpa [hα] using hbi₀,
            by simpa [hα] using hacci₀⟩⟩
      let j₂ : Fin q := SOther.min' hOtherNonempty
      have hj₂_mem : (qs j₂).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j₂).2 :=
        (Finset.mem_filter.mp (Finset.min'_mem SOther hOtherNonempty)).2
      have hj₂_min : ∀ i : Fin q, i < j₂ →
          ¬ ((qs i).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs i).2) := by
        intro i hi hcond
        have hle := Finset.min'_le SOther i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcond⟩)
        exact not_lt.mpr hle hi
      have h12 : j₁ < j₂ := by
        have hj₂_acc : isAcc r₀ r₁ (qs j₂) := by
          rw [isAcc_iff, hj₂_mem.1]
          cases hα : α <;> simpa [hα] using hj₂_mem.2
        have hle : j₁ ≤ j₂ := by
          by_contra hlt
          exact ((firstAcc_eq_some_iff r₀ r₁ qs j₁).mp hj₁).2 j₂ (not_le.mp hlt) hj₂_acc
        have hne : j₁ ≠ j₂ := fun heq ↦ by
          have h1 : (qs j₁).1 = !α := heq ▸ hj₂_mem.1
          have h2 : α = !α := h1
          cases hα : α <;> simp [hα] at h2
        exact lt_of_le_of_ne hle hne
      have hcond_hit :
          firstAcc r₀ r₁ qs = some j₁ ∧ (qs j₁).1 = α ∧
          (qs j₂).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j₂).2 ∧
          (∀ i : Fin q, i < j₂ →
            ¬ ((qs i).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs i).2)) :=
        ⟨hj₁, rfl, hj₂_mem.1, hj₂_mem.2, hj₂_min⟩
      have hnonneg : ∀ β : Bool, ∀ a b : Fin q,
          0 ≤ if a < b then
            (if firstAcc r₀ r₁ qs = some a ∧ (qs a).1 = β ∧
                (qs b).1 = !β ∧ fuzzyAccept (if β then r₀ else r₁) (qs b).2 ∧
                (∀ i : Fin q, i < b →
                  ¬ ((qs i).1 = !β ∧ fuzzyAccept (if β then r₀ else r₁) (qs i).2)) then
              (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
            else 0)
          else 0 := fun β a b ↦ by split_ifs <;> linarith
      calc (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
          = if j₁ < j₂ then
              (if firstAcc r₀ r₁ qs = some j₁ ∧ (qs j₁).1 = α ∧
                  (qs j₂).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j₂).2 ∧
                  (∀ i : Fin q, i < j₂ →
                    ¬ ((qs i).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs i).2)) then
                (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
              else 0)
            else 0 := by
              rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h,
                ite_eq_left_iff.mpr fun h ↦ absurd hcond_hit h]
        _ ≤ ∑ j₂' : Fin q, if j₁ < j₂' then
              (if firstAcc r₀ r₁ qs = some j₁ ∧ (qs j₁).1 = α ∧
                  (qs j₂').1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j₂').2 ∧
                  (∀ i : Fin q, i < j₂' →
                    ¬ ((qs i).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs i).2)) then
                (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
              else 0)
            else 0 := Finset.single_le_sum (fun b _ ↦ hnonneg α j₁ b) (Finset.mem_univ j₂)
        _ ≤ ∑ j₁' : Fin q, ∑ j₂' : Fin q, if j₁' < j₂' then
              (if firstAcc r₀ r₁ qs = some j₁' ∧ (qs j₁').1 = α ∧
                  (qs j₂').1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j₂').2 ∧
                  (∀ i : Fin q, i < j₂' →
                    ¬ ((qs i).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs i).2)) then
                (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
              else 0)
            else 0 := Finset.single_le_sum
              (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnonneg α a b) (Finset.mem_univ j₁)
        _ ≤ _ := Finset.single_le_sum
              (fun β _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnonneg β a b)
              (Finset.mem_univ α)
    · simp only [hbad, ↓reduceIte]
      refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
      split_ifs <;> linarith
  have hsum_bound :
      ((4 : ℝ) ^ n)⁻¹ *
        ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
          ∑ qs : Fin q → Bool × (Fin n → Bool),
            (if bothAccepted r₀ r₁ qs then
              (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
            else 0) ≤
      ∑ α : Bool, ∑ j₁ : Fin q, ∑ j₂ : Fin q,
        if j₁ < j₂ then (19 / 20 : ℝ) ^ n else 0 := by
    calc _ ≤ ((4 : ℝ) ^ n)⁻¹ *
            ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
              ∑ qs : Fin q → Bool × (Fin n → Bool),
                ∑ α : Bool, ∑ j₁ : Fin q, ∑ j₂ : Fin q,
                  if j₁ < j₂ then
                    (if firstAcc r₀ r₁ qs = some j₁ ∧ (qs j₁).1 = α ∧
                        (qs j₂).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j₂).2 ∧
                        (∀ i : Fin q, i < j₂ →
                          ¬ ((qs i).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs i).2)) then
                      (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
                    else 0)
                  else 0 := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun r₀ _ ↦ Finset.sum_le_sum fun r₁ _ ↦
                Finset.sum_le_sum fun qs _ ↦ hpoint r₀ r₁ qs)
              (by positivity)
      _ = ∑ α : Bool, ∑ j₁ : Fin q, ∑ j₂ : Fin q,
            if j₁ < j₂ then
              ((4 : ℝ) ^ n)⁻¹ *
                ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
                  ∑ qs : Fin q → Bool × (Fin n → Bool),
                    (if firstAcc r₀ r₁ qs = some j₁ ∧ (qs j₁).1 = α ∧
                        (qs j₂).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j₂).2 ∧
                        (∀ i : Fin q, i < j₂ →
                          ¬ ((qs i).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs i).2)) then
                      (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
                    else 0)
            else 0 := by
            -- Pull the outer 3 sums `(r₀, r₁, qs)` inside `(α, j₁, j₂)`.
            have hswap33 {A B C D E G : Type} [Fintype A] [Fintype B] [Fintype C]
                [Fintype D] [Fintype E] [Fintype G]
                (f : A → B → C → D → E → G → ℝ) :
                ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, ∑ g : G, f a b c d e g =
                ∑ d : D, ∑ e : E, ∑ g : G, ∑ a : A, ∑ b : B, ∑ c : C, f a b c d e g := by
              calc _ = ∑ p : (A × B) × C, ∑ r : (D × E) × G,
                    f p.1.1 p.1.2 p.2 r.1.1 r.1.2 r.2 := by
                    simp only [Fintype.sum_prod_type]
                _ = ∑ r : (D × E) × G, ∑ p : (A × B) × C,
                    f p.1.1 p.1.2 p.2 r.1.1 r.1.2 r.2 := Finset.sum_comm
                _ = _ := by simp only [Fintype.sum_prod_type]
            rw [hswap33 (fun r₀ r₁ qs α j₁ j₂ ↦
              if j₁ < j₂ then
                (if firstAcc r₀ r₁ qs = some j₁ ∧ (qs j₁).1 = α ∧
                    (qs j₂).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs j₂).2 ∧
                    (∀ i : Fin q, i < j₂ →
                      ¬ ((qs i).1 = !α ∧ fuzzyAccept (if α then r₀ else r₁) (qs i).2)) then
                  (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
                else 0)
              else 0), Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
            by_cases h12 : j₁ < j₂ <;> simp [h12]
      _ ≤ ∑ α : Bool, ∑ j₁ : Fin q, ∑ j₂ : Fin q,
            if j₁ < j₂ then (19 / 20 : ℝ) ^ n else 0 := by
            refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun j₁ _ ↦
              Finset.sum_le_sum fun j₂ _ ↦ ?_
            by_cases h12 : j₁ < j₂
            · simp only [h12, ↓reduceIte]
              exact badPair_prob_le adv m₀ m₁ α j₁ j₂ h12
            · simp only [h12, ↓reduceIte, le_rfl]
  refine hsum_bound.trans ?_
  have hcount :
      ∑ α : Bool, ∑ j₁ : Fin q, ∑ j₂ : Fin q, (if j₁ < j₂ then (19 / 20 : ℝ) ^ n else 0) =
      ((2 * (Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2).card : ℕ) : ℝ) *
        (19 / 20 : ℝ) ^ n := by
    rw [Fintype.sum_bool, ← two_mul, ← Fintype.sum_prod_type']
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  rw [hcount]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hle : ((2 * (Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2).card : ℕ) : ℝ) ≤
      ((q ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_lt_pairs q
  simpa only [Nat.cast_pow] using hle

/-! ### Theorem 4.3 (`thm:otmSound`): Unconditional Soundness of Protocol 1 -/

/-- Concrete quantitative soundness bound for Protocol 1: for any `q`-query adaptive quantum
adversary `adv` and any messages `m₀, m₁`, the statistical distance between real execution and
the at-most-one-query simulator `otmSimulator adv` is at most `q² · (19 / 20)^n`. -/
theorem otm_soundness_concrete
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q) (m₀ m₁ : Msg) :
    StatisticallyClose (realExec adv m₀ m₁) ((otmSimulator adv).run (idealOTMOracle m₀ m₁))
      (Real.toNNReal ((q : ℝ) ^ 2 * (19 / 20 : ℝ) ^ n)) := by
  change dist (realExec adv m₀ m₁) ((otmSimulator adv).run (idealOTMOracle m₀ m₁)) ≤
    (Real.toNNReal ((q : ℝ) ^ 2 * (19 / 20 : ℝ) ^ n) : ℝ)
  rw [Real.coe_toNNReal _ (by positivity)]
  exact (dist_realExec_otmSimulator_le_bothAccepted adv m₀ m₁).trans
    (bothAccepted_prob_le adv m₀ m₁)

end SoundnessProof

/-- **Theorem 4.3 (`thm:otmSound`, `main.tex:741-755`)**: Protocol 1 is unconditionally
statistically sound against any family of adaptive quantum oracle adversaries making at most a
polynomially bounded number `q n` of queries to `(O₀, O₁)`. For every such family there exist an
at-most-one-query simulator family `sim` and a negligible function `γ` such that for all messages
`m₀, m₁` and all `n`, the real execution and ideal simulation are `γ n`-statistically close. -/
theorem otm_soundness {Msg : Type*} {Out Work KrausInit Kraus : ℕ → Type*}
    [∀ n, Fintype (Out n)] [∀ n, Fintype (Work n)] [∀ n, DecidableEq (Work n)]
    [∀ n, Fintype (KrausInit n)] [∀ n, Fintype (Kraus n)]
    {q : ℕ → ℕ} (hq : Cslib.PolynomiallyBounded q)
    (adv : ∀ n, QuantumOracleAdversary Msg (Out n) (Work n) (KrausInit n) (Kraus n) n (q n)) :
    ∃ (sim : ∀ n, OneQuerySimulator Msg (Out n) (SimState n (q n))) (γ : ℕ → ℝ≥0),
      Cslib.Crypto.Negligible γ ∧
      ∀ (m₀ m₁ : Msg) (n : ℕ),
        StatisticallyClose (realExec (adv n) m₀ m₁)
          ((sim n).run (idealOTMOracle m₀ m₁)) (γ n) := by
  refine ⟨fun n ↦ otmSimulator (adv n),
    fun n ↦ ((q n ^ 2 : ℕ) : ℝ≥0) * ((19 / 20 : ℝ≥0) ^ n), ?_, ?_⟩
  · have hq2 : Cslib.PolynomiallyBounded (fun n ↦ q n ^ 2) := hq.pow 2
    have hgeom : Cslib.Crypto.Negligible (fun n ↦ (19 / 20 : ℝ≥0) ^ n) :=
      Cslib.Crypto.negligible_geometric (by norm_num)
    exact hgeom.polynomiallyBounded_mul hq2
  · intro m₀ m₁ n
    have hconc := otm_soundness_concrete (adv n) m₀ m₁
    have hbound : Real.toNNReal (((q n : ℝ) ^ 2) * (19 / 20 : ℝ) ^ n) =
        ((q n ^ 2 : ℕ) : ℝ≥0) * ((19 / 20 : ℝ≥0) ^ n) := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by positivity)]
      push_cast
      rfl
    rwa [hbound] at hconc

/-- Distinguisher-advantage form of Theorem 4.3 (`def:otmSound`, `main.tex:489-493`, `752-755`):
no (even computationally unbounded) distinguisher `D : Out n → Bool` can distinguish the real
execution of `adv n` from `sim n` with non-negligible probability. -/
theorem otm_soundness_distinguisher {Msg : Type*} {Out Work KrausInit Kraus : ℕ → Type*}
    [∀ n, Fintype (Out n)] [∀ n, Fintype (Work n)] [∀ n, DecidableEq (Work n)]
    [∀ n, Fintype (KrausInit n)] [∀ n, Fintype (Kraus n)]
    {q : ℕ → ℕ} (hq : Cslib.PolynomiallyBounded q)
    (adv : ∀ n, QuantumOracleAdversary Msg (Out n) (Work n) (KrausInit n) (Kraus n) n (q n)) :
    ∃ (sim : ∀ n, OneQuerySimulator Msg (Out n) (SimState n (q n))) (γ : ℕ → ℝ≥0),
      Cslib.Crypto.Negligible γ ∧
      ∀ (m₀ m₁ : Msg) (n : ℕ) (D : Out n → Bool),
        |((realExec (adv n) m₀ m₁).map D true).toReal -
          (((sim n).run (idealOTMOracle m₀ m₁)).map D true).toReal| ≤ (γ n : ℝ) := by
  obtain ⟨sim, γ, hγ, hclose⟩ := otm_soundness hq adv
  refine ⟨sim, γ, hγ, fun m₀ m₁ n D ↦ ?_⟩
  have hmap : StatisticallyClose ((realExec (adv n) m₀ m₁).map D)
      (((sim n).run (idealOTMOracle m₀ m₁)).map D) (γ n) :=
    (hclose m₀ m₁ n).map D
  have hdist : dist ((realExec (adv n) m₀ m₁).map D)
      (((sim n).run (idealOTMOracle m₀ m₁)).map D) ≤ (γ n : ℝ) := hmap
  rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool] at hdist
  have hsum_bool (p : PMF Bool) : (p false).toReal + (p true).toReal = 1 := by
    have hts := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at hts
    rw [← ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), add_comm, hts,
      ENNReal.toReal_one]
  have hsum_eq :
      (((realExec (adv n) m₀ m₁).map D) false).toReal +
        (((realExec (adv n) m₀ m₁).map D) true).toReal = 1 ∧
      ((((sim n).run (idealOTMOracle m₀ m₁)).map D) false).toReal +
        ((((sim n).run (idealOTMOracle m₀ m₁)).map D) true).toReal = 1 :=
    ⟨hsum_bool _, hsum_bool _⟩
  have habs :
      |(((realExec (adv n) m₀ m₁).map D) false).toReal -
        ((((sim n).run (idealOTMOracle m₀ m₁)).map D) false).toReal| =
      |(((realExec (adv n) m₀ m₁).map D) true).toReal -
        ((((sim n).run (idealOTMOracle m₀ m₁)).map D) true).toReal| := by
    have hdiff :
        (((realExec (adv n) m₀ m₁).map D) false).toReal -
          ((((sim n).run (idealOTMOracle m₀ m₁)).map D) false).toReal =
        -((((realExec (adv n) m₀ m₁).map D) true).toReal -
          ((((sim n).run (idealOTMOracle m₀ m₁)).map D) true).toReal) := by
      linarith
    rw [hdiff, abs_neg]
  linarith

/-! ### Non-Degenerate Honest Adversary Witness (Joint Non-Vacuity) -/

/-- Concrete 1-query honest adversary that measures `honestOTMPOVM n α`, queries oracle `α` once,
and outputs the oracle's response. -/
noncomputable def honestAdversary (Msg : Type*) [Fintype Msg] [DecidableEq Msg]
    (n : ℕ) (α : Bool) :
    QuantumOracleAdversary Msg (Option Msg) (Fin n → Bool) Unit Unit n 1 where
  init :=
    { kraus := fun _ _ ↦ 1
      sum_kraus := by simp }
  step := fun _ _ ↦
    { kraus := fun qry _ ↦
        if qry.1 = α then CFC.sqrt ((honestOTMPOVM n α).effect qry.2) else 0
      sum_kraus := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_unique]
        rw [Finset.sum_eq_single α]
        · have hterm (x : Fin n → Bool) :
              (CFC.sqrt ((honestOTMPOVM n α).effect x))ᴴ *
                CFC.sqrt ((honestOTMPOVM n α).effect x) =
              (honestOTMPOVM n α).effect x := by
            have hS : (CFC.sqrt ((honestOTMPOVM n α).effect x)).PosSemidef :=
              Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
            rw [hS.isHermitian.eq,
              CFC.sqrt_mul_sqrt_self _ ((honestOTMPOVM n α).posSemidef x).nonneg]
          simp only [↓reduceIte, hterm, POVM.sum_effect]
        · intro β _ hβ
          simp [hβ]
        · intro h; exact absurd (Finset.mem_univ α) h }
  finalMeas := fun hist ↦
    { effect := fun out ↦ if out = (hist 0).2.2 then 1 else 0
      posSemidef := fun out ↦ by
        split_ifs
        · exact Matrix.PosSemidef.one
        · exact Matrix.PosSemidef.zero
      sum_effect := by simp }

/-- The 1-query honest adversary executes identically to `otmProtocol.eval`, witnessing joint
non-vacuity of `otm_soundness` and `otm_correct` on distinct messages `m₀ = false ≠ true = m₁`. -/
theorem honestAdversary_realExec_eq_eval (n : ℕ) (m₀ m₁ : Bool) (α : Bool) :
    realExec (honestAdversary Bool n α) m₀ m₁ = (otmProtocol Bool).eval n m₀ m₁ α := by
  rw [realExec_eq, otmProtocol_eval]
  congr 1; funext rs
  ext out
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
    ENNReal.toReal_sum fun z _ ↦ by split_ifs <;> simp [PMF.apply_ne_top],
    ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> simp]
  rw [Fintype.sum_prod_type]
  have hinner (qs : Fin 1 → Bool × (Fin n → Bool)) :
      ∑ o : Option Bool,
        (if out = o then
          (trajPMF (honestAdversary Bool n α) (realOracle rs.1 rs.2 m₀ m₁)
            (qracState rs.1 rs.2) (isDensityMatrix_qracState rs.1 rs.2) (qs, o)).toReal
        else 0) =
      if (qs 0).1 = α ∧ out = (if α then fuzzyLock rs.2 m₁ (qs 0).2 else fuzzyLock rs.1 m₀ (qs 0).2)
      then (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) (qs 0).2
      else 0 := by
    rw [Finset.sum_eq_single out]
    · simp only [↓reduceIte, trajPMF_apply_toReal]
      have hsub : subState (honestAdversary Bool n α) (realOracle rs.1 rs.2 m₀ m₁) 1 le_rfl qs
            (qracState rs.1 rs.2) =
          if (qs 0).1 = α then
            CFC.sqrt ((honestOTMPOVM n α).effect (qs 0).2) * qracState rs.1 rs.2 *
              (CFC.sqrt ((honestOTMPOVM n α).effect (qs 0).2))ᴴ
          else 0 := by
        rw [subState_succ, subState_zero]
        simp only [honestAdversary, QuantumInstrument.apply_eq_sum, Fintype.sum_unique,
          Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
        change (if (qs 0).1 = α then CFC.sqrt ((honestOTMPOVM n α).effect (qs 0).2) else 0) *
            qracState rs.1 rs.2 *
            (if (qs 0).1 = α then CFC.sqrt ((honestOTMPOVM n α).effect (qs 0).2) else 0)ᴴ = _
        split_ifs <;> simp
      have hsel : (transcript (realOracle rs.1 rs.2 m₀ m₁) qs 0).2.2 =
          if (qs 0).1 then fuzzyLock rs.2 m₁ (qs 0).2 else fuzzyLock rs.1 m₀ (qs 0).2 := by
        rw [transcript_apply, realOracle_apply]
      rw [hsub]
      simp only [POVM.densityProb, honestAdversary, hsel]
      by_cases hα : (qs 0).1 = α
      · rw [hα]
        simp only [↓reduceIte, true_and]
        by_cases ho : out = if α then fuzzyLock rs.2 m₁ (qs 0).2 else fuzzyLock rs.1 m₀ (qs 0).2
        · simp only [ho, ↓reduceIte, Matrix.one_mul]
          congr 1
          have hS : (CFC.sqrt ((honestOTMPOVM n α).effect (qs 0).2)).PosSemidef :=
            Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
          rw [Matrix.trace_mul_cycle, hS.isHermitian.eq,
            CFC.sqrt_mul_sqrt_self _ ((honestOTMPOVM n α).posSemidef (qs 0).2).nonneg]
        · simp [ho]
      · simp [hα]
    · intro o _ ho; simp [Ne.symm ho]
    · intro h; exact absurd (Finset.mem_univ out) h
  trans ∑ qs : Fin 1 → Bool × (Fin n → Bool),
      if (qs 0).1 = α ∧ out = (if α then fuzzyLock rs.2 m₁ (qs 0).2 else fuzzyLock rs.1 m₀ (qs 0).2)
      then (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) (qs 0).2
      else 0
  · refine Finset.sum_congr rfl fun qs _ ↦ ?_
    rw [← hinner qs]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    dsimp only
    by_cases ho : out = o <;> simp [ho]
  · let e1 : (Fin 1 → Bool × (Fin n → Bool)) ≃ Bool × (Fin n → Bool) :=
      Equiv.funUnique (Fin 1) (Bool × (Fin n → Bool))
    rw [← Equiv.sum_comp e1.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      have he : e1.symm (α, x) 0 = (α, x) := rfl
      rw [he]
      simp only [true_and, POVM.measureDensity_apply]
      by_cases ho : out = if α then fuzzyLock rs.2 m₁ x else fuzzyLock rs.1 m₀ x
      · have hnn := (honestOTMPOVM n α).densityProb_nonneg
          (isDensityMatrix_qracState rs.1 rs.2).posSemidef x
        simp only [ho, ↓reduceIte, ENNReal.toReal_ofReal hnn]
      · simp [ho]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have he : e1.symm (β, x) 0 = (β, x) := rfl
      rw [he]
      simp [hβ]
    · intro h; exact absurd (Finset.mem_univ α) h

/-- Joint non-vacuity witness for `otm_soundness`: `honestAdversary Bool n α` is polynomially
query-bounded (`q n = 1`) and satisfies `otm_soundness` on distinct messages `false ≠ true`. -/
theorem otm_soundness_nonvacuous (α : Bool) :
    ∃ (sim : ∀ n, OneQuerySimulator Bool (Option Bool) (SimState n 1)) (γ : ℕ → ℝ≥0),
      Cslib.Crypto.Negligible γ ∧
      ∀ n : ℕ,
        StatisticallyClose (realExec (honestAdversary Bool n α) false true)
          ((sim n).run (idealOTMOracle false true)) (γ n) := by
  obtain ⟨sim, γ, hγ, hclose⟩ :=
    otm_soundness (q := fun _ ↦ 1) (Cslib.PolynomiallyBounded.const 1)
      (fun n ↦ honestAdversary Bool n α)
  exact ⟨sim, γ, hγ, fun n ↦ hclose false true n⟩

end Papers.arxiv_2501_04168
