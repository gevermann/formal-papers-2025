module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Papers.arxiv_2509_16872.CyclePetrie

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Associated Motzkin Path and the Red--Blue Rule for Cycle Petrie Matrices

Constructs the Motzkin path (`cyclePetrieMotzkinPath`) associated to an `(m + 2) × (m + 1)` cycle
Petrie matrix and proves the red--blue prefix characterization (`IsRedBlue`,
`isRedBlue_cyclePetrieMotzkinPath`).

## Main declarations

* `cyclePetrieMotzkinPath`, `cyclePetrieMotzkinPath_height`, `cyclePetrieMotzkinPath_step`.
* `levelPrefixCount`, `IsRedBlue`, `instDecidableIsRedBlue`, `isRedBlue_cyclePetrieMotzkinPath`.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):
* `\label{lemma:MotzkinChar}` (§6.1): `cyclePetrieMotzkinPath`, `IsRedBlue`,
  `isRedBlue_cyclePetrieMotzkinPath`.

## Formalization notes

* `sec:proofMotzkin` (§6.1, `L1907`): for `(m + 2) × (m + 1)` cycle Petrie matrices (e.g., the
  `12 × 11` matrix in `fig:CyclePetrie`), the `m + 1` columns determine `m` transitions, so
  `cyclePetrieMotzkinPath` has length `m` (`n - 2` rather than `n - 1`).
-/

public section

namespace Papers.arxiv_2509_16872

open Finset

section MotzkinRedBlue
/-! ### Associated Motzkin Path, Red--Blue Rule, and Lattice-Point Parity Balance -/

open Combinatorics

private def motzkinPathOfProfile :
    ∀ (p j l : ℕ) (h : Fin (p + 1) → ℕ), h 0 = j → h (Fin.last p) = l →
      (∀ t : Fin p, h t.succ = h t.castSucc + 1 ∨ h t.succ = h t.castSucc ∨
        h t.castSucc = h t.succ + 1) →
      MotzkinPath p j l
  | 0, j, l, h, h0, hl, _ => by
    have hjl : j = l := h0.symm.trans hl
    subst hjl; exact MotzkinPath.nil j
  | p + 1, j, l, h, h0, hl, hstep =>
    let s : MotzkinStep :=
      if h (Fin.succ 0) = h 0 + 1 then .up
      else if h (Fin.succ 0) = h 0 then .level else .down
    have hs : s.nextHeight? j = some (h (Fin.succ 0)) := by
      have h10 := hstep 0; dsimp only [s]; rw [← h0]
      change h (Fin.succ 0) = h 0 + 1 ∨ h (Fin.succ 0) = h 0 ∨ h 0 = h (Fin.succ 0) + 1 at h10
      split_ifs with ha hb
      · rw [MotzkinStep.nextHeight?_up, ha]
      · rw [MotzkinStep.nextHeight?_level, hb]
      · rcases h10 with h10 | h10 | h10
        · exact (ha h10).elim
        · exact (hb h10).elim
        · rw [h10, MotzkinStep.nextHeight?_down_succ]
    MotzkinPath.cons s hs (motzkinPathOfProfile p (h (Fin.succ 0)) l (fun x ↦ h x.succ) rfl hl
      (fun t ↦ hstep t.succ))

private theorem height_motzkinPathOfProfile :
    ∀ (p j l : ℕ) (h : Fin (p + 1) → ℕ) (h0 : h 0 = j) (hl : h (Fin.last p) = l)
      (hstep : ∀ t : Fin p, h t.succ = h t.castSucc + 1 ∨ h t.succ = h t.castSucc ∨
        h t.castSucc = h t.succ + 1) (x : Fin (p + 1)),
      (motzkinPathOfProfile p j l h h0 hl hstep).height x = h x
  | 0, j, l, h, h0, hl, _, x => by
    rw [Fin.eq_zero x]
    have hjl : j = l := h0.symm.trans hl
    subst hjl; simp [motzkinPathOfProfile, h0]
  | p + 1, j, l, h, h0, hl, hstep, x => by
    refine Fin.cases ?_ (fun y ↦ ?_) x
    · dsimp only [motzkinPathOfProfile]; rw [MotzkinPath.height_cons_zero, h0]
    · dsimp only [motzkinPathOfProfile]; rw [MotzkinPath.height_cons_succ]
      exact height_motzkinPathOfProfile p (h (Fin.succ 0)) l (fun z ↦ h z.succ) rfl hl
        (fun t ↦ hstep t.succ) y

private theorem step_motzkinPathOfProfile :
    ∀ (p j l : ℕ) (h : Fin (p + 1) → ℕ) (h0 : h 0 = j) (hl : h (Fin.last p) = l)
      (hstep : ∀ t : Fin p, h t.succ = h t.castSucc + 1 ∨ h t.succ = h t.castSucc ∨
        h t.castSucc = h t.succ + 1) (t : Fin p),
      (motzkinPathOfProfile p j l h h0 hl hstep).step t =
        if h t.succ = h t.castSucc + 1 then .up
        else if h t.succ = h t.castSucc then .level else .down
  | 0, _, _, _, _, _, _, t => t.elim0
  | p + 1, j, l, h, h0, hl, hstep, t => by
    refine Fin.cases ?_ (fun t' ↦ ?_) t
    · dsimp only [motzkinPathOfProfile]; rw [MotzkinPath.step_cons_zero]; rfl
    · dsimp only [motzkinPathOfProfile]; rw [MotzkinPath.step_cons_succ]
      exact step_motzkinPathOfProfile p (h (Fin.succ 0)) l (fun z ↦ h z.succ) rfl hl
        (fun u ↦ hstep u.succ) t'

/-- The Motzkin path of length `m` from height `0` to `0` associated to an `(m + 2) × (m + 1)`
cycle Petrie matrix `A`, whose height at `j : Fin (m + 1)` is `colEnd A j - j - 2`. -/
def cyclePetrieMotzkinPath {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) : MotzkinPath m 0 0 :=
  motzkinPathOfProfile m 0 0 (fun j ↦ (colEnd A j : ℕ) - (j : ℕ) - 2)
    (by simp [colEnd_zero hA])
    (by
      have hlast_idx : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
          Fin.last m := Fin.ext (by simp)
      have hc := congrArg Fin.val (colEnd_last hA (Nat.succ_pos m))
      rw [hlast_idx, Fin.val_last] at hc
      simp only [hc, Fin.val_last]; omega)
    (fun t ↦ by
      have ha : (colStart A t.castSucc : ℕ) ≤ (colStart A t.succ : ℕ) :=
        colStart_mono hA (Fin.castSucc_le_succ t)
      have hb : (colEnd A t.castSucc : ℕ) ≤ (colEnd A t.succ : ℕ) :=
        colEnd_mono hA (Fin.castSucc_le_succ t)
      have hsum := colStart_add_colEnd_succ hA t
      have hbd₁ := val_add_two_le_colEnd hA t.castSucc
      have hbd₂ := val_add_two_le_colEnd hA t.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at hbd₁ hbd₂ ⊢
      omega)

/-- Height formula `(cyclePetrieMotzkinPath hA).height j = colEnd A j - j - 2`. -/
@[simp, grind =] theorem cyclePetrieMotzkinPath_height {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A) (j : Fin (m + 1)) :
    (cyclePetrieMotzkinPath hA).height j = (colEnd A j : ℕ) - (j : ℕ) - 2 :=
  height_motzkinPathOfProfile m 0 0 _ _ _ _ j

/-- Step characterization of `cyclePetrieMotzkinPath hA`. -/
theorem cyclePetrieMotzkinPath_step {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) (t : Fin m) :
    (cyclePetrieMotzkinPath hA).step t =
      if (colEnd A t.succ : ℕ) = (colEnd A t.castSucc : ℕ) + 2 then .up
      else if (colEnd A t.succ : ℕ) = (colEnd A t.castSucc : ℕ) + 1 then .level else .down := by
  rw [cyclePetrieMotzkinPath, step_motzkinPathOfProfile]
  have hbd₁ := val_add_two_le_colEnd hA t.castSucc
  have hbd₂ := val_add_two_le_colEnd hA t.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at hbd₁ hbd₂ ⊢
  by_cases h2 : (colEnd A t.succ : ℕ) = (colEnd A t.castSucc : ℕ) + 2
  · have h2' : (colEnd A t.succ : ℕ) - (t.1 + 1) - 2 = (colEnd A t.castSucc : ℕ) - t.1 - 2 + 1 := by
      omega
    rw [ite_eq_left h2, ite_eq_left h2']
  · rw [ite_eq_right h2]
    by_cases h1 : (colEnd A t.succ : ℕ) = (colEnd A t.castSucc : ℕ) + 1
    · have h1' : (colEnd A t.succ : ℕ) - (t.1 + 1) - 2 = (colEnd A t.castSucc : ℕ) - t.1 - 2 := by
        omega
      have hne : (colEnd A t.succ : ℕ) - (t.1 + 1) - 2 ≠
          (colEnd A t.castSucc : ℕ) - t.1 - 2 + 1 := by omega
      rw [ite_eq_left h1, ite_eq_right hne, ite_eq_left h1']
    · have hne1 : (colEnd A t.succ : ℕ) - (t.1 + 1) - 2 ≠
          (colEnd A t.castSucc : ℕ) - t.1 - 2 + 1 := by omega
      have hne2 : (colEnd A t.succ : ℕ) - (t.1 + 1) - 2 ≠
          (colEnd A t.castSucc : ℕ) - t.1 - 2 := by omega
      rw [ite_eq_right h1, ite_eq_right hne1, ite_eq_right hne2]

/-- Number of `.level` steps in `ω` among the first `k` steps (`t.1 < k`). -/
def levelPrefixCount {p j l : ℕ} (ω : MotzkinPath p j l) (k : ℕ) : ℕ :=
  #(univ.filter fun t : Fin p ↦ (t : ℕ) < k ∧ ω.step t = .level)

/-- Definitional expansion of `levelPrefixCount`. -/
theorem levelPrefixCount_def {p j l : ℕ} (ω : MotzkinPath p j l) (k : ℕ) :
    levelPrefixCount ω k = #(univ.filter fun t : Fin p ↦ (t : ℕ) < k ∧ ω.step t = .level) :=
  (rfl)

@[simp, grind =] theorem levelPrefixCount_zero {p j l : ℕ} (ω : MotzkinPath p j l) :
    levelPrefixCount ω 0 = 0 := by simp [levelPrefixCount_def]

private theorem card_filter_lt_succ {p : ℕ} (P : Fin p → Prop) [DecidablePred P] {k : ℕ}
    (hk : k < p) :
    #(univ.filter fun t : Fin p ↦ (t : ℕ) < k + 1 ∧ P t) =
      #(univ.filter fun t : Fin p ↦ (t : ℕ) < k ∧ P t) +
        if P ⟨k, hk⟩ then 1 else 0 := by
  let t₀ : Fin p := ⟨k, hk⟩
  let S := univ.filter fun t : Fin p ↦ (t : ℕ) < k ∧ P t
  by_cases hP : P t₀
  · have hset : (univ.filter fun t : Fin p ↦ (t : ℕ) < k + 1 ∧ P t) = insert t₀ S := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, S]
      refine ⟨fun ⟨ht, hp⟩ ↦ ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | h
        · right; exact ⟨h, hp⟩
        · left; exact Fin.ext h
      · rintro (rfl | ⟨ht, hp⟩); exacts [⟨Nat.lt_succ_self k, hP⟩, ⟨Nat.lt_succ_of_lt ht, hp⟩]
    rw [hset, card_insert_of_notMem (by simp [S, t₀]), ite_eq_left hP]
  · have hset : (univ.filter fun t : Fin p ↦ (t : ℕ) < k + 1 ∧ P t) = S := by
      ext t; simp only [mem_filter, mem_univ, true_and, S]
      refine ⟨fun ⟨ht, hp⟩ ↦ ⟨?_, hp⟩, fun ⟨ht, hp⟩ ↦ ⟨Nat.lt_succ_of_lt ht, hp⟩⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | h
      · exact h
      · exfalso; exact hP (by convert hp; exact Fin.ext h.symm)
    rw [hset, ite_eq_right hP, add_zero]

theorem levelPrefixCount_succ {p j l : ℕ} (ω : MotzkinPath p j l) {k : ℕ} (hk : k < p) :
    levelPrefixCount ω (k + 1) =
      levelPrefixCount ω k + if ω.step ⟨k, hk⟩ = .level then 1 else 0 := by
  rw [levelPrefixCount_def, levelPrefixCount_def]
  exact card_filter_lt_succ (fun t ↦ ω.step t = .level) hk

/-- The **red--blue rule** on a Motzkin path: marking step `t` blue (`Even`) if
`levelPrefixCount ω (t + 1)` is even and red (`Odd`) otherwise, in every prefix `t < i` there are
at most as many red down-steps as blue up-steps, and at most as many blue down-steps as red
up-steps. -/
def IsRedBlue {p j l : ℕ} (ω : MotzkinPath p j l) : Prop :=
  ∀ i : ℕ,
    #(univ.filter fun t : Fin p ↦
        (t : ℕ) < i ∧ ω.step t = .down ∧ Odd (levelPrefixCount ω (t.1 + 1))) ≤
      #(univ.filter fun t : Fin p ↦
        (t : ℕ) < i ∧ ω.step t = .up ∧ Even (levelPrefixCount ω (t.1 + 1))) ∧
    #(univ.filter fun t : Fin p ↦
        (t : ℕ) < i ∧ ω.step t = .down ∧ Even (levelPrefixCount ω (t.1 + 1))) ≤
      #(univ.filter fun t : Fin p ↦
        (t : ℕ) < i ∧ ω.step t = .up ∧ Odd (levelPrefixCount ω (t.1 + 1)))

/-- Unfolding characterization of `IsRedBlue`. -/
theorem isRedBlue_iff {p j l : ℕ} (ω : MotzkinPath p j l) :
    IsRedBlue ω ↔ ∀ i : ℕ,
      #(univ.filter fun t : Fin p ↦
          (t : ℕ) < i ∧ ω.step t = .down ∧ Odd (levelPrefixCount ω (t.1 + 1))) ≤
        #(univ.filter fun t : Fin p ↦
          (t : ℕ) < i ∧ ω.step t = .up ∧ Even (levelPrefixCount ω (t.1 + 1))) ∧
      #(univ.filter fun t : Fin p ↦
          (t : ℕ) < i ∧ ω.step t = .down ∧ Even (levelPrefixCount ω (t.1 + 1))) ≤
        #(univ.filter fun t : Fin p ↦
          (t : ℕ) < i ∧ ω.step t = .up ∧ Odd (levelPrefixCount ω (t.1 + 1))) :=
  Iff.rfl

/-- `IsRedBlue ω` holds iff the prefix inequalities hold for all `i ≤ p`. -/
theorem isRedBlue_iff_forall_le {p j l : ℕ} (ω : MotzkinPath p j l) :
    IsRedBlue ω ↔ ∀ i ≤ p,
      #(univ.filter fun t : Fin p ↦
          (t : ℕ) < i ∧ ω.step t = .down ∧ Odd (levelPrefixCount ω (t.1 + 1))) ≤
        #(univ.filter fun t : Fin p ↦
          (t : ℕ) < i ∧ ω.step t = .up ∧ Even (levelPrefixCount ω (t.1 + 1))) ∧
      #(univ.filter fun t : Fin p ↦
          (t : ℕ) < i ∧ ω.step t = .down ∧ Even (levelPrefixCount ω (t.1 + 1))) ≤
        #(univ.filter fun t : Fin p ↦
          (t : ℕ) < i ∧ ω.step t = .up ∧ Odd (levelPrefixCount ω (t.1 + 1))) := by
  rw [isRedBlue_iff]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  rcases le_or_gt i p with hip | hip
  · exact h i hip
  · have hcongr : ∀ P : Fin p → Prop, [DecidablePred P] →
        (univ.filter fun t : Fin p ↦ (t : ℕ) < i ∧ P t) =
          univ.filter fun t : Fin p ↦ (t : ℕ) < p ∧ P t := fun P _ ↦ by
      ext t; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ht ↦ ⟨t.isLt, ht.2⟩, fun ht ↦ ⟨lt_trans t.isLt hip, ht.2⟩⟩
    simpa only [hcongr] using h p le_rfl

/-- Decidability instance for `IsRedBlue`. -/
scoped instance instDecidableIsRedBlue {p j l : ℕ} (ω : MotzkinPath p j l) :
    Decidable (IsRedBlue ω) :=
  decidable_of_iff _ (isRedBlue_iff_forall_le ω).symm

private theorem colEnd_cyclePetrie_eq_add {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) (k : Fin (m + 1)) :
    (colEnd A k : ℕ) = 2 +
      2 * #(univ.filter fun t : Fin m ↦ (t : ℕ) < k.1 ∧ (cyclePetrieMotzkinPath hA).step t = .up) +
      levelPrefixCount (cyclePetrieMotzkinPath hA) k.1 := by
  let ω := cyclePetrieMotzkinPath hA
  have hup_sub : ∀ s : ℕ, (hs : s ≤ m) →
      (colEnd A ⟨s, by omega⟩ : ℕ) = 2 +
        2 * #(univ.filter fun t : Fin m ↦ (t : ℕ) < s ∧ ω.step t = .up) +
        levelPrefixCount ω s := by
    intro s; induction s with
    | zero => intro _; simp [colEnd_zero hA]
    | succ s ih =>
      intro hs
      have ih' := ih (by omega)
      have hst := cyclePetrieMotzkinPath_step hA ⟨s, by omega⟩
      have ha : (colStart A (⟨s, by omega⟩ : Fin m).castSucc : ℕ) ≤
          (colStart A (⟨s, by omega⟩ : Fin m).succ : ℕ) :=
        colStart_mono hA (Fin.castSucc_le_succ _)
      have hb : (colEnd A (⟨s, by omega⟩ : Fin m).castSucc : ℕ) ≤
          (colEnd A (⟨s, by omega⟩ : Fin m).succ : ℕ) :=
        colEnd_mono hA (Fin.castSucc_le_succ _)
      have hsum := colStart_add_colEnd_succ hA ⟨s, by omega⟩
      have hdiff_le : (colEnd A (⟨s, by omega⟩ : Fin m).succ : ℕ) ≤
          (colEnd A (⟨s, by omega⟩ : Fin m).castSucc : ℕ) + 2 := by omega
      have hcast : (⟨s, by omega⟩ : Fin m).castSucc = ⟨s, by omega⟩ := rfl
      have hsucc : (⟨s, by omega⟩ : Fin m).succ = ⟨s + 1, by omega⟩ := rfl
      have hup_succ := card_filter_lt_succ (fun t : Fin m ↦ ω.step t = .up) (by omega : s < m)
      have hlev := levelPrefixCount_succ ω (by omega : s < m)
      rw [hcast, hsucc] at hb hdiff_le hst
      dsimp only [ω] at hup_succ hlev ih' ⊢
      by_cases h2 : (colEnd A ⟨s + 1, by omega⟩ : ℕ) = (colEnd A ⟨s, by omega⟩ : ℕ) + 2
      · have hs_eq : (cyclePetrieMotzkinPath hA).step ⟨s, by omega⟩ = .up := by
          rw [hst, ite_eq_left h2]
        rw [hs_eq] at hup_succ hlev
        simp only [ite_true, reduceCtorEq, ite_false] at hup_succ hlev
        change (colEnd A ⟨s + 1, by omega⟩ : ℕ) = _; omega
      · by_cases h1 : (colEnd A ⟨s + 1, by omega⟩ : ℕ) = (colEnd A ⟨s, by omega⟩ : ℕ) + 1
        · have hs_eq : (cyclePetrieMotzkinPath hA).step ⟨s, by omega⟩ = .level := by
            rw [hst, ite_eq_right h2, ite_eq_left h1]
          rw [hs_eq] at hup_succ hlev
          simp only [ite_true, reduceCtorEq, ite_false] at hup_succ hlev
          change (colEnd A ⟨s + 1, by omega⟩ : ℕ) = _; omega
        · have hs_eq : (cyclePetrieMotzkinPath hA).step ⟨s, by omega⟩ = .down := by
            rw [hst, ite_eq_right h2, ite_eq_right h1]
          rw [hs_eq] at hup_succ hlev
          simp only [reduceCtorEq, ite_false] at hup_succ hlev
          change (colEnd A ⟨s + 1, by omega⟩ : ℕ) = _; omega
  simpa [Fin.eta] using hup_sub k.1 (Nat.lt_succ_iff.mp k.isLt)

private theorem card_filter_step_of_parity {p j l : ℕ} (ω : MotzkinPath p j l) (k : ℕ)
    (hk : k ≤ p) :
    #(univ.filter fun t : Fin p ↦ (t : ℕ) < k ∧ Even (levelPrefixCount ω (t.1 + 1))) =
      #(univ.filter fun t : Fin p ↦
          (t : ℕ) < k ∧ ω.step t = .up ∧ Even (levelPrefixCount ω (t.1 + 1))) +
      #(univ.filter fun t : Fin p ↦
          (t : ℕ) < k ∧ ω.step t = .down ∧ Even (levelPrefixCount ω (t.1 + 1))) +
      (levelPrefixCount ω k) / 2 ∧
    #(univ.filter fun t : Fin p ↦ (t : ℕ) < k ∧ Odd (levelPrefixCount ω (t.1 + 1))) =
      #(univ.filter fun t : Fin p ↦
          (t : ℕ) < k ∧ ω.step t = .up ∧ Odd (levelPrefixCount ω (t.1 + 1))) +
      #(univ.filter fun t : Fin p ↦
          (t : ℕ) < k ∧ ω.step t = .down ∧ Odd (levelPrefixCount ω (t.1 + 1))) +
      (levelPrefixCount ω k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkp : k < p := hk
    obtain ⟨ihE, ihO⟩ := ih hkp.le
    rw [card_filter_lt_succ _ hkp, card_filter_lt_succ _ hkp, card_filter_lt_succ _ hkp,
      card_filter_lt_succ _ hkp, card_filter_lt_succ _ hkp, card_filter_lt_succ _ hkp,
      levelPrefixCount_succ ω hkp, ihE, ihO]
    cases hs : ω.step ⟨k, hkp⟩
    · simp only [reduceCtorEq, false_and, true_and, ite_false, add_zero]
      rcases Nat.even_or_odd (levelPrefixCount ω k) with hpar | hpar
      · have hnot : ¬ Odd (levelPrefixCount ω k) := Nat.not_odd_iff_even.mpr hpar
        simp only [hpar, hnot, ite_true, ite_false]; constructor <;> omega
      · have hnot : ¬ Even (levelPrefixCount ω k) := Nat.not_even_iff_odd.mpr hpar
        simp only [hpar, hnot, ite_true, ite_false]; constructor <;> omega
    · simp only [reduceCtorEq, false_and, ite_false, ite_true, add_zero]
      rcases Nat.even_or_odd (levelPrefixCount ω k) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hodd : Odd (levelPrefixCount ω k + 1) := ⟨r, by omega⟩
        have hnot : ¬ Even (levelPrefixCount ω k + 1) := Nat.not_even_iff_odd.mpr hodd
        simp only [hodd, hnot, ite_true, ite_false]
        rw [hr]; constructor <;> omega
      · have hev : Even (levelPrefixCount ω k + 1) := ⟨r + 1, by omega⟩
        have hnot : ¬ Odd (levelPrefixCount ω k + 1) := Nat.not_odd_iff_even.mpr hev
        simp only [hev, hnot, ite_true, ite_false]
        rw [hr]; constructor <;> omega
    · simp only [reduceCtorEq, false_and, true_and, ite_false, add_zero]
      rcases Nat.even_or_odd (levelPrefixCount ω k) with hpar | hpar
      · have hnot : ¬ Odd (levelPrefixCount ω k) := Nat.not_odd_iff_even.mpr hpar
        simp only [hpar, hnot, ite_true, ite_false]; constructor <;> omega
      · have hnot : ¬ Even (levelPrefixCount ω k) := Nat.not_even_iff_odd.mpr hpar
        simp only [hpar, hnot, ite_true, ite_false]; constructor <;> omega

/-- **Lemma (`lemma:MotzkinChar`)**: the Motzkin path associated to any cycle Petrie matrix
satisfies the red--blue rule `IsRedBlue`. -/
theorem isRedBlue_cyclePetrieMotzkinPath {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) : IsRedBlue (cyclePetrieMotzkinPath hA) := by
  classical
  let ω := cyclePetrieMotzkinPath hA
  have hcol_par : ∀ t : Fin m,
      ((colStart A t.succ : ℕ) % 2 = (levelPrefixCount ω (t.1 + 1)) % 2) ∧
      ((colEnd A t.succ : ℕ) % 2 = (levelPrefixCount ω (t.1 + 1)) % 2) := by
    intro t
    have hend := colEnd_cyclePetrie_eq_add hA t.succ
    have hev := even_colEnd_sub_colStart hA t.succ
    have hle : (colStart A t.succ : ℕ) ≤ (colEnd A t.succ : ℕ) := colStart_le_colEnd A t.succ
    have hlt_b : (colEnd A t.succ : ℕ) = 2 +
        2 * #(univ.filter fun u : Fin m ↦ (u : ℕ) < t.1 + 1 ∧ ω.step u = .up) +
        levelPrefixCount ω (t.1 + 1) := by
      simpa [Fin.val_succ] using hend
    obtain ⟨r, hr⟩ := hev; omega
  have hbound_even : ∀ k : Fin (m + 1), Even (levelPrefixCount ω k.1) →
      1 + #(univ.filter fun t : Fin m ↦
            (t : ℕ) < k.1 ∧ Even (levelPrefixCount ω (t.1 + 1))) ≤ (colEnd A k : ℕ) / 2 := by
    intro k hk_ev
    let E : Finset (Fin (m + 1)) :=
      insert 0 ((univ.filter fun t : Fin m ↦
        (t : ℕ) < k.1 ∧ Even (levelPrefixCount ω (t.1 + 1))).image Fin.succ)
    have hEcard : E.card = 1 +
        #(univ.filter fun t : Fin m ↦ (t : ℕ) < k.1 ∧ Even (levelPrefixCount ω (t.1 + 1))) := by
      rw [card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
        card_image_of_injective _ (Fin.succ_injective m), add_comm]
    let B := (colEnd A k : ℕ) / 2
    let φ : (Fin (m + 2) → ℚ) →ₗ[ℚ] (Fin B → ℚ) :=
      { toFun := fun v r ↦ v ⟨2 * r.1, by
          have : 2 * r.1 < (colEnd A k : ℕ) := by omega
          exact lt_of_lt_of_le this (Nat.lt_succ_iff.mp (colEnd A k).isLt)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let colVec (j : Fin (m + 1)) : Fin (m + 2) → ℚ := fun i ↦ (A i j : ℚ)
    have hli : LinearIndependent ℚ (fun j : E ↦ colVec j.1) :=
      (linearIndependent_cols_of_isCyclePetrieMatrix hA).comp _ Subtype.val_injective
    have hend_even : Even (colEnd A k : ℕ) := by
      have hk_eq := colEnd_cyclePetrie_eq_add hA k
      obtain ⟨r, hr⟩ := hk_ev; rw [hk_eq, hr]
      exact ⟨1 + #(univ.filter fun t : Fin m ↦
        (t : ℕ) < k.1 ∧ (cyclePetrieMotzkinPath hA).step t = .up) + r, by omega⟩
    have hE_prop : ∀ j ∈ E,
        (∀ i : Fin (m + 2), (colEnd A k : ℕ) ≤ i.1 → colVec j i = 0) ∧
        (∀ r : ℕ, (hr : 2 * r + 1 < (colEnd A k : ℕ)) →
          colVec j ⟨2 * r, by have := (colEnd A k).isLt; omega⟩ =
            colVec j ⟨2 * r + 1, by have := (colEnd A k).isLt; omega⟩) := by
      intro j hj
      have hj_le : j ≤ k := by
        rcases mem_insert.mp hj with rfl | hj'
        · exact Fin.zero_le k
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp hj'
          exact (mem_filter.mp ht).2.1
      have hj_ev : Even (colStart A j : ℕ) ∧ Even (colEnd A j : ℕ) := by
        rcases mem_insert.mp hj with rfl | hj'
        · have h0s : (colStart A 0 : ℕ) = 0 := by
            simpa using congrArg Fin.val (colStart_zero hA (Nat.succ_pos m))
          have h0e : (colEnd A 0 : ℕ) = 2 := colEnd_zero hA
          exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩⟩
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp hj'
          have hpar := (mem_filter.mp ht).2.2
          obtain ⟨h1, h2⟩ := hcol_par t
          simp only [Nat.even_iff] at hpar ⊢; omega
      have hcol_j := col_eq_intervalVec hA j
      have hle_j := colStart_le_colEnd A j
      have hbj : colEnd A j ≤ colEnd A k := colEnd_mono hA hj_le
      refine ⟨fun i hi ↦ ?_, fun r hr ↦ ?_⟩
      · have hAi := congrFun hcol_j i; dsimp [colVec]; rw [hAi, intervalVec_of_le hle_j]
        have hlt : ¬ i.1 < (colEnd A j : ℕ) := by
          have : (colEnd A j : ℕ) ≤ (colEnd A k : ℕ) := hbj; omega
        simp [hlt]
      · have hAi0 := congrFun hcol_j ⟨2 * r, by have := (colEnd A k).isLt; omega⟩
        have hAi1 := congrFun hcol_j ⟨2 * r + 1, by have := (colEnd A k).isLt; omega⟩
        dsimp [colVec]; rw [hAi0, hAi1, intervalVec_of_le hle_j, intervalVec_of_le hle_j]
        obtain ⟨s₁, hs₁⟩ := hj_ev.1; obtain ⟨s₂, hs₂⟩ := hj_ev.2
        have hiff : (2 * s₁ ≤ 2 * r ∧ 2 * r < 2 * s₂) ↔
            (2 * s₁ ≤ 2 * r + 1 ∧ 2 * r + 1 < 2 * s₂) := by omega
        simp only [hs₁, hs₂, ← two_mul, hiff]
    have hinj : LinearIndependent ℚ (fun j : E ↦ φ (colVec j.1)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hv0 : ∑ x : E, c x • colVec x.1 = 0 := by
        ext i
        have hi0 : ∀ y ∈ E, ∀ i', (colEnd A k : ℕ) ≤ i'.1 → colVec y i' = 0 :=
          fun y hy i' hi' ↦ (hE_prop y hy).1 i' hi'
        have hieq : ∀ y ∈ E, ∀ r (hr : 2 * r + 1 < (colEnd A k : ℕ)),
            colVec y ⟨2 * r, by have := (colEnd A k).isLt; omega⟩ =
              colVec y ⟨2 * r + 1, by have := (colEnd A k).isLt; omega⟩ :=
          fun y hy r hr ↦ (hE_prop y hy).2 r hr
        by_cases hbd : (colEnd A k : ℕ) ≤ i.1
        · simp [Finset.sum_apply, hi0 _ _ i hbd]
        · obtain ⟨q, hq⟩ := hend_even
          have hφ := congrFun hc ⟨i.1 / 2, by dsimp [B]; omega⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk, φ] at hφ
          have hr_lt : 2 * (i.1 / 2) + 1 < (colEnd A k : ℕ) := by omega
          have hsum_eq : ∑ x : E, c x * colVec x.1 i =
              ∑ x : E, c x * colVec x.1 ⟨2 * (i.1 / 2), by have := (colEnd A k).isLt; omega⟩ := by
            refine sum_congr rfl fun x _ ↦ ?_
            rcases Nat.even_or_odd i.1 with ⟨r, hr⟩ | ⟨r, hr⟩
            · have hi_eq : i = ⟨2 * (i.1 / 2), by have := (colEnd A k).isLt; omega⟩ :=
                Fin.ext (by simp; omega)
              conv_lhs => rw [hi_eq]
            · have hx := hieq x.1 x.2 (i.1 / 2) hr_lt
              have hi_eq : i = ⟨2 * (i.1 / 2) + 1, by have := (colEnd A k).isLt; omega⟩ :=
                Fin.ext (by simp; omega)
              conv_lhs => rw [hi_eq]
              rw [← hx]
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          exact hsum_eq.trans hφ
      exact (Fintype.linearIndependent_iff.mp hli) c hv0 j
    have hcard := LinearIndependent.fintype_card_le_finrank hinj
    rw [Module.finrank_fin_fun, Fintype.card_coe, hEcard] at hcard
    exact hcard
  have hbound_odd : ∀ k : Fin (m + 1), Odd (levelPrefixCount ω k.1) →
      #(univ.filter fun t : Fin m ↦
          (t : ℕ) < k.1 ∧ Odd (levelPrefixCount ω (t.1 + 1))) ≤ ((colEnd A k : ℕ) - 1) / 2 := by
    intro k hk_odd
    let O : Finset (Fin (m + 1)) :=
      (univ.filter fun t : Fin m ↦
        (t : ℕ) < k.1 ∧ Odd (levelPrefixCount ω (t.1 + 1))).image Fin.succ
    have hOcard : O.card =
        #(univ.filter fun t : Fin m ↦ (t : ℕ) < k.1 ∧ Odd (levelPrefixCount ω (t.1 + 1))) :=
      card_image_of_injective _ (Fin.succ_injective m)
    let B := ((colEnd A k : ℕ) - 1) / 2
    let φ : (Fin (m + 2) → ℚ) →ₗ[ℚ] (Fin B → ℚ) :=
      { toFun := fun v r ↦ v ⟨2 * r.1 + 1, by
          have : 2 * r.1 + 1 < (colEnd A k : ℕ) := by omega
          exact lt_of_lt_of_le this (Nat.lt_succ_iff.mp (colEnd A k).isLt)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let colVec (j : Fin (m + 1)) : Fin (m + 2) → ℚ := fun i ↦ (A i j : ℚ)
    have hli : LinearIndependent ℚ (fun j : O ↦ colVec j.1) :=
      (linearIndependent_cols_of_isCyclePetrieMatrix hA).comp _ Subtype.val_injective
    have hend_odd : Odd (colEnd A k : ℕ) := by
      have hk_eq := colEnd_cyclePetrie_eq_add hA k
      obtain ⟨r, hr⟩ := hk_odd; rw [hk_eq, hr]
      exact ⟨1 + #(univ.filter fun t : Fin m ↦
        (t : ℕ) < k.1 ∧ (cyclePetrieMotzkinPath hA).step t = .up) + r, by omega⟩
    have hO_prop : ∀ j ∈ O,
        colVec j 0 = 0 ∧
        (∀ i : Fin (m + 2), (colEnd A k : ℕ) ≤ i.1 → colVec j i = 0) ∧
        (∀ r : ℕ, (hr : 2 * r + 2 < (colEnd A k : ℕ)) →
          colVec j ⟨2 * r + 1, by have := (colEnd A k).isLt; omega⟩ =
            colVec j ⟨2 * r + 2, by have := (colEnd A k).isLt; omega⟩) := by
      intro j hj
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
      have hj_le : t.succ ≤ k := (mem_filter.mp ht).2.1
      have hpar := (mem_filter.mp ht).2.2
      obtain ⟨h1, h2⟩ := hcol_par t
      have hj_odd : Odd (colStart A t.succ : ℕ) ∧ Odd (colEnd A t.succ : ℕ) := by
        simp only [Nat.odd_iff] at hpar ⊢; omega
      have hcol_j := col_eq_intervalVec hA t.succ
      have hle_j := colStart_le_colEnd A t.succ
      have hbj : colEnd A t.succ ≤ colEnd A k := colEnd_mono hA hj_le
      obtain ⟨s₁, hs₁⟩ := hj_odd.1; obtain ⟨s₂, hs₂⟩ := hj_odd.2
      refine ⟨?_, fun i hi ↦ ?_, fun r hr ↦ ?_⟩
      · have hA0 := congrFun hcol_j 0; dsimp [colVec]; rw [hA0, intervalVec_of_le hle_j]
        simp [hs₁]
      · have hAi := congrFun hcol_j i; dsimp [colVec]; rw [hAi, intervalVec_of_le hle_j]
        have hlt : ¬ i.1 < (colEnd A t.succ : ℕ) := by
          have : (colEnd A t.succ : ℕ) ≤ (colEnd A k : ℕ) := hbj; omega
        simp [hlt]
      · have hAi1 := congrFun hcol_j ⟨2 * r + 1, by have := (colEnd A k).isLt; omega⟩
        have hAi2 := congrFun hcol_j ⟨2 * r + 2, by have := (colEnd A k).isLt; omega⟩
        dsimp [colVec]; rw [hAi1, hAi2, intervalVec_of_le hle_j, intervalVec_of_le hle_j]
        have hiff : (2 * s₁ + 1 ≤ 2 * r + 1 ∧ 2 * r + 1 < 2 * s₂ + 1) ↔
            (2 * s₁ + 1 ≤ 2 * r + 2 ∧ 2 * r + 2 < 2 * s₂ + 1) := by omega
        simp only [hs₁, hs₂, hiff]
    have hinj : LinearIndependent ℚ (fun j : O ↦ φ (colVec j.1)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hv0 : ∑ x : O, c x • colVec x.1 = 0 := by
        ext i
        by_cases hi0 : i = 0
        · subst hi0; simp [Finset.sum_apply, (hO_prop _ _).1]
        · by_cases hbd : (colEnd A k : ℕ) ≤ i.1
          · simp [Finset.sum_apply, (hO_prop _ _).2.1 i hbd]
          · obtain ⟨q, hq⟩ := hend_odd
            have hipos : 0 < i.1 := Fin.pos_of_ne_zero hi0
            have hφ := congrFun hc ⟨(i.1 - 1) / 2, by dsimp [B]; omega⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk, φ] at hφ
            have hr_lt : 2 * ((i.1 - 1) / 2) + 2 < (colEnd A k : ℕ) := by omega
            have hsum_eq : ∑ x : O, c x * colVec x.1 i =
                ∑ x : O, c x * colVec x.1
                  ⟨2 * ((i.1 - 1) / 2) + 1, by have := (colEnd A k).isLt; omega⟩ := by
              refine sum_congr rfl fun x _ ↦ ?_
              rcases Nat.even_or_odd (i.1 - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
              · have hi_eq : i =
                    ⟨2 * ((i.1 - 1) / 2) + 1, by have := (colEnd A k).isLt; omega⟩ :=
                  Fin.ext (by simp; omega)
                conv_lhs => rw [hi_eq]
              · have hx := (hO_prop x.1 x.2).2.2 ((i.1 - 1) / 2) hr_lt
                have hi_eq : i =
                    ⟨2 * ((i.1 - 1) / 2) + 2, by have := (colEnd A k).isLt; omega⟩ :=
                  Fin.ext (by simp; omega)
                conv_lhs => rw [hi_eq]
                rw [← hx]
            rw [Finset.sum_apply]
            simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            exact hsum_eq.trans hφ
      exact (Fintype.linearIndependent_iff.mp hli) c hv0 j
    have hcard := LinearIndependent.fintype_card_le_finrank hinj
    rw [Module.finrank_fin_fun, Fintype.card_coe, hOcard] at hcard
    exact hcard
  change IsRedBlue ω
  rw [isRedBlue_iff_forall_le]
  intro i hi
  induction i with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hi)
    have hsplit_up :
        #(univ.filter fun u : Fin m ↦ (u : ℕ) < k + 1 ∧ ω.step u = .up) =
          #(univ.filter fun u : Fin m ↦
              (u : ℕ) < k + 1 ∧ ω.step u = .up ∧ Even (levelPrefixCount ω (u.1 + 1))) +
          #(univ.filter fun u : Fin m ↦
              (u : ℕ) < k + 1 ∧ ω.step u = .up ∧ Odd (levelPrefixCount ω (u.1 + 1))) := by
      have hdisj : Disjoint
          (univ.filter fun u : Fin m ↦
            (u : ℕ) < k + 1 ∧ ω.step u = .up ∧ Even (levelPrefixCount ω (u.1 + 1)))
          (univ.filter fun u : Fin m ↦
            (u : ℕ) < k + 1 ∧ ω.step u = .up ∧ Odd (levelPrefixCount ω (u.1 + 1))) := by
        rw [disjoint_filter]; intro u _ ⟨_, _, he⟩ ⟨_, _, ho⟩
        exact Nat.not_odd_iff_even.mpr he ho
      rw [← card_union_of_disjoint hdisj]; congr 1; ext u
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro ⟨hu, hs'⟩
        rcases Nat.even_or_odd (levelPrefixCount ω (u.1 + 1)) with he | ho
        · exact Or.inl ⟨hu, hs', he⟩
        · exact Or.inr ⟨hu, hs', ho⟩
      · rintro (⟨hu, hs', _⟩ | ⟨hu, hs', _⟩) <;> exact ⟨hu, hs'⟩
    have hk_succ_lt : k + 1 < m + 1 := Nat.succ_lt_succ hi
    have hstep_b : (colEnd A ⟨k + 1, hk_succ_lt⟩ : ℕ) =
        2 + 2 * #(univ.filter fun u : Fin m ↦ (u : ℕ) < k + 1 ∧ ω.step u = .up) +
          levelPrefixCount ω (k + 1) := colEnd_cyclePetrie_eq_add hA ⟨k + 1, hk_succ_lt⟩
    obtain ⟨hE_card, hO_card⟩ := card_filter_step_of_parity ω (k + 1) hi
    cases hs : ω.step ⟨k, hi⟩ with
    | up =>
      rw [card_filter_lt_succ _ hi, card_filter_lt_succ _ hi,
        card_filter_lt_succ _ hi, card_filter_lt_succ _ hi]
      simp only [hs, reduceCtorEq, false_and, ite_false, add_zero]
      exact ⟨le_trans ih1 (Nat.le_add_right _ _), le_trans ih2 (Nat.le_add_right _ _)⟩
    | level =>
      rw [card_filter_lt_succ _ hi, card_filter_lt_succ _ hi,
        card_filter_lt_succ _ hi, card_filter_lt_succ _ hi]
      simp only [hs, reduceCtorEq, false_and, ite_false, add_zero]
      exact ⟨ih1, ih2⟩
    | down =>
      rcases Nat.even_or_odd (levelPrefixCount ω (k + 1)) with hpar | hpar
      · have hnot : ¬ Odd (levelPrefixCount ω (k + 1)) := Nat.not_odd_iff_even.mpr hpar
        have hbd :
            1 + #(univ.filter fun u : Fin m ↦
                (u : ℕ) < k + 1 ∧ Even (levelPrefixCount ω (u.1 + 1))) ≤
              (colEnd A ⟨k + 1, hk_succ_lt⟩ : ℕ) / 2 :=
          hbound_even ⟨k + 1, hk_succ_lt⟩ hpar
        have hup_b : (colEnd A ⟨k + 1, hk_succ_lt⟩ : ℕ) / 2 =
            1 + #(univ.filter fun u : Fin m ↦
                  (u : ℕ) < k + 1 ∧ ω.step u = .up ∧ Even (levelPrefixCount ω (u.1 + 1))) +
              #(univ.filter fun u : Fin m ↦
                  (u : ℕ) < k + 1 ∧ ω.step u = .up ∧ Odd (levelPrefixCount ω (u.1 + 1))) +
              (levelPrefixCount ω (k + 1)) / 2 := by
          obtain ⟨r, hr⟩ := hpar; rw [hstep_b, hsplit_up, hr]; omega
        rw [hE_card, hup_b] at hbd
        refine ⟨?_, by omega⟩
        rw [card_filter_lt_succ _ hi, card_filter_lt_succ _ hi]
        simp only [hs, reduceCtorEq, false_and, true_and, hnot, ite_false, add_zero]
        exact ih1
      · have hnot : ¬ Even (levelPrefixCount ω (k + 1)) := Nat.not_even_iff_odd.mpr hpar
        have hbd :
            #(univ.filter fun u : Fin m ↦
                (u : ℕ) < k + 1 ∧ Odd (levelPrefixCount ω (u.1 + 1))) ≤
              ((colEnd A ⟨k + 1, hk_succ_lt⟩ : ℕ) - 1) / 2 :=
          hbound_odd ⟨k + 1, hk_succ_lt⟩ hpar
        have hup_b : ((colEnd A ⟨k + 1, hk_succ_lt⟩ : ℕ) - 1) / 2 =
            #(univ.filter fun u : Fin m ↦
                (u : ℕ) < k + 1 ∧ ω.step u = .up ∧ Even (levelPrefixCount ω (u.1 + 1))) +
              #(univ.filter fun u : Fin m ↦
                  (u : ℕ) < k + 1 ∧ ω.step u = .up ∧ Odd (levelPrefixCount ω (u.1 + 1))) +
              (levelPrefixCount ω (k + 1) + 1) / 2 := by
          obtain ⟨r, hr⟩ := hpar; rw [hstep_b, hsplit_up, hr]; omega
        rw [hO_card, hup_b] at hbd
        refine ⟨by omega, ?_⟩
        rw [card_filter_lt_succ _ hi, card_filter_lt_succ _ hi]
        simp only [hs, reduceCtorEq, false_and, true_and, hnot, ite_false, add_zero]
        exact ih2

end MotzkinRedBlue

end Papers.arxiv_2509_16872
