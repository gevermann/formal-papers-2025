module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "On Robust Popular Matchings
   with Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties", arXiv:2510.25209,
   https://arxiv.org/abs/2510.25209. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25209.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Section 4: Robust Popular Matchings in the One-Sided Model

Formalization of Section 4 (`sec:one-sd`, `main.tex:201-304`) of Koustav De (`arXiv:2510.25209`):

- **Theorem `thm:one-sd-chrc`** (`main.tex:249-256`, Abraham–Irving–Kavitha–Mehlhorn):
  `oneSided_popular_iff`, proved unconditionally under standard Lean axioms.
- **Section 4.1 perturbation cases** (`main.tex:264-277`):
  - Case (1a) (`case1a_iff`), the positive branch of Case (2a) (`case2a_eq_rJob`), and
    Case (2b) (`case2b`) are proved as stated.
  - Literal Case (1b) (`main.tex:269`) is refuted on a 3×3 instance (`case1b_counterexample`)
    and repaired by requiring non-`f`-job preservation for other applicants (`case1b_repaired`).
  - The negative conclusion of Case (2a) (`main.tex:275`) and Algorithm 1 (`algo:rob-mat-1-tie`)
    are refuted on a 2×3 instance (`case2a_ne_counterexample`).
- **Section 4.2 exact reduced-graph characterization** (`exists_robustPopular_oneSided_iff`):
  reduces `\RPMOneSd` (for any pair of instances, including single-agent perturbations) to two
  bipartite saturation checks via `exists_matching_saturating_both`. The polynomial-time Turing
  machine certificate (`Cslib.Complexity.P`) is proved in `Complexity.lean`.
-/

public section

namespace Papers.arxiv_2510_25209

open Cslib.Algorithms.Lean.MaxFlow
open Finset

namespace OneSidedInstance

variable {A B : Type*}

/-! ### 1. First-Choice (`f`-jobs) and Best Non-`f`-Jobs (`r`-jobs) -/

/-- The best-ranked job for applicant `a` inside a subset `S ⊆ B` of jobs, or `none` if `a`
has no neighbor in `S`. -/
noncomputable def bestIn (I : OneSidedInstance A B) (S : Finset B) (a : A) : Option B := by
  classical
  let N := S.filter fun b => I.adj (a, b) = true
  exact if h : N.Nonempty then
    some (finset_exists_min_image N (I.rankA a) h).choose
  else none

/-- Characterization of `I.bestIn S a = some b`. -/
theorem bestIn_eq_some_iff {I : OneSidedInstance A B} {S : Finset B} {a : A} {b : B} :
    I.bestIn S a = some b ↔
      b ∈ S ∧ I.adj (a, b) = true ∧
        ∀ b' ∈ S, I.adj (a, b') = true → I.rankA a b ≤ I.rankA a b' := by
  classical
  unfold bestIn
  dsimp only
  split_ifs with hne
  · set b₀ := (finset_exists_min_image _ (I.rankA a) hne).choose
    have hb₀ : b₀ ∈ S.filter (fun x => I.adj (a, x) = true) ∧
        ∀ x ∈ S.filter (fun x => I.adj (a, x) = true), I.rankA a b₀ ≤ I.rankA a x :=
      (finset_exists_min_image _ (I.rankA a) hne).choose_spec
    have hb₀mem := Finset.mem_filter.mp hb₀.1
    constructor
    · intro heq
      obtain rfl : b₀ = b := Option.some.inj heq
      exact ⟨hb₀mem.1, hb₀mem.2, fun b' hb' hadj => hb₀.2 b' (Finset.mem_filter.mpr ⟨hb', hadj⟩)⟩
    · rintro ⟨hbS, hbadj, hmin⟩
      have hle1 : I.rankA a b₀ ≤ I.rankA a b := hb₀.2 b (Finset.mem_filter.mpr ⟨hbS, hbadj⟩)
      have hle2 : I.rankA a b ≤ I.rankA a b₀ := hmin b₀ hb₀mem.1 hb₀mem.2
      exact congrArg some (I.strictA a b₀ b hb₀mem.2 hbadj (le_antisymm hle1 hle2))
  · constructor
    · intro h; cases h
    · rintro ⟨hbS, hbadj, -⟩
      exact absurd ⟨b, Finset.mem_filter.mpr ⟨hbS, hbadj⟩⟩ hne

/-- Characterization of `I.bestIn S a = none`. -/
theorem bestIn_eq_none_iff {I : OneSidedInstance A B} {S : Finset B} {a : A} :
    I.bestIn S a = none ↔ ∀ b ∈ S, I.adj (a, b) = false := by
  classical
  unfold bestIn
  dsimp only
  split_ifs with hne
  · simp only [false_iff, not_forall]
    obtain ⟨b, hb⟩ := hne
    have hbf := Finset.mem_filter.mp hb
    exact ⟨b, hbf.1, by simp [hbf.2]⟩
  · simp only [true_iff]
    intro b hbS
    cases h : I.adj (a, b)
    · rfl
    · exact absurd ⟨b, Finset.mem_filter.mpr ⟨hbS, h⟩⟩ hne

/-- Applicant `a`'s most preferred job `f^I_a` (`main.tex:245`), or `none` if `a` is isolated. -/
noncomputable def fJob [Fintype B] (I : OneSidedInstance A B) (a : A) : Option B :=
  I.bestIn Finset.univ a

/-- Characterization of `I.fJob a = some b`. -/
theorem fJob_eq_some_iff [Fintype B] {I : OneSidedInstance A B} {a : A} {b : B} :
    I.fJob a = some b ↔ I.adj (a, b) = true ∧ ∀ b', I.adj (a, b') = true →
      I.rankA a b ≤ I.rankA a b' := by
  simp [fJob, bestIn_eq_some_iff]

/-- Characterization of `I.fJob a = none`. -/
theorem fJob_eq_none_iff [Fintype B] {I : OneSidedInstance A B} {a : A} :
    I.fJob a = none ↔ ∀ b, I.adj (a, b) = false := by
  simp [fJob, bestIn_eq_none_iff]

/-- The set `F^I = {f^I_a : a ∈ A}` of `f`-jobs (`main.tex:245`). -/
noncomputable def fJobs [Fintype A] [Fintype B] (I : OneSidedInstance A B) : Finset B := by
  classical exact Finset.univ.filter fun b : B => ∃ a : A, I.fJob a = some b

/-- Membership in `I.fJobs`. -/
theorem mem_fJobs_iff [Fintype A] [Fintype B] {I : OneSidedInstance A B} {b : B} :
    b ∈ I.fJobs ↔ ∃ a : A, I.fJob a = some b := by
  classical simp [fJobs]

/-- Applicant `a`'s most preferred non-`f`-job `r^I_a` (`main.tex:245`), with `none` representing
`∞` (when all of `a`'s neighbors belong to `F^I`). -/
noncomputable def rJob [Fintype A] [Fintype B] (I : OneSidedInstance A B) (a : A) : Option B := by
  classical exact I.bestIn (Finset.univ \ I.fJobs) a

/-- Characterization of `I.rJob a = some b`. -/
theorem rJob_eq_some_iff [Fintype A] [Fintype B] {I : OneSidedInstance A B} {a : A} {b : B} :
    I.rJob a = some b ↔
      I.adj (a, b) = true ∧ b ∉ I.fJobs ∧
        ∀ b', I.adj (a, b') = true → b' ∉ I.fJobs → I.rankA a b ≤ I.rankA a b' := by
  classical
  simp only [rJob, bestIn_eq_some_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- Characterization of `I.rJob a = none` (`r^I_a = ∞`). -/
theorem rJob_eq_none_iff [Fintype A] [Fintype B] {I : OneSidedInstance A B} {a : A} :
    I.rJob a = none ↔ ∀ b, I.adj (a, b) = true → b ∈ I.fJobs := by
  classical
  simp only [rJob, bestIn_eq_none_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro h b hbadj
    by_contra hnot
    exact Bool.noConfusion ((h b hnot).symm.trans hbadj)
  · intro h b hnot
    cases hadj : I.adj (a, b)
    · rfl
    · exact absurd (h b hadj) hnot

/-! ### 2. Theorem `thm:one-sd-chrc` (`main.tex:249-256`) -/

private lemma voteA_eq_one_iff_of_isMatching {I : OneSidedInstance A B}
    {M N : Finset (A × B)} (hN : IsMatching I.adj N) (a : A) :
    I.voteA N M a = 1 ↔
      ∃ b, (a, b) ∈ N ∧
        (partnerA M a = none ∨ ∃ b', partnerA M a = some b' ∧ I.rankA a b < I.rankA a b') := by
  cases hN_a : partnerA N a with
  | none =>
    cases hM_a : partnerA M a with
    | none =>
      rw [I.voteA_none_none hN_a hM_a]
      simp only [zero_ne_one, false_iff, not_exists, not_and]
      intro b hb; exact (partnerA_eq_none_iff.mp hN_a b hb).elim
    | some b' =>
      rw [I.voteA_none_some hN_a hM_a]
      constructor
      · intro h; omega
      · rintro ⟨b, hb, -⟩; exact (partnerA_eq_none_iff.mp hN_a b hb).elim
  | some b =>
    have hbN : (a, b) ∈ N := (partnerA_eq_some_iff hN).mp hN_a
    cases hM_a : partnerA M a with
    | none =>
      rw [I.voteA_some_none hN_a hM_a]
      exact ⟨fun _ => ⟨b, hbN, Or.inl rfl⟩, fun _ => rfl⟩
    | some b' =>
      rw [I.voteA_some_some hN_a hM_a]
      constructor
      · intro h
        by_cases hlt1 : I.rankA a b < I.rankA a b'
        · exact ⟨b, hbN, Or.inr ⟨b', rfl, hlt1⟩⟩
        · simp only [hlt1, ite_false] at h
          by_cases hlt2 : I.rankA a b' < I.rankA a b
          · simp only [hlt2, ite_true] at h; omega
          · simp only [hlt2, ite_false] at h; omega
      · rintro ⟨b₁, hb₁N, hopt⟩
        have hb₁ : b₁ = b := hN.2.1 a b₁ b hb₁N hbN
        subst hb₁
        rcases hopt with hnone | ⟨b₂, hb₂, hlt⟩
        · cases hnone
        · obtain rfl : b₂ = b' := Option.some.inj hb₂.symm
          simp [hlt]

private lemma voteA_eq_neg_one_of_ne_fJob [Fintype B] {I : OneSidedInstance A B}
    {M N : Finset (A × B)} (hM : IsMatching I.adj M) {a : A} {b : B}
    (hf : I.fJob a = some b) (hMne : partnerA M a ≠ some b) (hNa : partnerA N a = some b) :
    I.voteA M N a = -1 := by
  cases hMa : partnerA M a with
  | none => exact I.voteA_none_some hMa hNa
  | some b' =>
    rw [I.voteA_some_some hMa hNa]
    have hne : b' ≠ b := fun h => hMne (hMa.trans (congrArg some h))
    have hadj' : I.adj (a, b') = true := hM.1 (a, b') (mem_of_partnerA_eq_some hMa)
    obtain ⟨hadj, hmin⟩ := fJob_eq_some_iff.mp hf
    have hle : I.rankA a b ≤ I.rankA a b' := hmin b' hadj'
    have hlt : I.rankA a b < I.rankA a b' :=
      lt_of_le_of_ne hle fun heq => hne (I.strictA a b b' hadj hadj' heq).symm
    simp [hlt, lt_asymm hlt]

private lemma voteA_eq_neg_one_of_ne_rJob [Fintype A] [Fintype B] {I : OneSidedInstance A B}
    {M N : Finset (A × B)} (hM : IsMatching I.adj M) {a : A} {r : B}
    (hr : I.rJob a = some r)
    (hMnotF : ∀ b', partnerA M a = some b' → b' ∉ I.fJobs)
    (hMne : partnerA M a ≠ some r) (hNa : partnerA N a = some r) :
    I.voteA M N a = -1 := by
  cases hMa : partnerA M a with
  | none => exact I.voteA_none_some hMa hNa
  | some b' =>
    rw [I.voteA_some_some hMa hNa]
    have hne : b' ≠ r := fun h => hMne (hMa.trans (congrArg some h))
    have hadj' : I.adj (a, b') = true := hM.1 (a, b') (mem_of_partnerA_eq_some hMa)
    obtain ⟨hadj, _, hmin⟩ := rJob_eq_some_iff.mp hr
    have hle : I.rankA a r ≤ I.rankA a b' := hmin b' hadj' (hMnotF b' hMa)
    have hlt : I.rankA a r < I.rankA a b' :=
      lt_of_le_of_ne hle fun heq => hne (I.strictA a r b' hadj hadj' heq).symm
    simp [hlt, lt_asymm hlt]

private lemma twoEdgePromote_matching [DecidableEq A] [DecidableEq B] {G : A × B → Bool}
    {M : Finset (A × B)} (hM : IsMatching G M) {a₁ a₂ : A} {b₁ b₂ : B}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (he₁ : G (a₁, b₁) = true) (he₂ : G (a₂, b₂) = true) :
    let N := insert (a₁, b₁) (insert (a₂, b₂)
      (M.filter fun e => e.1 ≠ a₁ ∧ e.1 ≠ a₂ ∧ e.2 ≠ b₁ ∧ e.2 ≠ b₂))
    IsMatching G N := by
  intro N
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact he₁
    · rcases Finset.mem_insert.mp he' with rfl | he''
      · exact he₂
      · exact hM.1 e (Finset.mem_filter.mp he'').1
  · intro u v₁ v₂ h₁ h₂
    rcases Finset.mem_insert.mp h₁ with h1 | h1 <;> rcases Finset.mem_insert.mp h₂ with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
    · rcases Finset.mem_insert.mp h2 with h2' | h2'
      · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2').1) ha
      · exact absurd (Prod.mk.inj h1).1 (Finset.mem_filter.mp h2').2.1
    · rcases Finset.mem_insert.mp h1 with h1' | h1'
      · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1').1) ha
      · exact absurd (Prod.mk.inj h2).1 (Finset.mem_filter.mp h1').2.1
    · rcases Finset.mem_insert.mp h1 with h1' | h1' <;>
        rcases Finset.mem_insert.mp h2 with h2' | h2'
      · exact (Prod.mk.inj (h1'.trans h2'.symm)).2
      · exact absurd (Prod.mk.inj h1').1 (Finset.mem_filter.mp h2').2.2.1
      · exact absurd (Prod.mk.inj h2').1 (Finset.mem_filter.mp h1').2.2.1
      · exact hM.2.1 u v₁ v₂ (Finset.mem_filter.mp h1').1 (Finset.mem_filter.mp h2').1
  · intro u₁ u₂ v h₁ h₂
    rcases Finset.mem_insert.mp h₁ with h1 | h1 <;> rcases Finset.mem_insert.mp h₂ with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).1
    · rcases Finset.mem_insert.mp h2 with h2' | h2'
      · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2').2) hb
      · exact absurd (Prod.mk.inj h1).2 (Finset.mem_filter.mp h2').2.2.2.1
    · rcases Finset.mem_insert.mp h1 with h1' | h1'
      · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1').2) hb
      · exact absurd (Prod.mk.inj h2).2 (Finset.mem_filter.mp h1').2.2.2.1
    · rcases Finset.mem_insert.mp h1 with h1' | h1' <;>
        rcases Finset.mem_insert.mp h2 with h2' | h2'
      · exact (Prod.mk.inj (h1'.trans h2'.symm)).1
      · exact absurd (Prod.mk.inj h1').2 (Finset.mem_filter.mp h2').2.2.2.2
      · exact absurd (Prod.mk.inj h2').2 (Finset.mem_filter.mp h1').2.2.2.2
      · exact hM.2.2 u₁ u₂ v (Finset.mem_filter.mp h1').1 (Finset.mem_filter.mp h2').1

private lemma twoEdgePromote_neg_margin [Fintype A]
    {I : OneSidedInstance A B} {M : Finset (A × B)} (hM : IsMatching I.adj M)
    {a₁ a₂ : A} {b₁ b₂ : B} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (he₁ : I.adj (a₁, b₁) = true) (he₂ : I.adj (a₂, b₂) = true)
    (hMa₂ : (a₂, b₁) ∈ M)
    (hvote₁ : ∀ N, IsMatching I.adj N → partnerA N a₁ = some b₁ → I.voteA M N a₁ = -1)
    (hvote₂ : ∀ N, IsMatching I.adj N → partnerA N a₂ = some b₂ → I.voteA M N a₂ = -1) :
    ∃ N, IsMatching I.adj N ∧ I.popMargin M N < 0 := by
  classical
  let N := insert (a₁, b₁) (insert (a₂, b₂)
    (M.filter fun e => e.1 ≠ a₁ ∧ e.1 ≠ a₂ ∧ e.2 ≠ b₁ ∧ e.2 ≠ b₂))
  have hN : IsMatching I.adj N := twoEdgePromote_matching hM ha hb he₁ he₂
  have hNa₁ : partnerA N a₁ = some b₁ := (partnerA_eq_some_iff hN).mpr (Finset.mem_insert_self _ _)
  have hNa₂ : partnerA N a₂ = some b₂ := (partnerA_eq_some_iff hN).mpr
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hv1 : I.voteA M N a₁ = -1 := hvote₁ N hN hNa₁
  have hv2 : I.voteA M N a₂ = -1 := hvote₂ N hN hNa₂
  have hkeep : ∀ x : A, x ≠ a₁ → x ≠ a₂ → (x, b₂) ∉ M → I.voteA M N x = 0 := by
    intro x hx1 hx2 hxb2
    refine I.voteA_eq_zero_of_partnerA_eq ?_
    cases hMx : partnerA M x with
    | none =>
      symm; rw [partnerA_eq_none_iff]
      intro y hxy
      rcases Finset.mem_insert.mp hxy with h | h
      · exact hx1 (Prod.mk.inj h).1
      · rcases Finset.mem_insert.mp h with h | h
        · exact hx2 (Prod.mk.inj h).1
        · exact partnerA_eq_none_iff.mp hMx y (Finset.mem_filter.mp h).1
    | some y =>
      have hxyM : (x, y) ∈ M := (partnerA_eq_some_iff hM).mp hMx
      have hyb1 : y ≠ b₁ := fun h => hx2 (hM.2.2 x a₂ b₁ (h ▸ hxyM) hMa₂)
      have hyb2 : y ≠ b₂ := fun h => hxb2 (h ▸ hxyM)
      symm
      exact (partnerA_eq_some_iff hN).mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hxyM, hx1, hx2, hyb1, hyb2⟩)))
  refine ⟨N, hN, ?_⟩
  rw [I.popMargin_eq_sum]
  by_cases hex : ∃ x, (x, b₂) ∈ M ∧ x ≠ a₁ ∧ x ≠ a₂
  · obtain ⟨a₃, ha₃M, ha₃1, ha₃2⟩ := hex
    let S : Finset A := {a₁, a₂, a₃}
    have hsum : ∑ x : A, I.voteA M N x = ∑ x ∈ S, I.voteA M N x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS => ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hxS
      refine hkeep x hxS.1 hxS.2.1 fun hxb2 => hxS.2.2 (hM.2.2 x a₃ b₂ hxb2 ha₃M)
    rw [hsum]
    have h12 : a₁ ∉ ({a₂, a₃} : Finset A) := by simp [ha, ha₃1.symm]
    have h23 : a₂ ∉ ({a₃} : Finset A) := by simp [ha₃2.symm]
    have hS : ∑ x ∈ S, I.voteA M N x = I.voteA M N a₁ + I.voteA M N a₂ + I.voteA M N a₃ := by
      simp only [S, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton, add_assoc]
    have hv3 : I.voteA M N a₃ ≤ 1 := I.voteA_le_one M N a₃
    omega
  · push Not at hex
    let S : Finset A := {a₁, a₂}
    have hsum : ∑ x : A, I.voteA M N x = ∑ x ∈ S, I.voteA M N x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS => ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hxS
      exact hkeep x hxS.1 hxS.2 fun hxb2 => hxS.2 (hex x hxb2 hxS.1)
    rw [hsum, Finset.sum_pair ha, hv1, hv2]
    omega

/-- **Characterization of Popular Matchings in the One-Sided Model** (`thm:one-sd-chrc`,
`main.tex:249-256`, Abraham–Irving–Kavitha–Mehlhorn 2007).
A matching `M` is popular in `I` if and only if:
(i) `M` matches every `b ∈ F^I` to some applicant `a` with `f^I_a = b`;
(ii) every applicant `a` is matched either to `f^I_a` or to `r^I_a` (remaining unmatched only
     when `r^I_a = ∞`, or when `a` has no neighbors). -/
theorem oneSided_popular_iff [Fintype A] [Fintype B] {I : OneSidedInstance A B}
    {M : Finset (A × B)} (hM : IsMatching I.adj M) :
    I.IsPopular M ↔
      (∀ b ∈ I.fJobs, ∃ a, I.fJob a = some b ∧ (a, b) ∈ M) ∧
      (∀ a, partnerA M a = I.fJob a ∨ partnerA M a = I.rJob a) := by
  classical
  constructor
  · intro hpop
    have hpop_margin : ∀ N, IsMatching I.adj N → 0 ≤ I.popMargin M N :=
      (I.isPopular_iff.mp hpop).2
    have hcond1 : ∀ b ∈ I.fJobs, ∃ a, I.fJob a = some b ∧ (a, b) ∈ M := by
      intro b hb
      by_contra hnone
      obtain ⟨a, ha_f⟩ := mem_fJobs_iff.mp hb
      have hMa_ne : partnerA M a ≠ some b := fun h =>
        hnone ⟨a, ha_f, (partnerA_eq_some_iff hM).mp h⟩
      have hab_adj : I.adj (a, b) = true := (fJob_eq_some_iff.mp ha_f).1
      cases hMb : partnerB M b with
      | none =>
        let N := insert (a, b) (M.filter fun e => e.1 ≠ a ∧ e.2 ≠ b)
        have hN : IsMatching I.adj N := isMatching_replaceEdge hM hab_adj
        have hNa : partnerA N a = some b := (partnerA_eq_some_iff hN).mpr
          (Finset.mem_insert_self _ _)
        have hva : I.voteA M N a = -1 := voteA_eq_neg_one_of_ne_fJob hM ha_f hMa_ne hNa
        have hother : ∀ x : A, x ≠ a → I.voteA M N x = 0 := by
          intro x hxa
          refine I.voteA_eq_zero_of_partnerA_eq ?_
          cases hMx : partnerA M x with
          | none =>
            symm; rw [partnerA_eq_none_iff]
            intro y hxy
            rcases Finset.mem_insert.mp hxy with h | h
            · exact hxa (Prod.mk.inj h).1
            · exact partnerA_eq_none_iff.mp hMx y (Finset.mem_filter.mp h).1
          | some y =>
            have hxyM : (x, y) ∈ M := (partnerA_eq_some_iff hM).mp hMx
            have hyb : y ≠ b := fun h => partnerB_eq_none_iff.mp hMb x (h ▸ hxyM)
            symm
            exact (partnerA_eq_some_iff hN).mpr
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxyM, hxa, hyb⟩))
        have hneg : I.popMargin M N = -1 := by
          rw [I.popMargin_eq_sum, Finset.sum_eq_single a
            (fun x _ hxa => hother x hxa) (fun h => absurd (Finset.mem_univ a) h)]
          exact hva
        have hge := hpop_margin N hN
        omega
      | some a' =>
        have ha'b : (a', b) ∈ M := (partnerB_eq_some_iff hM).mp hMb
        have ha'ne : a ≠ a' := fun h => hMa_ne ((partnerA_eq_some_iff hM).mpr (h ▸ ha'b))
        have ha'_adj : I.adj (a', b) = true := hM.1 (a', b) ha'b
        cases hf' : I.fJob a' with
        | none => exact Bool.noConfusion ((fJob_eq_none_iff.mp hf' b).symm.trans ha'_adj)
        | some b' =>
          have hbb' : b ≠ b' := fun h => hnone ⟨a', h ▸ hf', ha'b⟩
          have ha'b'_adj : I.adj (a', b') = true := (fJob_eq_some_iff.mp hf').1
          have hMa'_ne : partnerA M a' ≠ some b' := fun h =>
            hbb' (hM.2.1 a' b b' ha'b ((partnerA_eq_some_iff hM).mp h))
          obtain ⟨N, hN, hneg⟩ := twoEdgePromote_neg_margin hM ha'ne hbb' hab_adj ha'b'_adj ha'b
            (fun N _ hNa => voteA_eq_neg_one_of_ne_fJob hM ha_f hMa_ne hNa)
            (fun N _ hNa' => voteA_eq_neg_one_of_ne_fJob hM hf' hMa'_ne hNa')
          have hge := hpop_margin N hN
          omega
    refine ⟨hcond1, fun a => ?_⟩
    by_contra hboth
    push Not at hboth
    obtain ⟨hneF, hneR⟩ := hboth
    have hMnotF : ∀ b', partnerA M a = some b' → b' ∉ I.fJobs := by
      intro b' hMa hb'F
      obtain ⟨a', ha'f, ha'b'⟩ := hcond1 b' hb'F
      have haeq : a = a' := hM.2.2 a a' b' ((partnerA_eq_some_iff hM).mp hMa) ha'b'
      exact hneF (hMa.trans (haeq ▸ ha'f.symm))
    cases hr : I.rJob a with
    | none =>
      cases hMa : partnerA M a with
      | none => exact hneR (hMa.trans hr.symm)
      | some b' =>
        have hadj' : I.adj (a, b') = true := hM.1 (a, b') ((partnerA_eq_some_iff hM).mp hMa)
        exact hMnotF b' hMa (rJob_eq_none_iff.mp hr b' hadj')
    | some r =>
      have hMa_ne : partnerA M a ≠ some r := hr ▸ hneR
      obtain ⟨har_adj, hr_notF, _⟩ := rJob_eq_some_iff.mp hr
      cases hMr : partnerB M r with
      | none =>
        let N := insert (a, r) (M.filter fun e => e.1 ≠ a ∧ e.2 ≠ r)
        have hN : IsMatching I.adj N := isMatching_replaceEdge hM har_adj
        have hNa : partnerA N a = some r := (partnerA_eq_some_iff hN).mpr
          (Finset.mem_insert_self _ _)
        have hva : I.voteA M N a = -1 := voteA_eq_neg_one_of_ne_rJob hM hr hMnotF hMa_ne hNa
        have hother : ∀ x : A, x ≠ a → I.voteA M N x = 0 := by
          intro x hxa
          refine I.voteA_eq_zero_of_partnerA_eq ?_
          cases hMx : partnerA M x with
          | none =>
            symm; rw [partnerA_eq_none_iff]
            intro y hxy
            rcases Finset.mem_insert.mp hxy with h | h
            · exact hxa (Prod.mk.inj h).1
            · exact partnerA_eq_none_iff.mp hMx y (Finset.mem_filter.mp h).1
          | some y =>
            have hxyM : (x, y) ∈ M := (partnerA_eq_some_iff hM).mp hMx
            have hyr : y ≠ r := fun h => partnerB_eq_none_iff.mp hMr x (h ▸ hxyM)
            symm
            exact (partnerA_eq_some_iff hN).mpr
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxyM, hxa, hyr⟩))
        have hneg : I.popMargin M N = -1 := by
          rw [I.popMargin_eq_sum, Finset.sum_eq_single a
            (fun x _ hxa => hother x hxa) (fun h => absurd (Finset.mem_univ a) h)]
          exact hva
        have hge := hpop_margin N hN
        omega
      | some a' =>
        have ha'r : (a', r) ∈ M := (partnerB_eq_some_iff hM).mp hMr
        have ha'ne : a ≠ a' := fun h => hMa_ne ((partnerA_eq_some_iff hM).mpr (h ▸ ha'r))
        have ha'_adj : I.adj (a', r) = true := hM.1 (a', r) ha'r
        cases hf' : I.fJob a' with
        | none => exact Bool.noConfusion ((fJob_eq_none_iff.mp hf' r).symm.trans ha'_adj)
        | some b' =>
          have hb'F : b' ∈ I.fJobs := mem_fJobs_iff.mpr ⟨a', hf'⟩
          have hrb' : r ≠ b' := fun h => hr_notF (h ▸ hb'F)
          have ha'b'_adj : I.adj (a', b') = true := (fJob_eq_some_iff.mp hf').1
          have hMa'_ne : partnerA M a' ≠ some b' := fun h =>
            hrb' (hM.2.1 a' r b' ha'r ((partnerA_eq_some_iff hM).mp h))
          obtain ⟨N, hN, hneg⟩ := twoEdgePromote_neg_margin hM ha'ne hrb' har_adj ha'b'_adj ha'r
            (fun N _ hNa => voteA_eq_neg_one_of_ne_rJob hM hr hMnotF hMa_ne hNa)
            (fun N _ hNa' => voteA_eq_neg_one_of_ne_fJob hM hf' hMa'_ne hNa')
          have hge := hpop_margin N hN
          omega
  · rintro ⟨hcond1, hcond2⟩
    rw [isPopular_iff_phi]
    refine ⟨hM, fun N hN => ?_⟩
    let S := Finset.univ.filter fun a : A => I.voteA N M a = 1
    let T := Finset.univ.filter fun a : A => I.voteA M N a = 1
    have hmap : ∀ a ∈ S, ∃ a' ∈ T, ∃ b, (a, b) ∈ N ∧ (a', b) ∈ M := by
      intro a haS
      have hv : I.voteA N M a = 1 := (Finset.mem_filter.mp haS).2
      obtain ⟨b, habN, hpref⟩ := (voteA_eq_one_iff_of_isMatching hN a).mp hv
      have hab_adj : I.adj (a, b) = true := hN.1 (a, b) habN
      have hneF : partnerA M a ≠ I.fJob a := by
        intro hEq
        rcases hpref with hnone | ⟨b', hMb', hlt⟩
        · have hfnone : I.fJob a = none := hEq.symm.trans hnone
          exact Bool.noConfusion ((fJob_eq_none_iff.mp hfnone b).symm.trans hab_adj)
        · have hf : I.fJob a = some b' := hEq.symm.trans hMb'
          have hle := (fJob_eq_some_iff.mp hf).2 b hab_adj
          omega
      have hMaR : partnerA M a = I.rJob a := (hcond2 a).resolve_left hneF
      have hbF : b ∈ I.fJobs := by
        by_contra hbnotF
        cases hr : I.rJob a with
        | none => exact hbnotF (rJob_eq_none_iff.mp hr b hab_adj)
        | some r =>
          have hMa : partnerA M a = some r := hMaR.trans hr
          rcases hpref with hnone | ⟨b', hMb', hlt⟩
          · rw [hMa] at hnone; cases hnone
          · obtain rfl : b' = r := Option.some.inj (hMb'.symm.trans hMa)
            have hle := (rJob_eq_some_iff.mp hr).2.2 b hab_adj hbnotF
            omega
      obtain ⟨a', ha'f, ha'bM⟩ := hcond1 b hbF
      have ha'ne : a' ≠ a := by
        intro heq
        have hMb : partnerA M a = some b := (partnerA_eq_some_iff hM).mpr (heq ▸ ha'bM)
        exact hneF (hMb.trans (heq ▸ ha'f).symm)
      have ha'Nne : partnerA N a' ≠ some b := fun h =>
        ha'ne (hN.2.2 a' a b ((partnerA_eq_some_iff hN).mp h) habN)
      have hMa' : partnerA M a' = some b := (partnerA_eq_some_iff hM).mpr ha'bM
      have hv' : I.voteA M N a' = 1 := by
        rw [I.voteA_swap M N a']
        have hneg := voteA_eq_neg_one_of_ne_fJob hN ha'f ha'Nne hMa'
        omega
      exact ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ a', hv'⟩, b, habN, ha'bM⟩
    let g : A → A := fun a =>
      if h : a ∈ S then (hmap a h).choose else a
    have hg_mem : ∀ a ∈ S, g a ∈ T := by
      intro a ha
      simp only [g, dite_eq_left ha]
      exact (hmap a ha).choose_spec.1
    have hg_inj : Set.InjOn g (S : Set A) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁ ∈ S := ha₁
      have h2 : a₂ ∈ S := ha₂
      simp only [g, dite_eq_left h1, dite_eq_left h2] at heq
      obtain ⟨_, b₁, hb₁N, hb₁M⟩ := (hmap a₁ h1).choose_spec
      obtain ⟨_, b₂, hb₂N, hb₂M⟩ := (hmap a₂ h2).choose_spec
      rw [heq] at hb₁M
      have hbeq : b₁ = b₂ := hM.2.1 _ b₁ b₂ hb₁M hb₂M
      exact hN.2.2 a₁ a₂ b₂ (hbeq ▸ hb₁N) hb₂N
    rw [I.phi_eq_card_filter N M, I.phi_eq_card_filter M N]
    exact Finset.card_le_card_of_injOn g hg_mem hg_inj

/-! ### 3. Section 4.1: Single-Agent Perturbation Cases (`main.tex:264-277`) -/

/-- When `I` and `I'` differ only at `a₁`, every other applicant `a ≠ a₁` has the same `f`-job. -/
theorem fJob_eq_of_perturbedAt [Fintype B] {a₁ : A} {I I' : OneSidedInstance A B}
    (hp : PerturbedAt a₁ I I') {a : A} (ha : a ≠ a₁) : I.fJob a = I'.fJob a := by
  obtain ⟨hadjEq, hrankEq⟩ := perturbedAt_iff.mp hp
  cases hf : I.fJob a with
  | none =>
    symm
    rw [fJob_eq_none_iff]
    intro b
    rw [← hadjEq]
    exact fJob_eq_none_iff.mp hf b
  | some b =>
    symm
    rw [fJob_eq_some_iff]
    obtain ⟨hadj, hmin⟩ := fJob_eq_some_iff.mp hf
    rw [← hadjEq, ← hrankEq a ha]
    exact ⟨hadj, hmin⟩

/-- If `I.fJobs = I'.fJobs` and `I, I'` differ only at `a₁`, then every `a ≠ a₁` has the same
`r`-job. -/
theorem rJob_eq_of_fJobs_eq [Fintype A] [Fintype B] {a₁ : A} {I I' : OneSidedInstance A B}
    (hp : PerturbedAt a₁ I I') (hF : I.fJobs = I'.fJobs) {a : A} (ha : a ≠ a₁) :
    I.rJob a = I'.rJob a := by
  obtain ⟨hadjEq, hrankEq⟩ := perturbedAt_iff.mp hp
  cases hr : I.rJob a with
  | none =>
    symm
    rw [rJob_eq_none_iff]
    intro b hbadj
    rw [← hF]
    exact rJob_eq_none_iff.mp hr b (hadjEq.symm ▸ hbadj)
  | some b =>
    symm
    rw [rJob_eq_some_iff]
    obtain ⟨hadj, hbnot, hmin⟩ := rJob_eq_some_iff.mp hr
    rw [← hadjEq, ← hF, ← hrankEq a ha]
    exact ⟨hadj, hbnot, hmin⟩

/-- **Case (1a)** (`main.tex:268`): Suppose `I'` perturbs only `a₁` with `f^I_{a₁} ≠ f^{I'}_{a₁}`,
and `M` is popular in `I` with `M(a₁) = r^I_{a₁}`. Then `M` is also popular in `I'` if and only if
either `f^{I'}_{a₁} = r^I_{a₁}`, or `r^I_{a₁} = r^{I'}_{a₁}` and there is some `a ≠ a₁` with
`f^I_a = f^{I'}_a = f^{I'}_{a₁}` and `M(a) = f^{I'}_{a₁}`. -/
theorem case1a_iff [Fintype A] [Fintype B] {a₁ : A} {I I' : OneSidedInstance A B}
    (hp : PerturbedAt a₁ I I') (hneF : I.fJob a₁ ≠ I'.fJob a₁)
    {M : Finset (A × B)} (hpop : I.IsPopular M) (hMa₁ : partnerA M a₁ = I.rJob a₁) :
    I'.IsPopular M ↔
      I'.fJob a₁ = I.rJob a₁ ∨
        (I.rJob a₁ = I'.rJob a₁ ∧
          ∃ a : A, a ≠ a₁ ∧ I.fJob a = I'.fJob a₁ ∧ I'.fJob a = I'.fJob a₁ ∧
            partnerA M a = I'.fJob a₁) := by
  obtain ⟨hadjEq, hrankEq⟩ := perturbedAt_iff.mp hp
  have hM : IsMatching I.adj M := (I.isPopular_iff.mp hpop).1
  have hM' : IsMatching I'.adj M := hadjEq ▸ hM
  obtain ⟨h1, h2⟩ := (oneSided_popular_iff hM).mp hpop
  have hM_a₁_notF : ∀ b, partnerA M a₁ = some b → b ∉ I.fJobs := by
    intro b hMb
    exact (rJob_eq_some_iff.mp (hMa₁.symm.trans hMb)).2.1
  have hFsub : I.fJobs ⊆ I'.fJobs := by
    intro b hb
    obtain ⟨a, haf, habM⟩ := h1 b hb
    have hane : a ≠ a₁ := fun h => hM_a₁_notF b ((partnerA_eq_some_iff hM).mpr (h ▸ habM)) hb
    exact mem_fJobs_iff.mpr ⟨a, (fJob_eq_of_perturbedAt hp hane).symm.trans haf⟩
  constructor
  · intro hpop'
    obtain ⟨h1', h2'⟩ := (oneSided_popular_iff hM').mp hpop'
    rcases h2' a₁ with hEq | hEq
    · exact Or.inl (hEq.symm.trans hMa₁)
    · refine Or.inr ⟨hMa₁.symm.trans hEq, ?_⟩
      cases hf' : I'.fJob a₁ with
      | none =>
        exfalso
        have hf : I.fJob a₁ = none := fJob_eq_none_iff.mpr fun b =>
          hadjEq.symm ▸ fJob_eq_none_iff.mp hf' b
        exact hneF (hf.trans hf'.symm)
      | some b' =>
        have hb'F : b' ∈ I'.fJobs := mem_fJobs_iff.mpr ⟨a₁, hf'⟩
        obtain ⟨a, haf', hab'M⟩ := h1' b' hb'F
        have hane : a ≠ a₁ := by
          intro hEqA
          have hMb' : partnerA M a₁ = some b' := (partnerA_eq_some_iff hM').mpr (hEqA ▸ hab'M)
          have hr' : I'.rJob a₁ = some b' := hEq.symm.trans hMb'
          exact (rJob_eq_some_iff.mp hr').2.1 hb'F
        exact ⟨a, hane, (fJob_eq_of_perturbedAt hp hane).trans haf', haf',
          (partnerA_eq_some_iff hM').mpr hab'M⟩
  · rintro (hEq | ⟨hrEq, a₀, ha₀ne, ha₀f, _, _⟩)
    · rw [oneSided_popular_iff hM']
      refine ⟨?_, ?_⟩
      · intro b hb
        obtain ⟨a, haf'⟩ := mem_fJobs_iff.mp hb
        by_cases haa₁ : a = a₁
        · subst a
          exact ⟨a₁, haf', (partnerA_eq_some_iff hM').mp (hMa₁.trans (hEq.symm.trans haf'))⟩
        · have hbF : b ∈ I.fJobs :=
            mem_fJobs_iff.mpr ⟨a, (fJob_eq_of_perturbedAt hp haa₁).trans haf'⟩
          obtain ⟨a₂, ha₂f, ha₂bM⟩ := h1 b hbF
          have ha₂ne : a₂ ≠ a₁ := fun h =>
            hM_a₁_notF b ((partnerA_eq_some_iff hM).mpr (h ▸ ha₂bM)) hbF
          exact ⟨a₂, (fJob_eq_of_perturbedAt hp ha₂ne).symm.trans ha₂f, ha₂bM⟩
      · intro a
        by_cases haa₁ : a = a₁
        · subst haa₁; exact Or.inl (hMa₁.trans hEq.symm)
        · rcases h2 a with hMa | hMa
          · exact Or.inl (hMa.trans (fJob_eq_of_perturbedAt hp haa₁))
          · right
            cases hMa_val : partnerA M a with
            | none =>
              symm; rw [rJob_eq_none_iff]
              intro b hbadj
              exact hFsub (rJob_eq_none_iff.mp (hMa.symm.trans hMa_val) b (hadjEq.symm ▸ hbadj))
            | some b =>
              have hrab : I.rJob a = some b := hMa.symm.trans hMa_val
              obtain ⟨hadj, hbnotF, hmin⟩ := rJob_eq_some_iff.mp hrab
              have hbnotF' : b ∉ I'.fJobs := by
                intro hbF'
                obtain ⟨x, hxf'⟩ := mem_fJobs_iff.mp hbF'
                by_cases hxa₁ : x = a₁
                · subst x
                  have hMa₁b : partnerA M a₁ = some b := hMa₁.trans (hEq.symm.trans hxf')
                  exact haa₁ (partnerA_inj_of_some hM hMa_val hMa₁b)
                · exact hbnotF (mem_fJobs_iff.mpr ⟨x, (fJob_eq_of_perturbedAt hp hxa₁).trans hxf'⟩)
              symm
              rw [rJob_eq_some_iff]
              refine ⟨hadjEq ▸ hadj, hbnotF', fun b' hb'adj hb'notF' => ?_⟩
              rw [← hrankEq a haa₁]
              exact hmin b' (hadjEq.symm ▸ hb'adj) fun hb'F => hb'notF' (hFsub hb'F)
    · have hFeq : I.fJobs = I'.fJobs := by
        refine Finset.Subset.antisymm hFsub fun b hb => ?_
        obtain ⟨a, haf'⟩ := mem_fJobs_iff.mp hb
        by_cases haa₁ : a = a₁
        · subst haa₁
          exact mem_fJobs_iff.mpr ⟨a₀, ha₀f.trans haf'⟩
        · exact mem_fJobs_iff.mpr ⟨a, (fJob_eq_of_perturbedAt hp haa₁).trans haf'⟩
      rw [oneSided_popular_iff hM']
      refine ⟨?_, ?_⟩
      · intro b hb
        obtain ⟨a, haf, habM⟩ := h1 b (hFeq ▸ hb)
        have hane : a ≠ a₁ := fun h =>
          hM_a₁_notF b ((partnerA_eq_some_iff hM).mpr (h ▸ habM)) (hFeq ▸ hb)
        exact ⟨a, (fJob_eq_of_perturbedAt hp hane).symm.trans haf, habM⟩
      · intro a
        by_cases haa₁ : a = a₁
        · subst haa₁; exact Or.inr (hMa₁.trans hrEq)
        · rcases h2 a with hMa | hMa
          · exact Or.inl (hMa.trans (fJob_eq_of_perturbedAt hp haa₁))
          · exact Or.inr (hMa.trans (rJob_eq_of_fJobs_eq hp hFeq haa₁))

/-- **Repaired Case (1b)** (`main.tex:269`): under the hypotheses of Case (1b), `M` remains popular
in `I'` when, in addition, no other applicant `a' ≠ a₁` matched to `r^I_{a'}` changes its `r`-job
in `I'` (which can otherwise happen because `f^I_{a₁}` leaves `F^{I'}`). -/
theorem case1b_repaired [Fintype A] [Fintype B] {a₁ : A} {I I' : OneSidedInstance A B}
    (hp : PerturbedAt a₁ I I') {M : Finset (A × B)} (hpop : I.IsPopular M)
    (hMa₁ : partnerA M a₁ = I.fJob a₁) (hfEq : I.fJob a₁ = I'.rJob a₁)
    (hother : ∃ a : A, a ≠ a₁ ∧ partnerA M a = I'.fJob a₁ ∧
      I.fJob a = I'.fJob a₁ ∧ I'.fJob a = I'.fJob a₁)
    (hrPres : ∀ a : A, a ≠ a₁ → partnerA M a = I.rJob a → I'.rJob a = I.rJob a) :
    I'.IsPopular M := by
  obtain ⟨hadjEq, _⟩ := perturbedAt_iff.mp hp
  have hM : IsMatching I.adj M := (I.isPopular_iff.mp hpop).1
  have hM' : IsMatching I'.adj M := hadjEq ▸ hM
  obtain ⟨h1, h2⟩ := (oneSided_popular_iff hM).mp hpop
  obtain ⟨a₀, _, ha₀M, _, ha₀f'⟩ := hother
  rw [oneSided_popular_iff hM']
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨a, haf'⟩ := mem_fJobs_iff.mp hb
    by_cases haa₁ : a = a₁
    · subst haa₁
      exact ⟨a₀, ha₀f'.trans haf', (partnerA_eq_some_iff hM').mp (ha₀M.trans haf')⟩
    · have hbF : b ∈ I.fJobs := mem_fJobs_iff.mpr ⟨a, (fJob_eq_of_perturbedAt hp haa₁).trans haf'⟩
      obtain ⟨a₂, ha₂f, ha₂bM⟩ := h1 b hbF
      have ha₂ne : a₂ ≠ a₁ := by
        intro hEqA
        have hr' : I'.rJob a₁ = some b := hfEq.symm.trans (hEqA ▸ ha₂f)
        exact (rJob_eq_some_iff.mp hr').2.1 hb
      exact ⟨a₂, (fJob_eq_of_perturbedAt hp ha₂ne).symm.trans ha₂f, ha₂bM⟩
  · intro a
    by_cases haa₁ : a = a₁
    · subst haa₁; exact Or.inr (hMa₁.trans hfEq)
    · rcases h2 a with hMa | hMa
      · exact Or.inl (hMa.trans (fJob_eq_of_perturbedAt hp haa₁))
      · exact Or.inr (hMa.trans (hrPres a haa₁ hMa).symm)

/-- **Counterexample to literal Case (1b)** (`main.tex:269`): on a 3-applicant, 3-job complete
bipartite graph, `(I, I')` differs only at `a₁ = 0`, `f^I_{a₁} ≠ f^{I'}_{a₁}`, `M` is popular in
`I` with `M(a₁) = f^I_{a₁} = r^{I'}_{a₁}`, and `a = 1 ≠ a₁` satisfies
`M(a) = f^{I'}_{a₁} = f^I_a = f^{I'}_a`, yet `M` is **not** popular in `I'` because `f^I_{a₁}`
becomes a non-`f`-job in `I'` and changes `r^{I'}_2`. -/
theorem case1b_counterexample :
    ∃ (I I' : OneSidedInstance (Fin 3) (Fin 3)) (M : Finset (Fin 3 × Fin 3)),
      PerturbedAt (0 : Fin 3) I I' ∧
      I.fJob 0 ≠ I'.fJob 0 ∧
      I.IsPopular M ∧
      partnerA M 0 = I.fJob 0 ∧
      I.fJob 0 = I'.rJob 0 ∧
      (∃ a : Fin 3, a ≠ 0 ∧ partnerA M a = I'.fJob 0 ∧
        I.fJob a = I'.fJob 0 ∧ I'.fJob a = I'.fJob 0) ∧
      ¬ I'.IsPopular M := by
  let rankI : Fin 3 → Fin 3 → ℕ := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
    | 1, 1 => 0 | 1, 2 => 1 | 1, 0 => 2
    | _, 1 => 0 | _, 0 => 1 | _, _ => 2
  let rankI' : Fin 3 → Fin 3 → ℕ := fun a b =>
    match a.val, b.val with
    | 0, 1 => 0 | 0, 0 => 1 | 0, 2 => 2
    | _, _ => rankI a b
  let I : OneSidedInstance (Fin 3) (Fin 3) :=
    { adj := fun _ => true
      rankA := rankI
      strictA := by decide }
  let I' : OneSidedInstance (Fin 3) (Fin 3) :=
    { adj := fun _ => true
      rankA := rankI'
      strictA := by decide }
  let M : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
  have hM : IsMatching I.adj M := by decide
  have hM' : IsMatching I'.adj M := hM
  have hf0 : I.fJob 0 = some 0 := fJob_eq_some_iff.mpr ⟨rfl, by decide⟩
  have hf1 : I.fJob 1 = some 1 := fJob_eq_some_iff.mpr ⟨rfl, by decide⟩
  have hf2 : I.fJob 2 = some 1 := fJob_eq_some_iff.mpr ⟨rfl, by decide⟩
  have hf0' : I'.fJob 0 = some 1 := fJob_eq_some_iff.mpr ⟨rfl, by decide⟩
  have hf1' : I'.fJob 1 = some 1 := fJob_eq_some_iff.mpr ⟨rfl, by decide⟩
  have hf2' : I'.fJob 2 = some 1 := fJob_eq_some_iff.mpr ⟨rfl, by decide⟩
  have hF : I.fJobs = {0, 1} := by
    ext b; rw [mem_fJobs_iff]
    fin_cases b
    · exact ⟨fun _ => by decide, fun _ => ⟨0, hf0⟩⟩
    · exact ⟨fun _ => by decide, fun _ => ⟨1, hf1⟩⟩
    · refine ⟨fun ⟨a, ha⟩ => ?_, fun h => by simp at h⟩
      fin_cases a <;> simp [hf0, hf1, hf2] at ha
  have hF' : I'.fJobs = {1} := by
    ext b; rw [mem_fJobs_iff]
    fin_cases b
    · refine ⟨fun ⟨a, ha⟩ => ?_, fun h => by simp at h⟩
      fin_cases a <;> simp [hf0', hf1', hf2'] at ha
    · exact ⟨fun _ => by decide, fun _ => ⟨0, hf0'⟩⟩
    · refine ⟨fun ⟨a, ha⟩ => ?_, fun h => by simp at h⟩
      fin_cases a <;> simp [hf0', hf1', hf2'] at ha
  have hr2 : I.rJob 2 = some 2 := rJob_eq_some_iff.mpr ⟨rfl, by rw [hF]; decide, by
    intro b' _ hb'; rw [hF] at hb'; fin_cases b' <;> simp_all [I, rankI]⟩
  have hr0' : I'.rJob 0 = some 0 := rJob_eq_some_iff.mpr ⟨rfl, by rw [hF']; decide, by
    intro b' _ hb'; rw [hF'] at hb'; fin_cases b' <;> simp_all [I', rankI', rankI]⟩
  have hpop : I.IsPopular M := by
    rw [oneSided_popular_iff hM]
    refine ⟨fun b hb => ?_, fun a => ?_⟩
    · rw [hF] at hb; fin_cases b
      · exact ⟨0, hf0, by decide⟩
      · exact ⟨1, hf1, by decide⟩
      · simp at hb
    · fin_cases a
      · exact Or.inl (((partnerA_eq_some_iff hM).mpr (by decide)).trans hf0.symm)
      · exact Or.inl (((partnerA_eq_some_iff hM).mpr (by decide)).trans hf1.symm)
      · exact Or.inr (((partnerA_eq_some_iff hM).mpr (by decide)).trans hr2.symm)
  have hnotpop' : ¬ I'.IsPopular M := by
    intro hpop'
    let N : Finset (Fin 3 × Fin 3) := {(0, 1), (2, 0)}
    have hN : IsMatching I'.adj N := by decide
    have hge := (I'.isPopular_iff.mp hpop').2 N hN
    have hm0 : partnerA M 0 = some 0 := (partnerA_eq_some_iff hM').mpr (by decide)
    have hm1 : partnerA M 1 = some 1 := (partnerA_eq_some_iff hM').mpr (by decide)
    have hm2 : partnerA M 2 = some 2 := (partnerA_eq_some_iff hM').mpr (by decide)
    have hn0 : partnerA N 0 = some 1 := (partnerA_eq_some_iff hN).mpr (by decide)
    have hn1 : partnerA N 1 = none := partnerA_eq_none_iff.mpr (by decide)
    have hn2 : partnerA N 2 = some 0 := (partnerA_eq_some_iff hN).mpr (by decide)
    have hv0 : I'.voteA M N 0 = -1 := by rw [I'.voteA_some_some hm0 hn0]; decide
    have hv1 : I'.voteA M N 1 = 1 := I'.voteA_some_none hm1 hn1
    have hv2 : I'.voteA M N 2 = -1 := by rw [I'.voteA_some_some hm2 hn2]; decide
    have hsum : I'.popMargin M N = -1 := by
      have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [I'.popMargin_eq_sum, huniv]
      simp [hv0, hv1, hv2]
    omega
  refine ⟨I, I', M, perturbedAt_iff.mpr ⟨rfl, fun a ha => ?_⟩, ?_, hpop, ?_, ?_, ?_, hnotpop'⟩
  · funext b; fin_cases a <;> (try exact absurd rfl ha) <;> fin_cases b <;> rfl
  · rw [hf0, hf0']; decide
  · exact ((partnerA_eq_some_iff hM).mpr (by decide)).trans hf0.symm
  · exact hf0.trans hr0'.symm
  · exact ⟨1, by decide, ((partnerA_eq_some_iff hM).mpr (by decide)).trans hf0'.symm,
      hf1.trans hf0'.symm, hf1'.trans hf0'.symm⟩

/-- **Case (2a), positive branch** (`main.tex:275`): when `f^I_{a₁} = f^{I'}_{a₁}`, `M` is popular
in `I`, `M(a₁) = r^I_{a₁}`, and `r^I_{a₁} = r^{I'}_{a₁}`, `M` remains popular in `I'`. -/
theorem case2a_eq_rJob [Fintype A] [Fintype B] {a₁ : A} {I I' : OneSidedInstance A B}
    (hp : PerturbedAt a₁ I I') (heqF : I.fJob a₁ = I'.fJob a₁)
    {M : Finset (A × B)} (hpop : I.IsPopular M) (hMa₁ : partnerA M a₁ = I.rJob a₁)
    (hrEq : I.rJob a₁ = I'.rJob a₁) : I'.IsPopular M := by
  classical
  obtain ⟨hadjEq, _⟩ := perturbedAt_iff.mp hp
  have hM : IsMatching I.adj M := (I.isPopular_iff.mp hpop).1
  have hM' : IsMatching I'.adj M := hadjEq ▸ hM
  obtain ⟨h1, h2⟩ := (oneSided_popular_iff hM).mp hpop
  have hfAll : ∀ a : A, I.fJob a = I'.fJob a := fun a =>
    if ha : a = a₁ then ha ▸ heqF else fJob_eq_of_perturbedAt hp ha
  have hFeq : I.fJobs = I'.fJobs := by
    ext b; simp [mem_fJobs_iff, hfAll]
  rw [oneSided_popular_iff hM']
  refine ⟨fun b hb => ?_, fun a => ?_⟩
  · obtain ⟨a, haf, habM⟩ := h1 b (hFeq ▸ hb)
    exact ⟨a, (hfAll a).symm.trans haf, habM⟩
  · by_cases ha : a = a₁
    · subst ha; exact Or.inr (hMa₁.trans hrEq)
    · rcases h2 a with hMa | hMa
      · exact Or.inl (hMa.trans (hfAll a))
      · exact Or.inr (hMa.trans (rJob_eq_of_fJobs_eq hp hFeq ha))

/-- **Case (2b)** (`main.tex:276`): when `f^I_{a₁} = f^{I'}_{a₁}` and `M` is popular in `I` with
`M(a₁) = f^I_{a₁}`, `M` remains popular in `I'`. -/
theorem case2b [Fintype A] [Fintype B] {a₁ : A} {I I' : OneSidedInstance A B}
    (hp : PerturbedAt a₁ I I') (heqF : I.fJob a₁ = I'.fJob a₁)
    {M : Finset (A × B)} (hpop : I.IsPopular M) (hMa₁ : partnerA M a₁ = I.fJob a₁) :
    I'.IsPopular M := by
  classical
  obtain ⟨hadjEq, _⟩ := perturbedAt_iff.mp hp
  have hM : IsMatching I.adj M := (I.isPopular_iff.mp hpop).1
  have hM' : IsMatching I'.adj M := hadjEq ▸ hM
  obtain ⟨h1, h2⟩ := (oneSided_popular_iff hM).mp hpop
  have hfAll : ∀ a : A, I.fJob a = I'.fJob a := fun a =>
    if ha : a = a₁ then ha ▸ heqF else fJob_eq_of_perturbedAt hp ha
  have hFeq : I.fJobs = I'.fJobs := by
    ext b; simp [mem_fJobs_iff, hfAll]
  rw [oneSided_popular_iff hM']
  refine ⟨fun b hb => ?_, fun a => ?_⟩
  · obtain ⟨a, haf, habM⟩ := h1 b (hFeq ▸ hb)
    exact ⟨a, (hfAll a).symm.trans haf, habM⟩
  · by_cases ha : a = a₁
    · subst ha; exact Or.inl (hMa₁.trans heqF)
    · rcases h2 a with hMa | hMa
      · exact Or.inl (hMa.trans (hfAll a))
      · exact Or.inr (hMa.trans (rJob_eq_of_fJobs_eq hp hFeq ha))

/-- **Counterexample to Case (2a)'s negative conclusion and Algorithm 1** (`main.tex:275, 282-294`):
on a 2-applicant, 3-job instance `(I, I')` differing only at `a₁ = 0` with `f^I_0 = f^{I'}_0 = 0`
and `r^I_0 = 1 ≠ 2 = r^{I'}_0`, the popular matching `M₁ = {(0, 1), (1, 0)}` of `I` has
`M₁(0) = r^I_0` and is **not** popular in `I'` (showing Algorithm 1 fails if it picks `M₁`), yet
the matching `M₂ = {(0, 0), (1, 1)}` **is** robust popular for `(I, I')`. -/
theorem case2a_ne_counterexample :
    ∃ (I I' : OneSidedInstance (Fin 2) (Fin 3)) (M₁ M₂ : Finset (Fin 2 × Fin 3)),
      PerturbedAt (0 : Fin 2) I I' ∧
      I.fJob 0 = I'.fJob 0 ∧
      I.rJob 0 ≠ I'.rJob 0 ∧
      I.IsPopular M₁ ∧
      partnerA M₁ 0 = I.rJob 0 ∧
      ¬ I'.IsPopular M₁ ∧
      IsRobustPopular I I' M₂ ∧
      M₂.card = 2 := by
  let rankI : Fin 2 → Fin 3 → ℕ := fun _ b => b.val
  let rankI' : Fin 2 → Fin 3 → ℕ := fun a b =>
    if a.val = 0 then (match b.val with | 0 => 0 | 2 => 1 | _ => 2) else b.val
  let I : OneSidedInstance (Fin 2) (Fin 3) :=
    { adj := fun _ => true
      rankA := rankI
      strictA := by decide }
  let I' : OneSidedInstance (Fin 2) (Fin 3) :=
    { adj := fun _ => true
      rankA := rankI'
      strictA := by decide }
  let M₁ : Finset (Fin 2 × Fin 3) := {(0, 1), (1, 0)}
  let M₂ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 1)}
  have hM₁ : IsMatching I.adj M₁ := by decide
  have hM₂ : IsMatching I.adj M₂ := by decide
  have hf0 : I.fJob 0 = some 0 := fJob_eq_some_iff.mpr ⟨rfl, by decide⟩
  have hf1 : I.fJob 1 = some 0 := fJob_eq_some_iff.mpr ⟨rfl, by decide⟩
  have hf0' : I'.fJob 0 = some 0 := fJob_eq_some_iff.mpr ⟨rfl, by decide⟩
  have hf1' : I'.fJob 1 = some 0 := fJob_eq_some_iff.mpr ⟨rfl, by decide⟩
  have hF : I.fJobs = {0} := by
    ext b; rw [mem_fJobs_iff]
    fin_cases b
    · exact ⟨fun _ => by decide, fun _ => ⟨0, hf0⟩⟩
    · refine ⟨fun ⟨a, ha⟩ => ?_, fun h => by simp at h⟩
      fin_cases a <;> simp [hf0, hf1] at ha
    · refine ⟨fun ⟨a, ha⟩ => ?_, fun h => by simp at h⟩
      fin_cases a <;> simp [hf0, hf1] at ha
  have hF' : I'.fJobs = {0} := by
    ext b; rw [mem_fJobs_iff]
    fin_cases b
    · exact ⟨fun _ => by decide, fun _ => ⟨0, hf0'⟩⟩
    · refine ⟨fun ⟨a, ha⟩ => ?_, fun h => by simp at h⟩
      fin_cases a <;> simp [hf0', hf1'] at ha
    · refine ⟨fun ⟨a, ha⟩ => ?_, fun h => by simp at h⟩
      fin_cases a <;> simp [hf0', hf1'] at ha
  have hr0 : I.rJob 0 = some 1 := rJob_eq_some_iff.mpr ⟨rfl, by rw [hF]; decide, by
    intro b' _ hb'; rw [hF] at hb'; fin_cases b' <;> simp_all [I, rankI]⟩
  have hr1 : I.rJob 1 = some 1 := rJob_eq_some_iff.mpr ⟨rfl, by rw [hF]; decide, by
    intro b' _ hb'; rw [hF] at hb'; fin_cases b' <;> simp_all [I, rankI]⟩
  have hr0' : I'.rJob 0 = some 2 := rJob_eq_some_iff.mpr ⟨rfl, by rw [hF']; decide, by
    intro b' _ hb'; rw [hF'] at hb'; fin_cases b' <;> simp_all [I', rankI']⟩
  have hpop1 : I.IsPopular M₁ := by
    rw [oneSided_popular_iff hM₁]
    refine ⟨fun b hb => ?_, fun a => ?_⟩
    · rw [hF] at hb; fin_cases b
      · exact ⟨1, hf1, by decide⟩
      · simp at hb
      · simp at hb
    · fin_cases a
      · exact Or.inr (((partnerA_eq_some_iff hM₁).mpr (by decide)).trans hr0.symm)
      · exact Or.inl (((partnerA_eq_some_iff hM₁).mpr (by decide)).trans hf1.symm)
  have hpop2 : I.IsPopular M₂ := by
    rw [oneSided_popular_iff hM₂]
    refine ⟨fun b hb => ?_, fun a => ?_⟩
    · rw [hF] at hb; fin_cases b
      · exact ⟨0, hf0, by decide⟩
      · simp at hb
      · simp at hb
    · fin_cases a
      · exact Or.inl (((partnerA_eq_some_iff hM₂).mpr (by decide)).trans hf0.symm)
      · exact Or.inr (((partnerA_eq_some_iff hM₂).mpr (by decide)).trans hr1.symm)
  have hpert : PerturbedAt (0 : Fin 2) I I' :=
    perturbedAt_iff.mpr ⟨rfl, fun a ha => by
      funext b
      fin_cases a
      · exact absurd rfl ha
      · rfl⟩
  have hpop2' : I'.IsPopular M₂ :=
    case2b hpert (hf0.trans hf0'.symm) hpop2
      (((partnerA_eq_some_iff hM₂).mpr (by decide)).trans hf0.symm)
  have hnotpop1' : ¬ I'.IsPopular M₁ := by
    intro hpop1'
    have h2' := ((oneSided_popular_iff (show IsMatching I'.adj M₁ from hM₁)).mp hpop1').2 0
    have hm0 : partnerA M₁ 0 = some 1 := (partnerA_eq_some_iff hM₁).mpr (by decide)
    rw [hm0, hf0', hr0'] at h2'
    simp at h2'
  exact ⟨I, I', M₁, M₂, hpert, hf0.trans hf0'.symm, by rw [hr0, hr0']; decide,
    hpop1, ((partnerA_eq_some_iff hM₁).mpr (by decide)).trans hr0.symm, hnotpop1',
    isRobustPopular_iff.mpr ⟨hpop2, hpop2'⟩, by decide⟩

/-! ### 4. Section 4.2: Exact Reduced-Graph Characterization of `\RPMOneSd` -/

/-- The reduced bipartite graph `H(I, I')` on left side `A` and right side `B ⊕ A` (where
`Sum.inr a` represents applicant `a`'s last-resort unmatched option) whose edges are the pairs
compatible with Theorem `thm:one-sd-chrc` in **both** `I` and `I'`. -/
noncomputable def robustOneSidedGraph [Fintype A] [Fintype B]
    (I I' : OneSidedInstance A B) : A × (B ⊕ A) → Bool := by
  classical
  exact fun e =>
    match e.2 with
    | Sum.inl b =>
      decide ((I.fJob e.1 = some b ∨ I.rJob e.1 = some b) ∧
        (I'.fJob e.1 = some b ∨ I'.rJob e.1 = some b))
    | Sum.inr a' =>
      decide (a' = e.1 ∧ (I.fJob e.1 = none ∨ I.rJob e.1 = none) ∧
        (I'.fJob e.1 = none ∨ I'.rJob e.1 = none))

/-- **Exact characterization of `\RPMOneSd`** (holds for arbitrary pairs `(I, I')` on `(A, B)`,
including single-agent perturbations of Section 4.2, `main.tex:298-300`):
a robust popular matching exists for `(I, I')` if and only if in the reduced bipartite graph
`robustOneSidedGraph I I'`, there is a matching saturating all of `A` and a matching saturating
`Sum.inl '' (I.fJobs ∪ I'.fJobs)`. -/
theorem exists_robustPopular_oneSided_iff [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I I' : OneSidedInstance A B) :
    (∃ M, IsRobustPopular I I' M) ↔
      (∃ MA, IsMatching (robustOneSidedGraph I I') MA ∧ Finset.univ ⊆ matchedLeft MA) ∧
      (∃ MB, IsMatching (robustOneSidedGraph I I') MB ∧
        ((I.fJobs ∪ I'.fJobs).image Sum.inl) ⊆ matchedRight MB) := by
  classical
  let H := robustOneSidedGraph I I'
  let reqB : Finset (B ⊕ A) := (I.fJobs ∪ I'.fJobs).image Sum.inl
  have hEdge_f : ∀ a b, H (a, Sum.inl b) = true → b ∈ I.fJobs → I.fJob a = some b := by
    intro a b hH hbF
    simp only [H, robustOneSidedGraph, decide_eq_true_eq] at hH
    rcases hH.1 with hf | hr
    · exact hf
    · exact absurd hbF (rJob_eq_some_iff.mp hr).2.1
  have hEdge_f' : ∀ a b, H (a, Sum.inl b) = true → b ∈ I'.fJobs → I'.fJob a = some b := by
    intro a b hH hbF'
    simp only [H, robustOneSidedGraph, decide_eq_true_eq] at hH
    rcases hH.2 with hf | hr
    · exact hf
    · exact absurd hbF' (rJob_eq_some_iff.mp hr).2.1
  constructor
  · rintro ⟨M, hrob⟩
    obtain ⟨hpop, hpop'⟩ := isRobustPopular_iff.mp hrob
    have hM := (I.isPopular_iff.mp hpop).1
    have hM' := (I'.isPopular_iff.mp hpop').1
    obtain ⟨h1, h2⟩ := (oneSided_popular_iff hM).mp hpop
    obtain ⟨h1', h2'⟩ := (oneSided_popular_iff hM').mp hpop'
    let Mext : Finset (A × (B ⊕ A)) :=
      Finset.univ.image fun a : A =>
        match partnerA M a with
        | some b => (a, Sum.inl b)
        | none => (a, Sum.inr a)
    have hMext : IsMatching H Mext := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp he
        cases hMa : partnerA M a with
        | none =>
          have h2a := h2 a; have h2a' := h2' a
          rw [hMa] at h2a h2a'
          simp only [H, robustOneSidedGraph, decide_eq_true_eq]
          exact ⟨trivial, h2a.imp Eq.symm Eq.symm, h2a'.imp Eq.symm Eq.symm⟩
        | some b =>
          have h2a := h2 a; have h2a' := h2' a
          rw [hMa] at h2a h2a'
          simp only [H, robustOneSidedGraph, decide_eq_true_eq]
          exact ⟨h2a.imp Eq.symm Eq.symm, h2a'.imp Eq.symm Eq.symm⟩
      · intro u v₁ v₂ hv₁ hv₂
        obtain ⟨a₁, -, he₁⟩ := Finset.mem_image.mp hv₁
        obtain ⟨a₂, -, he₂⟩ := Finset.mem_image.mp hv₂
        have ha₁ : a₁ = u := by cases h : partnerA M a₁ <;> simp_all
        have ha₂ : a₂ = u := by cases h : partnerA M a₂ <;> simp_all
        subst a₁; subst a₂
        cases h : partnerA M u <;> simp_all
      · intro u₁ u₂ v hv₁ hv₂
        obtain ⟨a₁, -, he₁⟩ := Finset.mem_image.mp hv₁
        obtain ⟨a₂, -, he₂⟩ := Finset.mem_image.mp hv₂
        have ha₁ : a₁ = u₁ := by cases h : partnerA M a₁ <;> simp_all
        have ha₂ : a₂ = u₂ := by cases h : partnerA M a₂ <;> simp_all
        subst a₁; subst a₂
        cases h1m : partnerA M u₁ with
        | none =>
          cases h2m : partnerA M u₂ with
          | none =>
            rw [h1m] at he₁; rw [h2m] at he₂
            exact Sum.inr.inj ((Prod.mk.inj he₁).2.trans (Prod.mk.inj he₂).2.symm)
          | some b₂ =>
            rw [h1m] at he₁; rw [h2m] at he₂
            exact absurd ((Prod.mk.inj he₁).2.trans (Prod.mk.inj he₂).2.symm) Sum.inr_ne_inl
        | some b₁ =>
          cases h2m : partnerA M u₂ with
          | none =>
            rw [h1m] at he₁; rw [h2m] at he₂
            exact absurd ((Prod.mk.inj he₁).2.trans (Prod.mk.inj he₂).2.symm) Sum.inl_ne_inr
          | some b₂ =>
            rw [h1m] at he₁; rw [h2m] at he₂
            have hb : b₁ = b₂ := Sum.inl.inj ((Prod.mk.inj he₁).2.trans (Prod.mk.inj he₂).2.symm)
            exact partnerA_inj_of_some hM h1m (hb ▸ h2m)
    have hL : Finset.univ ⊆ matchedLeft Mext := by
      intro a _
      refine mem_matchedLeft.mpr ?_
      cases hMa : partnerA M a with
      | none => exact ⟨Sum.inr a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by simp [hMa]⟩⟩
      | some b => exact ⟨Sum.inl b, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by simp [hMa]⟩⟩
    have hR : reqB ⊆ matchedRight Mext := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_union.mp hb with hbI | hbI'
      · obtain ⟨a, _, habM⟩ := h1 b hbI
        have hMa : partnerA M a = some b := (partnerA_eq_some_iff hM).mpr habM
        exact mem_matchedRight.mpr ⟨a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by simp [hMa]⟩⟩
      · obtain ⟨a, _, habM⟩ := h1' b hbI'
        have hMa : partnerA M a = some b := (partnerA_eq_some_iff hM').mpr habM
        exact mem_matchedRight.mpr ⟨a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by simp [hMa]⟩⟩
    exact ⟨⟨Mext, hMext, hL⟩, ⟨Mext, hMext, hR⟩⟩
  · intro ⟨hA, hB⟩
    obtain ⟨Mext, hMext, hSat⟩ := exists_matching_saturating_both hA hB
    obtain ⟨hL, hR⟩ := saturatesBoth_iff.mp hSat
    let M : Finset (A × B) :=
      (Finset.univ.product Finset.univ).filter fun e => (e.1, Sum.inl e.2) ∈ Mext
    have hmemM : ∀ a b, (a, b) ∈ M ↔ (a, Sum.inl b) ∈ Mext := by
      intro a b; simp [M]
    have hM_adj : ∀ a b, (a, b) ∈ M → I.adj (a, b) = true := by
      intro a b hab
      have hH := hMext.1 (a, Sum.inl b) ((hmemM a b).mp hab)
      simp only [robustOneSidedGraph, decide_eq_true_eq] at hH
      rcases hH.1 with hf | hr
      · exact (fJob_eq_some_iff.mp hf).1
      · exact (rJob_eq_some_iff.mp hr).1
    have hM_adj' : ∀ a b, (a, b) ∈ M → I'.adj (a, b) = true := by
      intro a b hab
      have hH := hMext.1 (a, Sum.inl b) ((hmemM a b).mp hab)
      simp only [robustOneSidedGraph, decide_eq_true_eq] at hH
      rcases hH.2 with hf | hr
      · exact (fJob_eq_some_iff.mp hf).1
      · exact (rJob_eq_some_iff.mp hr).1
    have hM : IsMatching I.adj M :=
      ⟨fun e he => hM_adj e.1 e.2 he,
       fun u v₁ v₂ h1 h2 => Sum.inl.inj (hMext.2.1 u _ _ ((hmemM u v₁).mp h1) ((hmemM u v₂).mp h2)),
       fun u₁ u₂ v h1 h2 => hMext.2.2 u₁ u₂ _ ((hmemM u₁ v).mp h1) ((hmemM u₂ v).mp h2)⟩
    have hM' : IsMatching I'.adj M := ⟨fun e he => hM_adj' e.1 e.2 he, hM.2.1, hM.2.2⟩
    refine ⟨M, isRobustPopular_iff.mpr ⟨?_, ?_⟩⟩
    · rw [oneSided_popular_iff hM]
      refine ⟨fun b hb => ?_, fun a => ?_⟩
      · have hbR : Sum.inl b ∈ matchedRight Mext :=
          hR (Finset.mem_image.mpr ⟨b, Finset.mem_union_left _ hb, rfl⟩)
        obtain ⟨a, ha⟩ := mem_matchedRight.mp hbR
        exact ⟨a, hEdge_f a b (hMext.1 _ ha) hb, (hmemM a b).mpr ha⟩
      · obtain ⟨y, hy⟩ := mem_matchedLeft.mp (hL (Finset.mem_univ a))
        have hH := hMext.1 _ hy
        cases y with
        | inl b =>
          have hMa : partnerA M a = some b := (partnerA_eq_some_iff hM).mpr ((hmemM a b).mpr hy)
          simp only [robustOneSidedGraph, decide_eq_true_eq] at hH
          exact hH.1.imp (fun h => hMa.trans h.symm) (fun h => hMa.trans h.symm)
        | inr a' =>
          have hMa : partnerA M a = none := partnerA_eq_none_iff.mpr fun b hab =>
            Sum.inl_ne_inr (hMext.2.1 a _ _ ((hmemM a b).mp hab) hy)
          simp only [robustOneSidedGraph, decide_eq_true_eq] at hH
          exact hH.2.1.imp (fun h => hMa.trans h.symm) (fun h => hMa.trans h.symm)
    · rw [oneSided_popular_iff hM']
      refine ⟨fun b hb => ?_, fun a => ?_⟩
      · have hbR : Sum.inl b ∈ matchedRight Mext :=
          hR (Finset.mem_image.mpr ⟨b, Finset.mem_union_right _ hb, rfl⟩)
        obtain ⟨a, ha⟩ := mem_matchedRight.mp hbR
        exact ⟨a, hEdge_f' a b (hMext.1 _ ha) hb, (hmemM a b).mpr ha⟩
      · obtain ⟨y, hy⟩ := mem_matchedLeft.mp (hL (Finset.mem_univ a))
        have hH := hMext.1 _ hy
        cases y with
        | inl b =>
          have hMa : partnerA M a = some b := (partnerA_eq_some_iff hM').mpr ((hmemM a b).mpr hy)
          simp only [robustOneSidedGraph, decide_eq_true_eq] at hH
          exact hH.2.imp (fun h => hMa.trans h.symm) (fun h => hMa.trans h.symm)
        | inr a' =>
          have hMa : partnerA M a = none := partnerA_eq_none_iff.mpr fun b hab =>
            Sum.inl_ne_inr (hMext.2.1 a _ _ ((hmemM a b).mp hab) hy)
          simp only [robustOneSidedGraph, decide_eq_true_eq] at hH
          exact hH.2.2.imp (fun h => hMa.trans h.symm) (fun h => hMa.trans h.symm)

/-- Non-vacuity witness for Section 4: a non-degenerate 2×3 single-agent perturbation admitting a
robust popular matching. -/
theorem oneSided_standing_nonvacuity :
    ∃ (I I' : OneSidedInstance (Fin 2) (Fin 3)) (M : Finset (Fin 2 × Fin 3)),
      PerturbedAt (0 : Fin 2) I I' ∧ I ≠ I' ∧ IsRobustPopular I I' M ∧ M.card = 2 := by
  obtain ⟨I, I', _, M₂, hpert, _, hrne, _, _, _, hrob, hcard⟩ := case2a_ne_counterexample
  exact ⟨I, I', M₂, hpert, fun h => hrne (h ▸ rfl), hrob, hcard⟩

/-- Edge characterization of `robustOneSidedGraph` at real jobs `Sum.inl b`. -/
theorem robustOneSidedGraph_inl_iff [Fintype A] [Fintype B]
    (I I' : OneSidedInstance A B) (a : A) (b : B) :
    robustOneSidedGraph I I' (a, Sum.inl b) = true ↔
      (I.fJob a = some b ∨ I.rJob a = some b) ∧ (I'.fJob a = some b ∨ I'.rJob a = some b) := by
  classical simp [robustOneSidedGraph]

/-- Edge characterization of `robustOneSidedGraph` at last-resort dummy jobs `Sum.inr a'`. -/
theorem robustOneSidedGraph_inr_iff [Fintype A] [Fintype B]
    (I I' : OneSidedInstance A B) (a a' : A) :
    robustOneSidedGraph I I' (a, Sum.inr a') = true ↔
      a' = a ∧ (I.fJob a = none ∨ I.rJob a = none) ∧ (I'.fJob a = none ∨ I'.rJob a = none) := by
  classical simp [robustOneSidedGraph]

end OneSidedInstance

end Papers.arxiv_2510_25209
