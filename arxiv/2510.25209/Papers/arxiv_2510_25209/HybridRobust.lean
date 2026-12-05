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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2510_25209.TwoSidedCharacterization

/-!
# Section 7: Hybrid Instances and Single-Agent Robust Popularity in `\TwoSd`

This module formalizes the structural reductions of Section 7 (`sec:two-sd-algo`,
`main.tex:424-540`) of Koustav De (`arXiv:2510.25209`), for both pairs `(I, I')` and finite
families `fam : ι → TwoSidedOneTieInstance A B` differing only in the preference list of a single
applicant `a₀ ∈ A`.

## Main definitions

- `IsHybridInstance`, `mkHybridInstance`: hybrid instance `ℋ_e` for a pair `(I, I')` and an edge
  `e = (a₀, b₀)` (`main.tex:440-446`).
- `MultiPerturbedAt`, `IsMultiRobustPopular`, `IsMultiHybridInstance`, `mkMultiHybridInstance`:
  multi-instance extensions (`main.tex:532-537`).

## Main results

- `hybrid_popular_implies_robust` (`lem:hybrid-popular-implies-robust`, `main.tex:449`).
- `robust_implies_hybrid_popular` (`lem:robust-implies-hybrid-popular`, `main.tex:463`).
- `hybrid_edge_equivalence` (`cor:hybrid-edge-equivalence`, `main.tex:476`).
- `unmatched_robust_iff` (`lemma:unmatched-robust`, `main.tex:485`).
- `exists_robustPopular_oneAgent_iff`: exact equivalence reducing single-agent `\RPMTwoSd` to
  checking an unmatched popular matching for `a₀` in `I` or a forced-edge popular matching in
  `mkHybridInstance a₀ b₀ I I'`.
- `multiHybrid_popular_implies_robust`, `multiRobust_implies_hybrid_popular`,
  `multiHybrid_edge_equivalence`, `multiUnmatched_robust_iff`, `exists_multiRobustPopular_iff`:
  multi-instance generalizations powering `thm:multiple-instances` (`main.tex:534-537`).
- `algo2_counterexample`: 5-vertex counterexample showing that lines 1–2 of Algorithm 2
  (`algo:two-side-one-agent`, `main.tex:498-515`) miss a robust popular matching leaving `a₀`
  unmatched whenever line 1 selects a popular matching of `I` that matches `a₀`.
- `hybrid_standing_nonvacuity`: non-degenerate witness for Section 7.
-/

public section

namespace Papers.arxiv_2510_25209

open Cslib.Algorithms.Lean.MaxFlow

namespace TwoSidedOneTieInstance

variable {A B : Type*}

/-! ### 1. Section 7.1: Hybrid Instances for Pairs `(I, I')` (`main.tex:431-479`) -/

/-- A `\TwoSd` instance `H` is a **hybrid instance** `ℋ_e` for `(I, I')` at edge `e = (a₀, b₀)`
(`main.tex:440-446`) if `H` shares the graph of `I`, leaves all applicants `a ≠ a₀` unchanged,
and ranks exactly `P^I ∪ P^{I'}` above `b₀` in `a₀`'s preference list. -/
def IsHybridInstance (a₀ : A) (b₀ : B) (I I' H : TwoSidedOneTieInstance A B) : Prop :=
  H.adj = I.adj ∧
  (∀ a, a ≠ a₀ → H.rankA a = I.rankA a) ∧
  (∀ b, I.adj (a₀, b) = true →
    (H.rankA a₀ b < H.rankA a₀ b₀ ↔
      I.rankA a₀ b < I.rankA a₀ b₀ ∨ I'.rankA a₀ b < I'.rankA a₀ b₀))

/-- Characterization of `IsHybridInstance`. -/
theorem isHybridInstance_iff {a₀ : A} {b₀ : B} {I I' H : TwoSidedOneTieInstance A B} :
    IsHybridInstance a₀ b₀ I I' H ↔
      H.adj = I.adj ∧
      (∀ a, a ≠ a₀ → H.rankA a = I.rankA a) ∧
      (∀ b, I.adj (a₀, b) = true →
        (H.rankA a₀ b < H.rankA a₀ b₀ ↔
          I.rankA a₀ b < I.rankA a₀ b₀ ∨ I'.rankA a₀ b < I'.rankA a₀ b₀)) :=
  Iff.rfl

/-- Canonical computable hybrid instance `ℋ_e` for `(I, I')` at `e = (a₀, b₀)`:
places `P^I ∪ P^{I'}` strictly above `b₀` and all remaining jobs strictly below `b₀`,
preserving `I`'s relative order within each bucket. -/
def mkHybridInstance [DecidableEq A] [DecidableEq B] [Fintype B]
    (a₀ : A) (b₀ : B) (I I' : TwoSidedOneTieInstance A B) : TwoSidedOneTieInstance A B :=
  let K : ℕ := (Finset.univ.sum fun b : B => I.rankA a₀ b) + 1
  { adj := I.adj
    rankA := fun a b =>
      if a = a₀ then
        if I.rankA a₀ b < I.rankA a₀ b₀ ∨ I'.rankA a₀ b < I'.rankA a₀ b₀ then
          I.rankA a₀ b
        else if b = b₀ then
          K
        else
          K + 1 + I.rankA a₀ b
      else I.rankA a b
    strictA := by
      intro a b₁ b₂ h1 h2 heq
      by_cases ha : a = a₀
      · subst ha
        simp only [ite_true] at heq
        have hlt1 : I.rankA a b₁ < K := by
          have hle : I.rankA a b₁ ≤ Finset.univ.sum (fun b : B => I.rankA a b) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b₁)
          dsimp only [K]; omega
        have hlt2 : I.rankA a b₂ < K := by
          have hle : I.rankA a b₂ ≤ Finset.univ.sum (fun b : B => I.rankA a b) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b₂)
          dsimp only [K]; omega
        by_cases c1 : I.rankA a b₁ < I.rankA a b₀ ∨ I'.rankA a b₁ < I'.rankA a b₀
        · simp only [c1, ite_true] at heq
          by_cases c2 : I.rankA a b₂ < I.rankA a b₀ ∨ I'.rankA a b₂ < I'.rankA a b₀
          · simp only [c2, ite_true] at heq; exact I.strictA a b₁ b₂ h1 h2 heq
          · simp only [c2, ite_false] at heq; split_ifs at heq <;> omega
        · simp only [c1, ite_false] at heq
          by_cases c2 : I.rankA a b₂ < I.rankA a b₀ ∨ I'.rankA a b₂ < I'.rankA a b₀
          · simp only [c2, ite_true] at heq; split_ifs at heq <;> omega
          · simp only [c2, ite_false] at heq
            by_cases e1 : b₁ = b₀
            · simp only [e1, ite_true] at heq
              by_cases e2 : b₂ = b₀
              · exact e1.trans e2.symm
              · simp only [e2, ite_false] at heq; omega
            · simp only [e1, ite_false] at heq
              by_cases e2 : b₂ = b₀
              · simp only [e2, ite_true] at heq; omega
              · simp only [e2, ite_false] at heq
                exact I.strictA a b₁ b₂ h1 h2 (by omega)
      · simp only [ha, ite_false] at heq
        exact I.strictA a b₁ b₂ h1 h2 heq }

/-- `mkHybridInstance a₀ b₀ I I'` satisfies `IsHybridInstance a₀ b₀ I I'`. -/
theorem mkHybridInstance_isHybrid [DecidableEq A] [DecidableEq B] [Fintype B]
    (a₀ : A) (b₀ : B) (I I' : TwoSidedOneTieInstance A B) :
    IsHybridInstance a₀ b₀ I I' (mkHybridInstance a₀ b₀ I I') := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a ha
    funext b
    simp [mkHybridInstance, ha]
  · intro b _
    dsimp only [mkHybridInstance]
    simp only [ite_true, lt_irrefl, or_self, ite_false]
    have hlt : I.rankA a₀ b < (Finset.univ.sum fun x : B => I.rankA a₀ x) + 1 := by
      have hle : I.rankA a₀ b ≤ Finset.univ.sum (fun x : B => I.rankA a₀ x) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      omega
    split_ifs with h1 h2
    · exact ⟨fun _ => h1, fun _ => hlt⟩
    · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h h1⟩
    · exact ⟨fun h => by omega, fun h => absurd h h1⟩

private lemma voteA_eq_of_rankA_eq {I J : TwoSidedOneTieInstance A B}
    {M N : Finset (A × B)} {a : A} (h : I.rankA a = J.rankA a) :
    I.voteA M N a = J.voteA M N a := by
  cases hM : partnerA M a with
  | none =>
    cases hN : partnerA N a with
    | none => rw [I.voteA_none_none hM hN, J.voteA_none_none hM hN]
    | some _ => rw [I.voteA_none_some hM hN, J.voteA_none_some hM hN]
  | some b₁ =>
    cases hN : partnerA N a with
    | none => rw [I.voteA_some_none hM hN, J.voteA_some_none hM hN]
    | some b₂ =>
      rw [I.voteA_some_some hM hN, J.voteA_some_some hM hN]
      have h1 : I.rankA a b₁ = J.rankA a b₁ := congrFun h b₁
      have h2 : I.rankA a b₂ = J.rankA a b₂ := congrFun h b₂
      rw [h1, h2]

private lemma voteA_le_of_upperSet_subset {I H : TwoSidedOneTieInstance A B}
    {M N : Finset (A × B)} (hM : IsMatching I.adj M) (hN : IsMatching I.adj N)
    {a₀ : A} {b₀ : B} (hMa₀ : partnerA M a₀ = some b₀)
    (hsub : ∀ b, I.adj (a₀, b) = true →
      I.rankA a₀ b < I.rankA a₀ b₀ → H.rankA a₀ b < H.rankA a₀ b₀)
    (hadjH : H.adj = I.adj) :
    H.voteA M N a₀ ≤ I.voteA M N a₀ := by
  have hb₀adj : I.adj (a₀, b₀) = true := hM.1 (a₀, b₀) ((partnerA_eq_some_iff hM).mp hMa₀)
  cases hNa₀ : partnerA N a₀ with
  | none => rw [H.voteA_some_none hMa₀ hNa₀, I.voteA_some_none hMa₀ hNa₀]
  | some b =>
    have hbadj : I.adj (a₀, b) = true := hN.1 (a₀, b) ((partnerA_eq_some_iff hN).mp hNa₀)
    rw [H.voteA_some_some hMa₀ hNa₀, I.voteA_some_some hMa₀ hNa₀]
    by_cases hbb₀ : b = b₀
    · subst hbb₀; simp
    · have hIneq : I.rankA a₀ b ≠ I.rankA a₀ b₀ := fun heq =>
        hbb₀ (I.strictA a₀ b b₀ hbadj hb₀adj heq)
      have hHneq : H.rankA a₀ b ≠ H.rankA a₀ b₀ := fun heq =>
        hbb₀ (H.strictA a₀ b b₀ (hadjH.symm ▸ hbadj) (hadjH.symm ▸ hb₀adj) heq)
      by_cases hIlt : I.rankA a₀ b < I.rankA a₀ b₀
      · have hHlt : H.rankA a₀ b < H.rankA a₀ b₀ := hsub b hbadj hIlt
        have hInot : ¬ I.rankA a₀ b₀ < I.rankA a₀ b := lt_asymm hIlt
        have hHnot : ¬ H.rankA a₀ b₀ < H.rankA a₀ b := lt_asymm hHlt
        simp [hIlt, hInot, hHlt, hHnot]
      · have hIgt : I.rankA a₀ b₀ < I.rankA a₀ b := by omega
        simp only [hIgt, ite_true]
        split_ifs <;> omega

/-- **Lemma `lem:hybrid-popular-implies-robust`** (`main.tex:449-461`):
if `(I, I')` differ only at applicant `a₀`, `H` is a hybrid instance for `e = (a₀, b₀)`,
`e ∈ M`, and `M` is popular in `H`, then `M` is robust popular for `(I, I')`. -/
theorem hybrid_popular_implies_robust [Fintype A] [Fintype B] {a₀ : A} {b₀ : B}
    {I I' H : TwoSidedOneTieInstance A B} (hp : PerturbedAt a₀ I I')
    (hH : IsHybridInstance a₀ b₀ I I' H) {M : Finset (A × B)}
    (he : (a₀, b₀) ∈ M) (hpopH : H.IsPopular M) : IsRobustPopular I I' M := by
  classical
  obtain ⟨hadjEq, hrankEq⟩ := perturbedAt_iff.mp hp
  obtain ⟨hadjH, hrankH, hcut⟩ := isHybridInstance_iff.mp hH
  obtain ⟨hMH, hmarginH⟩ := H.isPopular_iff.mp hpopH
  have hM : IsMatching I.adj M := hadjH ▸ hMH
  have hM' : IsMatching I'.adj M := hadjEq ▸ hM
  have hMa₀ : partnerA M a₀ = some b₀ := (partnerA_eq_some_iff hM).mpr he
  rw [isRobustPopular_iff]
  constructor
  · rw [I.isPopular_iff]
    refine ⟨hM, fun N hN => ?_⟩
    have hge := hmarginH N (hadjH.symm ▸ hN)
    have hA : ∑ a : A, H.voteA M N a ≤ ∑ a : A, I.voteA M N a := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : a = a₀
      · subst ha
        exact voteA_le_of_upperSet_subset hM hN hMa₀
          (fun b hbadj hlt => (hcut b hbadj).mpr (Or.inl hlt)) hadjH
      · exact le_of_eq (voteA_eq_of_rankA_eq (hrankH a ha))
    rw [H.popMargin_eq_sum] at hge
    rw [I.popMargin_eq_sum]
    omega
  · rw [I'.isPopular_iff]
    refine ⟨hM', fun N hN => ?_⟩
    have hNI : IsMatching I.adj N := hadjEq.symm ▸ hN
    have hge := hmarginH N (hadjH.symm ▸ hNI)
    have hA : ∑ a : A, H.voteA M N a ≤ ∑ a : A, I'.voteA M N a := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : a = a₀
      · subst ha
        exact voteA_le_of_upperSet_subset hM' hN hMa₀
          (fun b hbadj hlt => (hcut b (hadjEq.symm ▸ hbadj)).mpr (Or.inr hlt))
          (hadjH.trans hadjEq)
      · exact le_of_eq (voteA_eq_of_rankA_eq ((hrankH a ha).trans (hrankEq a ha)))
    rw [H.popMargin_eq_sum] at hge
    rw [I'.popMargin_eq_sum]
    omega

/-- **Lemma `lem:robust-implies-hybrid-popular`** (`main.tex:463-472`):
if `(I, I')` differ only at applicant `a₀`, `H` is a hybrid instance for `e = (a₀, b₀)`,
`e ∈ M`, and `M` is robust popular for `(I, I')`, then `M` is popular in `H`. -/
theorem robust_implies_hybrid_popular [Fintype A] [Fintype B] {a₀ : A} {b₀ : B}
    {I I' H : TwoSidedOneTieInstance A B} (hp : PerturbedAt a₀ I I')
    (hH : IsHybridInstance a₀ b₀ I I' H) {M : Finset (A × B)}
    (he : (a₀, b₀) ∈ M) (hrob : IsRobustPopular I I' M) : H.IsPopular M := by
  classical
  obtain ⟨hadjEq, hrankEq⟩ := perturbedAt_iff.mp hp
  obtain ⟨hadjH, hrankH, hcut⟩ := isHybridInstance_iff.mp hH
  obtain ⟨hpopI, hpopI'⟩ := isRobustPopular_iff.mp hrob
  obtain ⟨hMI, hmarginI⟩ := I.isPopular_iff.mp hpopI
  obtain ⟨hMI', hmarginI'⟩ := I'.isPopular_iff.mp hpopI'
  have hMH : IsMatching H.adj M := hadjH.symm ▸ hMI
  have hMa₀ : partnerA M a₀ = some b₀ := (partnerA_eq_some_iff hMI).mpr he
  have hb₀adj : I.adj (a₀, b₀) = true := hMI.1 (a₀, b₀) he
  rw [H.isPopular_iff]
  refine ⟨hMH, fun N hNH => ?_⟩
  have hNI : IsMatching I.adj N := hadjH ▸ hNH
  have hNI' : IsMatching I'.adj N := hadjEq ▸ hNI
  have hsumI_other : ∀ a, a ≠ a₀ → H.voteA M N a = I.voteA M N a :=
    fun a ha => voteA_eq_of_rankA_eq (hrankH a ha)
  have hsumI'_other : ∀ a, a ≠ a₀ → H.voteA M N a = I'.voteA M N a :=
    fun a ha => voteA_eq_of_rankA_eq ((hrankH a ha).trans (hrankEq a ha))
  have hdiffI : H.popMargin M N - I.popMargin M N = H.voteA M N a₀ - I.voteA M N a₀ := by
    rw [H.popMargin_eq_sum, I.popMargin_eq_sum]
    have hsub : ∑ a : A, H.voteA M N a - ∑ a : A, I.voteA M N a =
        ∑ a : A, (H.voteA M N a - I.voteA M N a) := by
      rw [Finset.sum_sub_distrib]
    have hsingle : ∑ a : A, (H.voteA M N a - I.voteA M N a) = H.voteA M N a₀ - I.voteA M N a₀ :=
      Finset.sum_eq_single a₀
        (fun a _ ha => by rw [hsumI_other a ha, sub_self])
        (fun h => absurd (Finset.mem_univ a₀) h)
    omega
  have hdiffI' : H.popMargin M N - I'.popMargin M N = H.voteA M N a₀ - I'.voteA M N a₀ := by
    rw [H.popMargin_eq_sum, I'.popMargin_eq_sum]
    have hsub : ∑ a : A, H.voteA M N a - ∑ a : A, I'.voteA M N a =
        ∑ a : A, (H.voteA M N a - I'.voteA M N a) := by
      rw [Finset.sum_sub_distrib]
    have hsingle : ∑ a : A, (H.voteA M N a - I'.voteA M N a) =
        H.voteA M N a₀ - I'.voteA M N a₀ :=
      Finset.sum_eq_single a₀
        (fun a _ ha => by rw [hsumI'_other a ha, sub_self])
        (fun h => absurd (Finset.mem_univ a₀) h)
    omega
  have hgeI := hmarginI N hNI
  have hgeI' := hmarginI' N hNI'
  cases hNa₀ : partnerA N a₀ with
  | none =>
    rw [H.voteA_some_none hMa₀ hNa₀, I.voteA_some_none hMa₀ hNa₀] at hdiffI
    omega
  | some b =>
    have hbadj : I.adj (a₀, b) = true := hNI.1 (a₀, b) ((partnerA_eq_some_iff hNI).mp hNa₀)
    by_cases hbb₀ : b = b₀
    · subst hbb₀
      rw [H.voteA_some_some hMa₀ hNa₀, I.voteA_some_some hMa₀ hNa₀] at hdiffI
      simp only [lt_irrefl, ite_false] at hdiffI
      omega
    · by_cases hHlt : H.rankA a₀ b < H.rankA a₀ b₀
      · rcases (hcut b hbadj).mp hHlt with hIlt | hI'lt
        · have hHv : H.voteA M N a₀ = -1 := by
            rw [H.voteA_some_some hMa₀ hNa₀]
            simp [hHlt, lt_asymm hHlt]
          have hIv : I.voteA M N a₀ = -1 := by
            rw [I.voteA_some_some hMa₀ hNa₀]
            simp [hIlt, lt_asymm hIlt]
          rw [hHv, hIv] at hdiffI
          omega
        · have hHv : H.voteA M N a₀ = -1 := by
            rw [H.voteA_some_some hMa₀ hNa₀]
            simp [hHlt, lt_asymm hHlt]
          have hI'v : I'.voteA M N a₀ = -1 := by
            rw [I'.voteA_some_some hMa₀ hNa₀]
            simp [hI'lt, lt_asymm hI'lt]
          rw [hHv, hI'v] at hdiffI'
          omega
      · have hHneq : H.rankA a₀ b ≠ H.rankA a₀ b₀ := fun heq =>
          hbb₀ (H.strictA a₀ b b₀ (hadjH.symm ▸ hbadj) (hadjH.symm ▸ hb₀adj) heq)
        have hHgt : H.rankA a₀ b₀ < H.rankA a₀ b := by omega
        have hHv : H.voteA M N a₀ = 1 := by
          rw [H.voteA_some_some hMa₀ hNa₀]
          simp [hHgt]
        have hIle : I.voteA M N a₀ ≤ 1 := by
          rw [I.voteA_some_some hMa₀ hNa₀]
          split_ifs <;> omega
        rw [hHv] at hdiffI
        omega

/-- **Corollary `cor:hybrid-edge-equivalence`** (`main.tex:476-479`):
`(I, I')` admits a robust popular matching containing `e = (a₀, b₀)` if and only if any hybrid
instance `H` for `e` admits a popular matching containing `e`. -/
theorem hybrid_edge_equivalence [Fintype A] [Fintype B] {a₀ : A} {b₀ : B}
    {I I' H : TwoSidedOneTieInstance A B} (hp : PerturbedAt a₀ I I')
    (hH : IsHybridInstance a₀ b₀ I I' H) :
    (∃ M, (a₀, b₀) ∈ M ∧ IsRobustPopular I I' M) ↔ (∃ M, (a₀, b₀) ∈ M ∧ H.IsPopular M) :=
  ⟨fun ⟨M, he, hrob⟩ => ⟨M, he, robust_implies_hybrid_popular hp hH he hrob⟩,
   fun ⟨M, he, hpop⟩ => ⟨M, he, hybrid_popular_implies_robust hp hH he hpop⟩⟩

/-! ### 2. Section 7.2: Unmatched Perturbing Agent (`main.tex:481-492`) -/

/-- **Lemma `lemma:unmatched-robust`** (`main.tex:485-492`):
if `(I, I')` differ only at applicant `a₀` and `a₀` is unmatched in `M`, then `M` is popular in
`I` if and only if `M` is popular in `I'`. -/
theorem unmatched_robust_iff [Fintype A] [Fintype B] {a₀ : A}
    {I I' : TwoSidedOneTieInstance A B} (hp : PerturbedAt a₀ I I')
    {M : Finset (A × B)} (hunm : partnerA M a₀ = none) :
    I.IsPopular M ↔ I'.IsPopular M := by
  classical
  obtain ⟨hadjEq, hrankEq⟩ := perturbedAt_iff.mp hp
  have hmarginEq : ∀ N, I.popMargin M N = I'.popMargin M N := by
    intro N
    rw [I.popMargin_eq_sum, I'.popMargin_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = a₀
    · subst ha
      cases hN : partnerA N a with
      | none => rw [I.voteA_none_none hunm hN, I'.voteA_none_none hunm hN]
      | some _ => rw [I.voteA_none_some hunm hN, I'.voteA_none_some hunm hN]
    · exact voteA_eq_of_rankA_eq (hrankEq a ha)
  simp only [isPopular_iff, hadjEq, hmarginEq]

/-- Complete reduction for single-agent `\RPMTwoSd`: `(I, I')` admits a robust popular matching if
and only if either `I` admits a popular matching leaving `a₀` unmatched, or some incident edge
`e = (a₀, b₀)` is contained in a popular matching of `mkHybridInstance a₀ b₀ I I'`. -/
theorem exists_robustPopular_oneAgent_iff [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {a₀ : A} {I I' : TwoSidedOneTieInstance A B} (hp : PerturbedAt a₀ I I') :
    (∃ M, IsRobustPopular I I' M) ↔
      (∃ M, partnerA M a₀ = none ∧ I.IsPopular M) ∨
      (∃ b₀, I.adj (a₀, b₀) = true ∧
        ∃ M, (a₀, b₀) ∈ M ∧ (mkHybridInstance a₀ b₀ I I').IsPopular M) := by
  constructor
  · rintro ⟨M, hrob⟩
    obtain ⟨hpopI, _⟩ := isRobustPopular_iff.mp hrob
    have hM := (I.isPopular_iff.mp hpopI).1
    cases hMa₀ : partnerA M a₀ with
    | none => exact Or.inl ⟨M, hMa₀, hpopI⟩
    | some b₀ =>
      have he : (a₀, b₀) ∈ M := (partnerA_eq_some_iff hM).mp hMa₀
      exact Or.inr ⟨b₀, hM.1 _ he, M, he,
        robust_implies_hybrid_popular hp (mkHybridInstance_isHybrid a₀ b₀ I I') he hrob⟩
  · rintro (⟨M, hunm, hpopI⟩ | ⟨b₀, _, M, he, hpopH⟩)
    · exact ⟨M, isRobustPopular_iff.mpr ⟨hpopI, (unmatched_robust_iff hp hunm).mp hpopI⟩⟩
    · exact ⟨M, hybrid_popular_implies_robust hp (mkHybridInstance_isHybrid a₀ b₀ I I') he hpopH⟩

/-! ### 3. Section 7.4: Extension to Multiple Instances (`main.tex:530-539`) -/

/-- A family of `\TwoSd` instances `fam : ι → TwoSidedOneTieInstance A B` shares the same
underlying graph and differs only in the preferences of a single applicant `a₀`. -/
def MultiPerturbedAt {ι : Type*} (a₀ : A) (fam : ι → TwoSidedOneTieInstance A B) : Prop :=
  ∀ i j : ι, PerturbedAt a₀ (fam i) (fam j)

/-- Characterization of `MultiPerturbedAt`. -/
theorem multiPerturbedAt_iff {ι : Type*} {a₀ : A} {fam : ι → TwoSidedOneTieInstance A B} :
    MultiPerturbedAt a₀ fam ↔ ∀ i j : ι, PerturbedAt a₀ (fam i) (fam j) :=
  Iff.rfl

/-- A matching `M` is **robust popular** across a family `fam` if it is popular in every instance
`fam i` (`main.tex:536`). -/
def IsMultiRobustPopular {ι : Type*} [Fintype A] [Fintype B]
    (fam : ι → TwoSidedOneTieInstance A B) (M : Finset (A × B)) : Prop :=
  ∀ i : ι, (fam i).IsPopular M

/-- Characterization of `IsMultiRobustPopular`. -/
theorem isMultiRobustPopular_iff {ι : Type*} [Fintype A] [Fintype B]
    {fam : ι → TwoSidedOneTieInstance A B} {M : Finset (A × B)} :
    IsMultiRobustPopular fam M ↔ ∀ i : ι, (fam i).IsPopular M :=
  Iff.rfl

/-- A `\TwoSd` instance `H` is a **generalized hybrid instance** for a family `fam` rooted at
index `i₀` and edge `e = (a₀, b₀)` (`main.tex:532`) if `H` shares the graph of `fam i₀`, leaves
every applicant `a ≠ a₀` unchanged, and ranks above `b₀` exactly those jobs preferred to `b₀` in
at least one `fam i`. -/
def IsMultiHybridInstance {ι : Type*} (i₀ : ι) (a₀ : A) (b₀ : B)
    (fam : ι → TwoSidedOneTieInstance A B) (H : TwoSidedOneTieInstance A B) : Prop :=
  H.adj = (fam i₀).adj ∧
  (∀ a, a ≠ a₀ → H.rankA a = (fam i₀).rankA a) ∧
  (∀ b, (fam i₀).adj (a₀, b) = true →
    (H.rankA a₀ b < H.rankA a₀ b₀ ↔ ∃ i : ι, (fam i).rankA a₀ b < (fam i).rankA a₀ b₀))

/-- Characterization of `IsMultiHybridInstance`. -/
theorem isMultiHybridInstance_iff {ι : Type*} {i₀ : ι} {a₀ : A} {b₀ : B}
    {fam : ι → TwoSidedOneTieInstance A B} {H : TwoSidedOneTieInstance A B} :
    IsMultiHybridInstance i₀ a₀ b₀ fam H ↔
      H.adj = (fam i₀).adj ∧
      (∀ a, a ≠ a₀ → H.rankA a = (fam i₀).rankA a) ∧
      (∀ b, (fam i₀).adj (a₀, b) = true →
        (H.rankA a₀ b < H.rankA a₀ b₀ ↔ ∃ i : ι, (fam i).rankA a₀ b < (fam i).rankA a₀ b₀)) := by
  exact Iff.rfl

/-- Canonical computable generalized hybrid instance for a finite nonempty family
`fam : Fin k → TwoSidedOneTieInstance A B` (`0 < k`) at edge `e = (a₀, b₀)`. -/
def mkMultiHybridInstance [DecidableEq A] [DecidableEq B] [Fintype B]
    {k : ℕ} (hk : 0 < k) (a₀ : A) (b₀ : B)
    (fam : Fin k → TwoSidedOneTieInstance A B) : TwoSidedOneTieInstance A B :=
  let I₀ := fam ⟨0, hk⟩
  let K : ℕ := (Finset.univ.sum fun b : B => I₀.rankA a₀ b) + 1
  { adj := I₀.adj
    rankA := fun a b =>
      if a = a₀ then
        if ∃ i : Fin k, (fam i).rankA a₀ b < (fam i).rankA a₀ b₀ then
          I₀.rankA a₀ b
        else if b = b₀ then
          K
        else
          K + 1 + I₀.rankA a₀ b
      else I₀.rankA a b
    strictA := by
      intro a b₁ b₂ h1 h2 heq
      by_cases ha : a = a₀
      · subst ha
        simp only [ite_true] at heq
        have hlt1 : I₀.rankA a b₁ < K := by
          have hle : I₀.rankA a b₁ ≤ Finset.univ.sum (fun b : B => I₀.rankA a b) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b₁)
          dsimp only [K]; omega
        have hlt2 : I₀.rankA a b₂ < K := by
          have hle : I₀.rankA a b₂ ≤ Finset.univ.sum (fun b : B => I₀.rankA a b) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b₂)
          dsimp only [K]; omega
        by_cases c1 : ∃ i : Fin k, (fam i).rankA a b₁ < (fam i).rankA a b₀
        · simp only [c1, ite_true] at heq
          by_cases c2 : ∃ i : Fin k, (fam i).rankA a b₂ < (fam i).rankA a b₀
          · simp only [c2, ite_true] at heq; exact I₀.strictA a b₁ b₂ h1 h2 heq
          · simp only [c2, ite_false] at heq; split_ifs at heq <;> omega
        · simp only [c1, ite_false] at heq
          by_cases c2 : ∃ i : Fin k, (fam i).rankA a b₂ < (fam i).rankA a b₀
          · simp only [c2, ite_true] at heq; split_ifs at heq <;> omega
          · simp only [c2, ite_false] at heq
            by_cases e1 : b₁ = b₀
            · simp only [e1, ite_true] at heq
              by_cases e2 : b₂ = b₀
              · exact e1.trans e2.symm
              · simp only [e2, ite_false] at heq; omega
            · simp only [e1, ite_false] at heq
              by_cases e2 : b₂ = b₀
              · simp only [e2, ite_true] at heq; omega
              · simp only [e2, ite_false] at heq
                exact I₀.strictA a b₁ b₂ h1 h2 (by omega)
      · simp only [ha, ite_false] at heq
        exact I₀.strictA a b₁ b₂ h1 h2 heq }

/-- `mkMultiHybridInstance hk a₀ b₀ fam` satisfies `IsMultiHybridInstance ⟨0, hk⟩ a₀ b₀ fam`. -/
theorem mkMultiHybridInstance_isMultiHybrid [DecidableEq A] [DecidableEq B] [Fintype B]
    {k : ℕ} (hk : 0 < k) (a₀ : A) (b₀ : B) (fam : Fin k → TwoSidedOneTieInstance A B) :
    IsMultiHybridInstance ⟨0, hk⟩ a₀ b₀ fam (mkMultiHybridInstance hk a₀ b₀ fam) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a ha
    funext b
    simp [mkMultiHybridInstance, ha]
  · intro b _
    dsimp only [mkMultiHybridInstance]
    have hno : ¬ ∃ i : Fin k, (fam i).rankA a₀ b₀ < (fam i).rankA a₀ b₀ := by
      rintro ⟨i, hi⟩; exact lt_irrefl _ hi
    simp only [ite_true, hno, ite_false]
    have hlt : (fam ⟨0, hk⟩).rankA a₀ b <
        (Finset.univ.sum fun x : B => (fam ⟨0, hk⟩).rankA a₀ x) + 1 := by
      have hle : (fam ⟨0, hk⟩).rankA a₀ b ≤
          Finset.univ.sum (fun x : B => (fam ⟨0, hk⟩).rankA a₀ x) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      omega
    split_ifs with h1 h2
    · exact ⟨fun _ => h1, fun _ => hlt⟩
    · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h h1⟩
    · exact ⟨fun h => by omega, fun h => absurd h h1⟩

/-- Multi-instance generalization of `lem:hybrid-popular-implies-robust` (`main.tex:532`). -/
theorem multiHybrid_popular_implies_robust {ι : Type*} [Fintype A] [Fintype B]
    {i₀ : ι} {a₀ : A} {b₀ : B} {fam : ι → TwoSidedOneTieInstance A B}
    {H : TwoSidedOneTieInstance A B} (hp : MultiPerturbedAt a₀ fam)
    (hH : IsMultiHybridInstance i₀ a₀ b₀ fam H) {M : Finset (A × B)}
    (he : (a₀, b₀) ∈ M) (hpopH : H.IsPopular M) : IsMultiRobustPopular fam M := by
  classical
  obtain ⟨hadjH, hrankH, hcut⟩ := hH
  obtain ⟨hMH, hmarginH⟩ := H.isPopular_iff.mp hpopH
  have hM0 : IsMatching (fam i₀).adj M := hadjH ▸ hMH
  have hMa₀ : partnerA M a₀ = some b₀ := (partnerA_eq_some_iff hM0).mpr he
  rw [isMultiRobustPopular_iff]
  intro i
  obtain ⟨hadjEq, hrankEq⟩ := perturbedAt_iff.mp (hp i₀ i)
  have hMi : IsMatching (fam i).adj M := hadjEq ▸ hM0
  rw [(fam i).isPopular_iff]
  refine ⟨hMi, fun N hNi => ?_⟩
  have hN0 : IsMatching (fam i₀).adj N := hadjEq.symm ▸ hNi
  have hge := hmarginH N (hadjH.symm ▸ hN0)
  have hA : ∑ a : A, H.voteA M N a ≤ ∑ a : A, (fam i).voteA M N a := by
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a = a₀
    · subst ha
      exact voteA_le_of_upperSet_subset hMi hNi hMa₀
        (fun b hbadj hlt => (hcut b (hadjEq.symm ▸ hbadj)).mpr ⟨i, hlt⟩)
        (hadjH.trans hadjEq)
    · exact le_of_eq (voteA_eq_of_rankA_eq ((hrankH a ha).trans (hrankEq a ha)))
  rw [H.popMargin_eq_sum] at hge
  rw [(fam i).popMargin_eq_sum]
  omega

/-- Multi-instance generalization of `lem:robust-implies-hybrid-popular` (`main.tex:532`). -/
theorem multiRobust_implies_hybrid_popular {ι : Type*} [Fintype A] [Fintype B]
    {i₀ : ι} {a₀ : A} {b₀ : B} {fam : ι → TwoSidedOneTieInstance A B}
    {H : TwoSidedOneTieInstance A B} (hp : MultiPerturbedAt a₀ fam)
    (hH : IsMultiHybridInstance i₀ a₀ b₀ fam H) {M : Finset (A × B)}
    (he : (a₀, b₀) ∈ M) (hrob : IsMultiRobustPopular fam M) : H.IsPopular M := by
  classical
  obtain ⟨hadjH, hrankH, hcut⟩ := hH
  have hpop0 : (fam i₀).IsPopular M := (isMultiRobustPopular_iff.mp hrob) i₀
  obtain ⟨hM0, hmargin0⟩ := (fam i₀).isPopular_iff.mp hpop0
  have hMH : IsMatching H.adj M := hadjH.symm ▸ hM0
  have hMa₀ : partnerA M a₀ = some b₀ := (partnerA_eq_some_iff hM0).mpr he
  have hb₀adj : (fam i₀).adj (a₀, b₀) = true := hM0.1 (a₀, b₀) he
  rw [H.isPopular_iff]
  refine ⟨hMH, fun N hNH => ?_⟩
  have hN0 : IsMatching (fam i₀).adj N := hadjH ▸ hNH
  have hdiff : ∀ i : ι, H.popMargin M N - (fam i).popMargin M N =
      H.voteA M N a₀ - (fam i).voteA M N a₀ := by
    intro i
    obtain ⟨_, hrankEq⟩ := perturbedAt_iff.mp (hp i₀ i)
    rw [H.popMargin_eq_sum, (fam i).popMargin_eq_sum]
    have hsub : ∑ a : A, H.voteA M N a - ∑ a : A, (fam i).voteA M N a =
        ∑ a : A, (H.voteA M N a - (fam i).voteA M N a) := by
      rw [Finset.sum_sub_distrib]
    have hsingle : ∑ a : A, (H.voteA M N a - (fam i).voteA M N a) =
        H.voteA M N a₀ - (fam i).voteA M N a₀ :=
      Finset.sum_eq_single a₀
        (fun a _ ha => by
          rw [voteA_eq_of_rankA_eq ((hrankH a ha).trans (hrankEq a ha)), sub_self])
        (fun h => absurd (Finset.mem_univ a₀) h)
    omega
  have hge0 := hmargin0 N hN0
  cases hNa₀ : partnerA N a₀ with
  | none =>
    have hd := hdiff i₀
    rw [H.voteA_some_none hMa₀ hNa₀, (fam i₀).voteA_some_none hMa₀ hNa₀] at hd
    omega
  | some b =>
    have hbadj : (fam i₀).adj (a₀, b) = true := hN0.1 (a₀, b) ((partnerA_eq_some_iff hN0).mp hNa₀)
    by_cases hbb₀ : b = b₀
    · subst hbb₀
      have hd := hdiff i₀
      rw [H.voteA_some_some hMa₀ hNa₀, (fam i₀).voteA_some_some hMa₀ hNa₀] at hd
      simp only [lt_irrefl, ite_false] at hd
      omega
    · by_cases hHlt : H.rankA a₀ b < H.rankA a₀ b₀
      · obtain ⟨i, hilt⟩ := (hcut b hbadj).mp hHlt
        obtain ⟨hadjEq, _⟩ := perturbedAt_iff.mp (hp i₀ i)
        have hpopi := (isMultiRobustPopular_iff.mp hrob) i
        have hgei := ((fam i).isPopular_iff.mp hpopi).2 N (hadjEq ▸ hN0)
        have hHv : H.voteA M N a₀ = -1 := by
          rw [H.voteA_some_some hMa₀ hNa₀]
          simp [hHlt, lt_asymm hHlt]
        have hiv : (fam i).voteA M N a₀ = -1 := by
          rw [(fam i).voteA_some_some hMa₀ hNa₀]
          simp [hilt, lt_asymm hilt]
        have hd := hdiff i
        rw [hHv, hiv] at hd
        omega
      · have hHneq : H.rankA a₀ b ≠ H.rankA a₀ b₀ := fun heq =>
          hbb₀ (H.strictA a₀ b b₀ (hadjH.symm ▸ hbadj) (hadjH.symm ▸ hb₀adj) heq)
        have hHgt : H.rankA a₀ b₀ < H.rankA a₀ b := by omega
        have hHv : H.voteA M N a₀ = 1 := by
          rw [H.voteA_some_some hMa₀ hNa₀]
          simp [hHgt]
        have h0le : (fam i₀).voteA M N a₀ ≤ 1 := by
          rw [(fam i₀).voteA_some_some hMa₀ hNa₀]
          split_ifs <;> omega
        have hd := hdiff i₀
        rw [hHv] at hd
        omega

/-- Multi-instance generalization of `cor:hybrid-edge-equivalence`. -/
theorem multiHybrid_edge_equivalence {ι : Type*} [Fintype A] [Fintype B]
    {i₀ : ι} {a₀ : A} {b₀ : B} {fam : ι → TwoSidedOneTieInstance A B}
    {H : TwoSidedOneTieInstance A B} (hp : MultiPerturbedAt a₀ fam)
    (hH : IsMultiHybridInstance i₀ a₀ b₀ fam H) :
    (∃ M, (a₀, b₀) ∈ M ∧ IsMultiRobustPopular fam M) ↔ (∃ M, (a₀, b₀) ∈ M ∧ H.IsPopular M) :=
  ⟨fun ⟨M, he, hrob⟩ => ⟨M, he, multiRobust_implies_hybrid_popular hp hH he hrob⟩,
   fun ⟨M, he, hpop⟩ => ⟨M, he, multiHybrid_popular_implies_robust hp hH he hpop⟩⟩

/-- Multi-instance generalization of `lemma:unmatched-robust`. -/
theorem multiUnmatched_robust_iff {ι : Type*} [Fintype A] [Fintype B]
    {i₀ : ι} {a₀ : A} {fam : ι → TwoSidedOneTieInstance A B}
    (hp : MultiPerturbedAt a₀ fam) {M : Finset (A × B)} (hunm : partnerA M a₀ = none) :
    IsMultiRobustPopular fam M ↔ (fam i₀).IsPopular M :=
  ⟨fun h => (isMultiRobustPopular_iff.mp h) i₀,
   fun h0 => isMultiRobustPopular_iff.mpr fun i => (unmatched_robust_iff (hp i₀ i) hunm).mp h0⟩

/-- Complete reduction for multi-instance single-agent `\RPMTwoSd` (`main.tex:534-537`):
a finite nonempty family `fam` differing only at `a₀` admits a robust popular matching iff
either `fam 0` admits a popular matching leaving `a₀` unmatched, or some incident edge `(a₀, b₀)`
belongs to a popular matching of `mkMultiHybridInstance hk a₀ b₀ fam`. -/
theorem exists_multiRobustPopular_iff [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {k : ℕ} (hk : 0 < k) {a₀ : A} {fam : Fin k → TwoSidedOneTieInstance A B}
    (hp : MultiPerturbedAt a₀ fam) :
    (∃ M, IsMultiRobustPopular fam M) ↔
      (∃ M, partnerA M a₀ = none ∧ (fam ⟨0, hk⟩).IsPopular M) ∨
      (∃ b₀, (fam ⟨0, hk⟩).adj (a₀, b₀) = true ∧
        ∃ M, (a₀, b₀) ∈ M ∧ (mkMultiHybridInstance hk a₀ b₀ fam).IsPopular M) := by
  constructor
  · rintro ⟨M, hrob⟩
    have hpop0 := (isMultiRobustPopular_iff.mp hrob) ⟨0, hk⟩
    have hM0 := ((fam ⟨0, hk⟩).isPopular_iff.mp hpop0).1
    cases hMa₀ : partnerA M a₀ with
    | none => exact Or.inl ⟨M, hMa₀, hpop0⟩
    | some b₀ =>
      have he : (a₀, b₀) ∈ M := (partnerA_eq_some_iff hM0).mp hMa₀
      exact Or.inr ⟨b₀, hM0.1 _ he, M, he,
        multiRobust_implies_hybrid_popular hp (mkMultiHybridInstance_isMultiHybrid hk a₀ b₀ fam)
          he hrob⟩
  · rintro (⟨M, hunm, hpop0⟩ | ⟨b₀, _, M, he, hpopH⟩)
    · exact ⟨M, (multiUnmatched_robust_iff hp hunm).mpr hpop0⟩
    · exact ⟨M, multiHybrid_popular_implies_robust hp
        (mkMultiHybridInstance_isMultiHybrid hk a₀ b₀ fam) he hpopH⟩

/-! ### 4. Counterexample to Lines 1–2 of Algorithm 2 (`main.tex:498-515`) -/

/-- **Counterexample to lines 1–2 of Algorithm 2** (`algo:two-side-one-agent`, `main.tex:498-515`):
on a 5-vertex `\TwoSd` instance `(I, I')` differing only at `a₀ = 0`:
- `M₁ = {(0, 0), (2, 1)}` is popular in `I` and matches `a₀` (so if line 1 picks `M₁`, line 2
  fails);
- NO robust popular matching of `(I, I')` matches `a₀` (so the `for` loop on lines 5–9 fails for
  every edge incident to `a₀`);
- yet `M₂ = {(1, 0), (2, 1)}` leaves `a₀` unmatched and IS robust popular for `(I, I')`. -/
theorem algo2_counterexample :
    ∃ (I I' : TwoSidedOneTieInstance (Fin 3) (Fin 2)) (M₁ M₂ : Finset (Fin 3 × Fin 2)),
      PerturbedAt (0 : Fin 3) I I' ∧
      I.IsPopular M₁ ∧
      partnerA M₁ 0 ≠ none ∧
      (∀ M, IsRobustPopular I I' M → partnerA M 0 = none) ∧
      partnerA M₂ 0 = none ∧
      IsRobustPopular I I' M₂ ∧
      M₂.card = 2 := by
  let adjG : Fin 3 × Fin 2 → Bool := fun e => decide (¬ (e.1.val = 2 ∧ e.2.val = 0))
  let rankI : Fin 3 → Fin 2 → ℕ := fun _ b => b.val
  let rankI' : Fin 3 → Fin 2 → ℕ := fun a b =>
    if a.val = 0 then (if b.val = 1 then 0 else 1) else b.val
  let I : TwoSidedOneTieInstance (Fin 3) (Fin 2) :=
    { adj := adjG
      rankA := rankI
      strictA := by decide }
  let I' : TwoSidedOneTieInstance (Fin 3) (Fin 2) :=
    { adj := adjG
      rankA := rankI'
      strictA := by decide }
  let M₁ : Finset (Fin 3 × Fin 2) := {(0, 0), (2, 1)}
  let M₂ : Finset (Fin 3 × Fin 2) := {(1, 0), (2, 1)}
  have hpert : PerturbedAt (0 : Fin 3) I I' :=
    perturbedAt_iff.mpr ⟨rfl, fun a ha => by
      funext b
      fin_cases a
      · exact absurd rfl ha
      · rfl
      · rfl⟩
  have hM₁ : IsMatching I.adj M₁ := by decide
  have hM₂ : IsMatching I.adj M₂ := by decide
  have hpopM₁ : I.IsPopular M₁ := by
    rw [twoSided_popular_iff_exists_threeLevelWitness]
    refine ⟨fun _ => ⟨0, by omega⟩, isThreeLevelWitness_iff.mpr ⟨hM₁, ?_, ?_, ?_⟩⟩
    · intro b hb
      fin_cases b
      · change partnerB M₁ 0 = none at hb
        exact absurd ((partnerB_eq_some_iff hM₁).mpr (by decide : ((0 : Fin 3), 0) ∈ M₁))
          (by rw [hb]; decide)
      · change partnerB M₁ 1 = none at hb
        exact absurd ((partnerB_eq_some_iff hM₁).mpr (by decide : ((2 : Fin 3), 1) ∈ M₁))
          (by rw [hb]; decide)
    · intro _ _ _ _; rfl
    · intro a b₀ hab₀ b hadj
      fin_cases a <;> fin_cases b₀ <;> fin_cases b <;> simp [I, adjG, rankI, M₁] at hab₀ hadj ⊢
  have hpopM₂ : I.IsPopular M₂ := by
    rw [twoSided_popular_iff_exists_threeLevelWitness]
    refine ⟨fun _ => ⟨0, by omega⟩, isThreeLevelWitness_iff.mpr ⟨hM₂, ?_, ?_, ?_⟩⟩
    · intro b hb
      fin_cases b
      · change partnerB M₂ 0 = none at hb
        exact absurd ((partnerB_eq_some_iff hM₂).mpr (by decide : ((1 : Fin 3), 0) ∈ M₂))
          (by rw [hb]; decide)
      · change partnerB M₂ 1 = none at hb
        exact absurd ((partnerB_eq_some_iff hM₂).mpr (by decide : ((2 : Fin 3), 1) ∈ M₂))
          (by rw [hb]; decide)
    · intro _ _ _ _; rfl
    · intro a b₀ hab₀ b hadj
      fin_cases a <;> fin_cases b₀ <;> fin_cases b <;> simp [I, adjG, rankI, M₂] at hab₀ hadj ⊢
  have hunmM₂ : partnerA M₂ 0 = none := partnerA_eq_none_iff.mpr (by decide)
  have hrobM₂ : IsRobustPopular I I' M₂ :=
    isRobustPopular_iff.mpr ⟨hpopM₂, (unmatched_robust_iff hpert hunmM₂).mp hpopM₂⟩
  have hnoMatch0 : ∀ M, IsRobustPopular I I' M → partnerA M 0 = none := by
    intro M hrob
    obtain ⟨hpopI, hpopI'⟩ := isRobustPopular_iff.mp hrob
    obtain ⟨ℓ, hwit⟩ := twoSided_popular_iff_exists_threeLevelWitness.mp hpopI
    obtain ⟨ℓ', hwit'⟩ := twoSided_popular_iff_exists_threeLevelWitness.mp hpopI'
    obtain ⟨hM, hUnmB, hUnmA, hMatch⟩ := isThreeLevelWitness_iff.mp hwit
    obtain ⟨_, hUnmB', hUnmA', hMatch'⟩ := isThreeLevelWitness_iff.mp hwit'
    cases hM0 : partnerA M 0 with
    | none => rfl
    | some b₀ =>
      have h0b₀ : (0, b₀) ∈ M := (partnerA_eq_some_iff hM).mp hM0
      fin_cases b₀
      · -- `(0, 0) ∈ M`: use `I'` where `0` prefers `1` over `0`, forcing `ℓ'(1) < ℓ'(0)`.
        have hlt' : (ℓ' 1).val < (ℓ' 0).val :=
          (hMatch' 0 0 h0b₀ 1 (by decide)).1 (by decide)
        -- `a = 1` cannot be matched to `0` (already matched to `0`).
        cases hM1 : partnerA M 1 with
        | none =>
          have h0zero : (ℓ' 0).val = 0 := hUnmA' 1 hM1 0 (by decide)
          omega
        | some b₁ =>
          have h1b₁ : (1, b₁) ∈ M := (partnerA_eq_some_iff hM).mp hM1
          fin_cases b₁
          · exact absurd (hM.2.2 0 1 0 h0b₀ h1b₁) (by decide)
          · -- `(1, 1) ∈ M`: `a = 1` prefers `0` over `1` in `I'`, forcing `ℓ'(0) < ℓ'(1)`.
            have hlt1' : (ℓ' 0).val < (ℓ' 1).val :=
              (hMatch' 1 1 h1b₁ 0 (by decide)).1 (by decide)
            omega
      · -- `(0, 1) ∈ M`: use `I` where `0` prefers `0` over `1`, forcing `ℓ(0) < ℓ(1)`.
        have hlt : (ℓ 0).val < (ℓ 1).val :=
          (hMatch 0 1 h0b₀ 0 (by decide)).1 (by decide)
        -- `a = 2` has only neighbor `1`, already matched to `0`, so `a = 2` is unmatched!
        have hM2 : partnerA M 2 = none := partnerA_eq_none_iff.mpr fun b hb => by
          have hadj2 := hM.1 (2, b) hb
          fin_cases b
          · simp [I, adjG] at hadj2
          · exact absurd (hM.2.2 0 2 1 h0b₀ hb) (by decide)
        have h1zero : (ℓ 1).val = 0 := hUnmA 2 hM2 1 (by decide)
        omega
  have hM₁0 : partnerA M₁ 0 ≠ none := by
    rw [(partnerA_eq_some_iff hM₁).mpr (by decide : ((0 : Fin 3), 0) ∈ M₁)]
    decide
  exact ⟨I, I', M₁, M₂, hpert, hpopM₁, hM₁0, hnoMatch0, hunmM₂, hrobM₂, by decide⟩

/-- Non-vacuity witness for Section 7: a non-degenerate single-agent perturbation with a robust
popular matching containing an edge incident to `a₀`, verified via its hybrid instance. -/
theorem hybrid_standing_nonvacuity :
    ∃ (I I' : TwoSidedOneTieInstance (Fin 2) (Fin 2)) (M : Finset (Fin 2 × Fin 2)),
      PerturbedAt (0 : Fin 2) I I' ∧ I ≠ I' ∧
      ((0 : Fin 2), (0 : Fin 2)) ∈ M ∧
      (mkHybridInstance 0 0 I I').IsPopular M ∧
      IsRobustPopular I I' M ∧ M.card = 2 := by
  let rankI : Fin 2 → Fin 2 → ℕ := fun a b =>
    if a.val = 1 then (if b.val = 1 then 0 else 1) else b.val
  let rankI' : Fin 2 → Fin 2 → ℕ := fun a b =>
    if a.val = 0 then (if b.val = 1 then 0 else 1) else rankI a b
  let I : TwoSidedOneTieInstance (Fin 2) (Fin 2) :=
    { adj := fun _ => true
      rankA := rankI
      strictA := by decide }
  let I' : TwoSidedOneTieInstance (Fin 2) (Fin 2) :=
    { adj := fun _ => true
      rankA := rankI'
      strictA := by decide }
  let M : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  have hpert : PerturbedAt (0 : Fin 2) I I' :=
    perturbedAt_iff.mpr ⟨rfl, fun a ha => by
      funext b
      fin_cases a
      · exact absurd rfl ha
      · rfl⟩
  have hne : I ≠ I' := fun h => by
    have h0 : I.rankA 0 0 = I'.rankA 0 0 := by rw [h]
    simp [I, I', rankI, rankI'] at h0
  have hM : IsMatching I.adj M := by decide
  have hpopH : (mkHybridInstance 0 0 I I').IsPopular M := by
    rw [twoSided_popular_iff_exists_threeLevelWitness]
    let ℓ : Fin 2 → Fin 3 := fun b => if b.val = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    refine ⟨ℓ, isThreeLevelWitness_iff.mpr ⟨hM, ?_, ?_, ?_⟩⟩
    · intro b hb
      fin_cases b
      · change partnerB M 0 = none at hb
        exact absurd ((partnerB_eq_some_iff hM).mpr (by decide : ((0 : Fin 2), 0) ∈ M))
          (by rw [hb]; decide)
      · change partnerB M 1 = none at hb
        exact absurd ((partnerB_eq_some_iff hM).mpr (by decide : ((1 : Fin 2), 1) ∈ M))
          (by rw [hb]; decide)
    · intro a ha
      fin_cases a
      · change partnerA M 0 = none at ha
        exact absurd ((partnerA_eq_some_iff hM).mpr (by decide : ((0 : Fin 2), 0) ∈ M))
          (by rw [ha]; decide)
      · change partnerA M 1 = none at ha
        exact absurd ((partnerA_eq_some_iff hM).mpr (by decide : ((1 : Fin 2), 1) ∈ M))
          (by rw [ha]; decide)
    · intro a b₀ hab₀ b _
      fin_cases a <;> fin_cases b₀ <;> fin_cases b <;>
        simp [mkHybridInstance, I, I', rankI, rankI', ℓ, M] at hab₀ ⊢
  exact ⟨I, I', M, hpert, hne, by decide, hpopH,
    hybrid_popular_implies_robust hpert (mkHybridInstance_isHybrid 0 0 I I') (by decide) hpopH,
    by decide⟩

end TwoSidedOneTieInstance

end Papers.arxiv_2510_25209
