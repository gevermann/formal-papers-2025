module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.WithReplacementAS
public import Papers.arxiv_2507_14626.WithReplacementGrowingAS
public import Papers.arxiv_2507_14626.HypergeometricApprox

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Almost Sure Convergence for Elephant Random Walks Sampled without Replacement

Formalizes the conditional expectation identity `\eqref{X_{n+1}_cond_exp_without_replacement}` and
the strong laws of large numbers for the without-replacement multiple-extraction elephant random
walk (`\S\ref{subsec:without_results}` and `\S\ref{subsec:proofs_without}`): Theorem 4.9 for
constant sample size `k`, Theorem 4.10 for
growing sample size `k(n)`, and the remark that `k(n) = \Theta(n^\alpha)` (`0 < \alpha < 1/2`)
satisfies Criterion `\eqref{series_convergence_criterion_8}`.

## Main declarations

* `Papers.arxiv_2507_14626.condExp_step_withoutReplacement`: conditional expectation identity
  `\mathbb{E}[X_{n+1} \mid \mathcal{F}_n] = F_n(S_n / n)`
  (`\eqref{X_{n+1}_cond_exp_without_replacement}`).
* `Papers.arxiv_2507_14626.thm_main_5`, `Papers.arxiv_2507_14626.thm_main_5_of_criteria`:
  Theorem 4.9, almost sure convergence for constant sample size `k`.
* `Papers.arxiv_2507_14626.thm_main_6`, `Papers.arxiv_2507_14626.thm_main_6_of_criteria`:
  Theorem 4.10, almost sure convergence for growing sample size `k(n)`.
* `Papers.arxiv_2507_14626.criterion_8_of_isTheta_rpow`: remark after Theorem 4.10 verifying
  Criterion `\eqref{series_convergence_criterion_8}` for `k(n) = \Theta(n^\alpha)`
  (`0 < \alpha < 1/2`).

## Source correspondence

* `Revision_first_draft.tex`:
  - `\eqref{X_{n+1}_cond_exp_without_replacement}`: `condExp_step_withoutReplacement`.
  - `\label{thm:main_5}`, `\eqref{sa_4}`,
    `\eqref{epsilon_delta_without_replacement_constant_size}`:
    `thm_main_5`, `thm_main_5_of_criteria`.
  - `\label{thm:main_6}`, `\eqref{series_convergence_criterion_8}`, `\eqref{sa_5}`,
    `\eqref{delta_{n,1},delta_{n,2}}`: `thm_main_6`, `thm_main_6_of_criteria`.
  - Remark after `\label{thm:main_6}`: `criterion_8_of_isTheta_rpow`.

## Formalization notes

None in this module; all claims are verified under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Combinatorial Injective-Tuple Counting and Conditional Expectation -/

private lemma mul_choose_pred (a i : ℕ) (hi : 1 ≤ i) :
    a * (a - 1).choose (i - 1) = i * a.choose i := by
  rcases a with _ | a'
  · simp [Nat.choose_eq_zero_of_lt (by omega : 0 < i)]
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simpa [Nat.succ_sub_one, Nat.mul_comm] using Nat.add_one_mul_choose_eq a' i'

private lemma card_piFinset_inj_filter_count :
    ∀ (m : ℕ) {A B : Finset ℕ}, Disjoint A B → ∀ i : ℕ, i ≤ m →
      (((Fintype.piFinset fun _ : Fin m ↦ A ∪ B).filter Function.Injective).filter
        (fun u : Fin m → ℕ ↦ (Finset.univ.filter fun r ↦ u r ∈ A).card = i)).card =
      m.factorial * (A.card.choose i * B.card.choose (m - i)) := by
  intro m
  induction m with
  | zero =>
    intro A B _ i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    have huniv : ((Fintype.piFinset fun _ : Fin 0 ↦ A ∪ B).filter Function.Injective).filter
        (fun u : Fin 0 → ℕ ↦ (Finset.univ.filter fun r ↦ u r ∈ A).card = 0) =
        {fun r : Fin 0 ↦ Fin.elim0 r} := by
      ext u
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext r; exact Fin.elim0 r
      · rintro rfl; exact ⟨⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩, by simp⟩
    rw [huniv, Finset.card_singleton]
    simp
  | succ m ih =>
    intro A B hdisj i hi
    let S_all := ((Fintype.piFinset fun _ : Fin (m + 1) ↦ A ∪ B).filter Function.Injective).filter
      (fun u : Fin (m + 1) → ℕ ↦ (Finset.univ.filter fun r ↦ u r ∈ A).card = i)
    let S_A := S_all.filter (fun u ↦ u 0 ∈ A)
    let S_B := S_all.filter (fun u ↦ u 0 ∉ A)
    have hpart : S_all = S_A ∪ S_B := by
      ext u; simp only [S_A, S_B, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj_AB : Disjoint S_A S_B := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [S_A, S_B, Finset.mem_filter] at hu1 hu2
      exact hu2.2 hu1.2
    change S_all.card = _
    rw [hpart, Finset.card_union_of_disjoint hdisj_AB]
    have hA_card : S_A.card =
        if 1 ≤ i then
          A.card * (m.factorial * ((A.card - 1).choose (i - 1) * B.card.choose (m - (i - 1))))
        else 0 := by
      split_ifs with hi1
      · let T_A : ℕ → Finset (Fin m → ℕ) := fun a ↦
          ((Fintype.piFinset fun _ : Fin m ↦ (A.erase a) ∪ B).filter Function.Injective).filter
            (fun v ↦ (Finset.univ.filter fun r ↦ v r ∈ A.erase a).card = i - 1)
        have hbij : S_A.card = (A.sigma T_A).card := by
          refine Finset.card_bij (fun u _ ↦ ⟨u 0, Fin.tail u⟩) ?_ ?_ ?_
          · intro u hu
            simp only [S_A, S_all, Finset.mem_filter, Fintype.mem_piFinset] at hu
            rcases hu with ⟨⟨⟨hu_mem, hu_inj⟩, hcnt⟩, hu0A⟩
            refine Finset.mem_sigma.mpr ⟨hu0A, ?_⟩
            simp only [T_A, Finset.mem_filter, Fintype.mem_piFinset]
            refine ⟨⟨fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩, ?_⟩
            · have hne : u r.succ ≠ u 0 := fun heq ↦ Fin.succ_ne_zero r (hu_inj heq)
              rcases Finset.mem_union.mp (hu_mem r.succ) with hA | hB
              · exact Finset.mem_union_left B (Finset.mem_erase.mpr ⟨hne, hA⟩)
              · exact Finset.mem_union_right (A.erase (u 0)) hB
            · exact Fin.succ_inj.mp (hu_inj hr)
            · have hsplit : (Finset.univ.filter fun r : Fin (m + 1) ↦ u r ∈ A).card =
                  1 + (Finset.univ.filter fun r : Fin m ↦ u r.succ ∈ A).card := by
                rw [Finset.card_filter, Fin.sum_univ_succ,
                  ite_eq_left_iff.mpr fun hnot ↦ absurd hu0A hnot, Finset.card_filter]
              have htail_eq : (Finset.univ.filter fun r : Fin m ↦ Fin.tail u r ∈ A.erase (u 0)) =
                  Finset.univ.filter fun r : Fin m ↦ u r.succ ∈ A := by
                ext r
                have hne : u r.succ ≠ u 0 := fun heq ↦ Fin.succ_ne_zero r (hu_inj heq)
                simp [Fin.tail, Finset.mem_erase, hne]
              rw [htail_eq]
              omega
          · intro u₁ _ u₂ _ h
            ext r
            refine Fin.cases ?_ ?_ r
            · exact congrArg Sigma.fst h
            · intro j; exact congrFun (congrArg Sigma.snd h) j
          · rintro ⟨a, v⟩ hp
            simp only [Finset.mem_sigma, T_A, Finset.mem_filter, Fintype.mem_piFinset] at hp
            rcases hp with ⟨ha, ⟨hv_mem, hv_inj⟩, hcnt⟩
            refine ⟨Fin.cons a v, ?_, ?_⟩
            · simp only [S_A, S_all, Finset.mem_filter, Fintype.mem_piFinset, Fin.cons_zero]
              refine ⟨⟨⟨fun r ↦ ?_, fun r₁ r₂ hcon ↦ ?_⟩, ?_⟩, ha⟩
              · refine Fin.cases (Finset.mem_union_left B ha) (fun j ↦ ?_) r
                rcases Finset.mem_union.mp (hv_mem j) with hA | hB
                · exact Finset.mem_union_left B (Finset.erase_subset a A hA)
                · exact Finset.mem_union_right A hB
              · have hne : ∀ j : Fin m, v j ≠ a := fun j hja ↦ by
                  rcases Finset.mem_union.mp (hv_mem j) with hA | hB
                  · exact (Finset.mem_erase.mp hA).1 hja
                  · exact Finset.disjoint_left.mp hdisj ha (hja ▸ hB)
                cases r₁ using Fin.cases with
                | zero =>
                  cases r₂ using Fin.cases with
                  | zero => rfl
                  | succ j₂ =>
                    simp only [Fin.cons_zero, Fin.cons_succ] at hcon
                    exact absurd hcon.symm (hne j₂)
                | succ j₁ =>
                  cases r₂ using Fin.cases with
                  | zero =>
                    simp only [Fin.cons_zero, Fin.cons_succ] at hcon
                    exact absurd hcon (hne j₁)
                  | succ j₂ =>
                    simp only [Fin.cons_succ] at hcon
                    exact congrArg Fin.succ (hv_inj hcon)
              · rw [Finset.card_filter, Fin.sum_univ_succ]
                simp only [Fin.cons_zero, Fin.cons_succ,
                  ite_eq_left_iff.mpr fun hnot ↦ absurd ha hnot, ← Finset.card_filter]
                have htail_eq : (Finset.univ.filter fun j : Fin m ↦ v j ∈ A) =
                    Finset.univ.filter fun j : Fin m ↦ v j ∈ A.erase a := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                  constructor
                  · intro hjA
                    refine ⟨?_, hjA⟩
                    intro hja
                    rcases Finset.mem_union.mp (hv_mem j) with hA | hB
                    · exact (Finset.mem_erase.mp hA).1 hja
                    · exact Finset.disjoint_left.mp hdisj ha (hja ▸ hB)
                  · exact fun h ↦ h.2
                rw [htail_eq, hcnt]
                omega
            · ext <;> simp
        rw [hbij, Finset.card_sigma]
        have hsum_eq : ∑ a ∈ A, (T_A a).card = ∑ _a ∈ A,
            m.factorial * ((A.card - 1).choose (i - 1) * B.card.choose (m - (i - 1))) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hdisj_a : Disjoint (A.erase a) B := hdisj.mono_left (Finset.erase_subset a A)
          rw [ih hdisj_a (i - 1) (by omega), Finset.card_erase_of_mem ha]
        rw [hsum_eq, Finset.sum_const, smul_eq_mul]
      · apply Finset.card_eq_zero.mpr
        ext u
        simp only [S_A, S_all, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro ⟨_, hcnt⟩ hu0A
        have h0 : 0 ∈ Finset.univ.filter fun r : Fin (m + 1) ↦ u r ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hu0A⟩
        have hpos : 0 < (Finset.univ.filter fun r : Fin (m + 1) ↦ u r ∈ A).card :=
          Finset.card_pos.mpr ⟨0, h0⟩
        omega
    have hB_card : S_B.card =
        if i ≤ m then
          B.card * (m.factorial * (A.card.choose i * (B.card - 1).choose (m - i)))
        else 0 := by
      split_ifs with him
      · let T_B : ℕ → Finset (Fin m → ℕ) := fun b ↦
          ((Fintype.piFinset fun _ : Fin m ↦ A ∪ (B.erase b)).filter Function.Injective).filter
            (fun v ↦ (Finset.univ.filter fun r ↦ v r ∈ A).card = i)
        have hbij : S_B.card = (B.sigma T_B).card := by
          refine Finset.card_bij (fun u _ ↦ ⟨u 0, Fin.tail u⟩) ?_ ?_ ?_
          · intro u hu
            simp only [S_B, S_all, Finset.mem_filter, Fintype.mem_piFinset] at hu
            rcases hu with ⟨⟨⟨hu_mem, hu_inj⟩, hcnt⟩, hu0nA⟩
            have hu0B : u 0 ∈ B := (Finset.mem_union.mp (hu_mem 0)).resolve_left hu0nA
            refine Finset.mem_sigma.mpr ⟨hu0B, ?_⟩
            simp only [T_B, Finset.mem_filter, Fintype.mem_piFinset]
            refine ⟨⟨fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩, ?_⟩
            · have hne : u r.succ ≠ u 0 := fun heq ↦ Fin.succ_ne_zero r (hu_inj heq)
              rcases Finset.mem_union.mp (hu_mem r.succ) with hA | hB
              · exact Finset.mem_union_left (B.erase (u 0)) hA
              · exact Finset.mem_union_right A (Finset.mem_erase.mpr ⟨hne, hB⟩)
            · exact Fin.succ_inj.mp (hu_inj hr)
            · have hsplit : (Finset.univ.filter fun r : Fin (m + 1) ↦ u r ∈ A).card =
                  0 + (Finset.univ.filter fun r : Fin m ↦ u r.succ ∈ A).card := by
                rw [Finset.card_filter, Fin.sum_univ_succ,
                  ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hu0nA, Finset.card_filter]
              have htail_eq : Finset.univ.filter (fun r : Fin m ↦ Fin.tail u r ∈ A) =
                  Finset.univ.filter fun r : Fin m ↦ u r.succ ∈ A := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
              rw [htail_eq]
              omega
          · intro u₁ _ u₂ _ h
            ext r
            refine Fin.cases ?_ ?_ r
            · exact congrArg Sigma.fst h
            · intro j; exact congrFun (congrArg Sigma.snd h) j
          · rintro ⟨b, v⟩ hp
            simp only [Finset.mem_sigma, T_B, Finset.mem_filter, Fintype.mem_piFinset] at hp
            rcases hp with ⟨hb, ⟨hv_mem, hv_inj⟩, hcnt⟩
            have hbnA : b ∉ A := Finset.disjoint_right.mp hdisj hb
            refine ⟨Fin.cons b v, ?_, ?_⟩
            · simp only [S_B, S_all, Finset.mem_filter, Fintype.mem_piFinset, Fin.cons_zero]
              refine ⟨⟨⟨fun r ↦ ?_, fun r₁ r₂ hcon ↦ ?_⟩, ?_⟩, hbnA⟩
              · refine Fin.cases (Finset.mem_union_right A hb) (fun j ↦ ?_) r
                rcases Finset.mem_union.mp (hv_mem j) with hA | hB
                · exact Finset.mem_union_left B hA
                · exact Finset.mem_union_right A (Finset.erase_subset b B hB)
              · have hne : ∀ j : Fin m, v j ≠ b := fun j hjb ↦ by
                  rcases Finset.mem_union.mp (hv_mem j) with hA | hB
                  · exact hbnA (hjb ▸ hA)
                  · exact (Finset.mem_erase.mp hB).1 hjb
                cases r₁ using Fin.cases with
                | zero =>
                  cases r₂ using Fin.cases with
                  | zero => rfl
                  | succ j₂ =>
                    simp only [Fin.cons_zero, Fin.cons_succ] at hcon
                    exact absurd hcon.symm (hne j₂)
                | succ j₁ =>
                  cases r₂ using Fin.cases with
                  | zero =>
                    simp only [Fin.cons_zero, Fin.cons_succ] at hcon
                    exact absurd hcon (hne j₁)
                  | succ j₂ =>
                    simp only [Fin.cons_succ] at hcon
                    exact congrArg Fin.succ (hv_inj hcon)
              · rw [Finset.card_filter, Fin.sum_univ_succ]
                simp only [Fin.cons_zero, Fin.cons_succ,
                  ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hbnA, zero_add,
                  ← Finset.card_filter, hcnt]
            · ext <;> simp
        rw [hbij, Finset.card_sigma]
        have hsum_eq : ∑ b ∈ B, (T_B b).card = ∑ _b ∈ B,
            m.factorial * (A.card.choose i * (B.card - 1).choose (m - i)) := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hdisj_b : Disjoint A (B.erase b) := hdisj.mono_right (Finset.erase_subset b B)
          rw [ih hdisj_b i him, Finset.card_erase_of_mem hb]
        rw [hsum_eq, Finset.sum_const, smul_eq_mul]
      · apply Finset.card_eq_zero.mpr
        ext u
        simp only [S_B, S_all, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro ⟨_, hcnt⟩ hu0nA
        have hsub : (Finset.univ.filter fun r : Fin (m + 1) ↦ u r ∈ A) ⊆
            Finset.univ.erase (0 : Fin (m + 1)) := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine Finset.mem_erase.mpr ⟨fun hr0 ↦ hu0nA (hr0 ▸ hr), Finset.mem_univ r⟩
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (m + 1))),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hle
        omega
    rw [hA_card, hB_card]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have him : 0 ≤ m := Nat.zero_le m
      simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte, him, zero_add, Nat.choose_zero_right,
        one_mul, Nat.sub_zero]
      have hB := mul_choose_pred B.card (m + 1) (Nat.succ_pos m)
      rw [Nat.succ_sub_one] at hB
      calc B.card * (m.factorial * (B.card - 1).choose m)
          = m.factorial * (B.card * (B.card - 1).choose m) := by ring
        _ = m.factorial * ((m + 1) * B.card.choose (m + 1)) := by rw [hB]
        _ = (m + 1) * m.factorial * B.card.choose (m + 1) := by ring
        _ = (m + 1).factorial * B.card.choose (m + 1) := by rw [Nat.factorial_succ]
    · rcases lt_or_eq_of_le hi with hilt | rfl
      · have him : i ≤ m := Nat.lt_succ_iff.mp hilt
        have hi1 : 1 ≤ i := hipos
        simp only [hi1, him, ↓reduceIte]
        have hsubA : m - (i - 1) = m + 1 - i := by omega
        have hsubB : m - i = m + 1 - i - 1 := by omega
        have hA := mul_choose_pred A.card i hi1
        have hB := mul_choose_pred B.card (m + 1 - i) (by omega)
        rw [← hsubB] at hB
        calc A.card * (m.factorial * ((A.card - 1).choose (i - 1) * B.card.choose (m - (i - 1)))) +
              B.card * (m.factorial * (A.card.choose i * (B.card - 1).choose (m - i)))
            = m.factorial * ((A.card * (A.card - 1).choose (i - 1)) * B.card.choose (m + 1 - i) +
                A.card.choose i * (B.card * (B.card - 1).choose (m - i))) := by
              rw [hsubA]; ring
          _ = m.factorial * ((i * A.card.choose i) * B.card.choose (m + 1 - i) +
                A.card.choose i * ((m + 1 - i) * B.card.choose (m + 1 - i))) := by rw [hA, hB]
          _ = m.factorial * ((i + (m + 1 - i)) * (A.card.choose i * B.card.choose (m + 1 - i))) :=
              by ring
          _ = (m + 1) * m.factorial * (A.card.choose i * B.card.choose (m + 1 - i)) := by
              rw [show i + (m + 1 - i) = m + 1 by omega]; ring
          _ = (m + 1).factorial * (A.card.choose i * B.card.choose (m + 1 - i)) := by
              rw [Nat.factorial_succ]
      · have hnot : ¬ (m + 1 ≤ m) := Nat.not_succ_le_self m
        have hi1 : 1 ≤ m + 1 := Nat.succ_pos m
        simp only [hi1, hnot, ↓reduceIte, add_zero, Nat.succ_sub_one, Nat.sub_self,
          Nat.choose_zero_right, mul_one]
        have hA := mul_choose_pred A.card (m + 1) hi1
        rw [Nat.succ_sub_one] at hA
        calc A.card * (m.factorial * (A.card - 1).choose m)
            = m.factorial * (A.card * (A.card - 1).choose m) := by ring
          _ = m.factorial * ((m + 1) * A.card.choose (m + 1)) := by rw [hA]
          _ = (m + 1) * m.factorial * A.card.choose (m + 1) := by ring
          _ = (m + 1).factorial * A.card.choose (m + 1) := by rw [Nat.factorial_succ]

private lemma card_Icc_filter_eq_one {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) (n : ℕ) (ω : Ω) :
    (((Finset.Icc 1 n).filter (fun m ↦ X m ω = 1)).card : ℝ) = (walkPosition X n ω + n) / 2 ∧
    (((Finset.Icc 1 n).filter (fun m ↦ X m ω ≠ 1)).card : ℝ) = (n - walkPosition X n ω) / 2 := by
  classical
  have hsum_add : (((Finset.Icc 1 n).filter (fun m ↦ X m ω = 1)).card : ℝ) +
      (((Finset.Icc 1 n).filter (fun m ↦ X m ω ≠ 1)).card : ℝ) = n := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_add_distrib]
    have h1 : ∀ m ∈ Finset.Icc 1 n,
        (if X m ω = 1 then (1 : ℝ) else 0) + (if X m ω ≠ 1 then (1 : ℝ) else 0) = 1 := by
      intro m _
      by_cases hm : X m ω = 1 <;> simp [hm]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]
  have hsum_sub : (((Finset.Icc 1 n).filter (fun m ↦ X m ω = 1)).card : ℝ) -
      (((Finset.Icc 1 n).filter (fun m ↦ X m ω ≠ 1)).card : ℝ) = walkPosition X n ω := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_sub_distrib, walkPosition_def]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm1)
    rcases hX m' ω with h1 | hm1'
    · simp [h1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [hm1', hne]
  exact ⟨by linarith, by linarith⟩

private lemma condExp_finset_sum_ae {Ω : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {ι : Type*} (S : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ S, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ S, f i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ S, P[f i | m] ω := by
  classical
  have hint_sum : ∀ (T : Finset ι), (∀ i ∈ T, Integrable (f i) P) →
      Integrable (fun ω ↦ ∑ i ∈ T, f i ω) P := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact integrable_zero Ω ℝ P
    | @insert a T ha ihT =>
      intro hT
      have hsum_eq : (fun ω ↦ ∑ i ∈ insert a T, f i ω) = fun ω ↦ f a ω + ∑ i ∈ T, f i ω :=
        funext fun ω ↦ Finset.sum_insert ha
      rw [hsum_eq]
      exact (hT a (Finset.mem_insert_self a T)).add
        (ihT fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ae_of_all P fun ω ↦ congrFun (condExp_const hm (0 : ℝ)) ω
  | @insert a S ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a S)
    have hfS : Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P :=
      hint_sum S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun ω ↦ ∑ i ∈ insert a S, f i ω) = fun ω ↦ f a ω + ∑ i ∈ S, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [hsum_eq]
    have hadd := condExp_add hfa hfS m
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    filter_upwards [hadd, hih] with ω h1 h2
    have h1' : P[fun ω ↦ f a ω + ∑ i ∈ S, f i ω | m] ω =
        P[f a | m] ω + P[fun ω ↦ ∑ i ∈ S, f i ω | m] ω := h1
    rw [h1', h2, Finset.sum_insert ha]

/-- Conditional expectation identity `\eqref{X_{n+1}_cond_exp_without_replacement}` for the
without-replacement elephant random walk: for `n ≥ n₀` with `1 ≤ n` and `1 ≤ k n ≤ n`,
`\mathbb{E}[X_{n+1} \mid \mathcal{F}_n] = F_n(S_n / n)`. -/
theorem condExp_step_withoutReplacement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {n₀ : ℕ} {k : ℕ → ℕ} {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)}
    {p q : ℝ} {f : ℝ → ℝ} (h : IsWithoutReplacementERW P ℱ X n₀ k U p q f)
    {n : ℕ} (hn₀ : n₀ ≤ n) (hn1 : 1 ≤ n) (_hk1 : 1 ≤ k n) (hkn : k n ≤ n) :
    P[X (n + 1) | ℱ n] =ᵐ[P]
      fun ω ↦ hypergeomDrift n (k n) p f (walkPosition X n ω / n) := by
  have hX_meas : ∀ j, StronglyMeasurable[ℱ j] (X j) := h.adapted_X
  have hX_bdd : ∀ j ω, |X j ω| ≤ 1 := by
    intro j ω
    rcases j with _ | j
    · simp [h.step_zero ω]
    · rcases h.step_pm_one j ω with h1 | h1 <;> simp [h1]
  have hX_int : ∀ j, Integrable (X j) P := fun j ↦
    Integrable.mono' (integrable_const (1 : ℝ))
      ((hX_meas j).mono (ℱ.le j)).aestronglyMeasurable (ae_of_all _ (hX_bdd j))
  let 𝒢 : MeasurableSpace Ω := ℱ n ⊔ MeasurableSpace.comap (U n) inferInstance
  have h𝒢_le : 𝒢 ≤ mΩ := sup_le (ℱ.le n) (by
    intro s hs; obtain ⟨t, ht, rfl⟩ := hs; exact (ℱ.le (n + 1)) _ (h.measurable_U n ht))
  have htower : P[fun ω ↦ (X (n + 1) ω + 1) / 2 | ℱ n] =ᵐ[P]
      P[P[fun ω ↦ (X (n + 1) ω + 1) / 2 | 𝒢] | ℱ n] :=
    (condExp_condExp_of_le (le_sup_left : ℱ n ≤ 𝒢) h𝒢_le).symm
  let S_inj : Finset (Fin (k n) → ℕ) :=
    (Fintype.piFinset fun _ : Fin (k n) ↦ Finset.Icc 1 n).filter Function.Injective
  let g_u : (Fin (k n) → ℕ) → Ω → ℝ := fun u ω ↦
    reinforcementProb p f ((samplePlusCount X (k n) u ω : ℝ) / (k n))
  let I_u : (Fin (k n) → ℕ) → Ω → ℝ := fun u ↦
    {ω : Ω | U n ω = u}.indicator (fun _ ↦ (1 : ℝ))
  have hU_meas_set : ∀ u : Fin (k n) → ℕ,
      MeasurableSet[MeasurableSpace.comap (U n) inferInstance] {ω : Ω | U n ω = u} :=
    fun u ↦ ⟨{u}, measurableSet_singleton u, rfl⟩
  have hU_mΩ : ∀ u : Fin (k n) → ℕ, MeasurableSet[mΩ] {ω : Ω | U n ω = u} := fun u ↦
    (ℱ.le (n + 1)) _ (h.measurable_U n (measurableSet_singleton u))
  have hcard_Sinj : S_inj.card = n.choose (k n) * (k n).factorial := by
    have hzero := card_piFinset_inj_filter_count (k n) (A := Finset.Icc 1 n) (B := ∅)
      (Finset.disjoint_empty_right _) (k n) le_rfl
    have heq : ((Fintype.piFinset fun _ : Fin (k n) ↦ Finset.Icc 1 n ∪ ∅).filter
        Function.Injective).filter
          (fun u : Fin (k n) → ℕ ↦ (Finset.univ.filter fun r ↦ u r ∈ Finset.Icc 1 n).card =
            k n) = S_inj := by
      ext u
      simp only [S_inj, Finset.union_empty, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun ⟨hu, _⟩ ↦ hu, fun ⟨hu_mem, hu_inj⟩ ↦ ⟨⟨hu_mem, hu_inj⟩, ?_⟩⟩
      rw [Finset.filter_true_of_mem (fun r _ ↦ hu_mem r), Finset.card_univ, Fintype.card_fin]
    rw [heq] at hzero
    simp only [Nat.card_Icc, Nat.add_sub_cancel, Finset.card_empty, Nat.sub_self,
      Nat.choose_zero_right, mul_one, mul_comm (k n).factorial] at hzero
    exact hzero
  have hdenom_pos : 0 < (n.choose (k n) * (k n).factorial : ℝ) := by
    have hch : 0 < n.choose (k n) := Nat.choose_pos hkn
    have hfac : 0 < (k n).factorial := Nat.factorial_pos (k n)
    exact_mod_cast Nat.mul_pos hch hfac
  have hU_ae : ∀ᵐ ω ∂P, U n ω ∈ S_inj := by
    have hdisj : PairwiseDisjoint (S_inj : Set (Fin (k n) → ℕ)) (fun u ↦ {ω : Ω | U n ω = u}) := by
      intro u _ v _ huv; rw [Function.onFun, Set.disjoint_left]
      intro ω hu hv; exact huv (hu.symm.trans hv)
    have hunion_prob : P (⋃ u ∈ S_inj, {ω : Ω | U n ω = u}) = 1 := by
      rw [measure_biUnion_finset (μ := P) hdisj (fun u _ ↦ hU_mΩ u)]
      have hterm : ∀ u ∈ S_inj, P {ω | U n ω = u} =
          ENNReal.ofReal ((n.choose (k n) * (k n).factorial : ℝ)⁻¹) := by
        intro u hu
        simp only [S_inj, Finset.mem_filter, Fintype.mem_piFinset] at hu
        have hr := h.sample_law n hn₀ u
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hu.2, hu.1⟩ hnot), measureReal_def] at hr
        rw [← hr, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_Sinj,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul,
        mul_inv_cancel₀ hdenom_pos.ne', ENNReal.ofReal_one]
    have hcompl : P ((⋃ u ∈ S_inj, {ω | U n ω = u})ᶜ) = 0 := by
      rw [prob_compl_eq_one_sub (Finset.measurableSet_biUnion _ fun u _ ↦ hU_mΩ u), hunion_prob,
        tsub_self]
    rw [ae_iff]
    refine measure_mono_null (fun ω hnot ↦ ?_) hcompl
    intro hunion
    apply hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hunion
    obtain ⟨u, hu, heq⟩ := hunion
    exact heq ▸ hu
  have hΦ_eq : (fun ω ↦ reinforcementProb p f
      ((samplePlusCount X (k n) (U n ω) ω : ℝ) / (k n))) =ᵐ[P]
      fun ω ↦ ∑ u ∈ S_inj, I_u u ω * g_u u ω := by
    filter_upwards [hU_ae] with ω hω
    have hterm : ∀ u ∈ S_inj, I_u u ω * g_u u ω =
        if u = U n ω then reinforcementProb p f ((samplePlusCount X (k n) u ω : ℝ) / (k n))
        else 0 := by
      intro u _
      by_cases heq : u = U n ω
      · simp [I_u, g_u, heq]
      · have hne : U n ω ≠ u := Ne.symm heq
        simp [I_u, heq, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [hω, ↓reduceIte]
  have hgu_meas : ∀ u ∈ S_inj, StronglyMeasurable[ℱ n] (g_u u) := by
    intro u hu
    have hu_mem : ∀ j, u j ∈ Finset.Icc 1 n :=
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
    have hcnt : Measurable[ℱ n] (fun ω ↦ samplePlusCount X (k n) u ω) := by
      rw [show (fun ω ↦ samplePlusCount X (k n) u ω) =
          fun ω ↦ ∑ i : Fin (k n), if X (u i) ω = 1 then (1 : ℕ) else 0 from
        funext fun ω ↦ samplePlusCount_def X (k n) u ω]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      have hjle : u j ≤ n := (Finset.mem_Icc.mp (hu_mem j)).2
      have hXj : Measurable[ℱ n] (X (u j)) := ((hX_meas (u j)).mono (ℱ.mono hjle)).measurable
      exact Measurable.ite (hXj (measurableSet_singleton 1)) measurable_const measurable_const
    let φ : ℕ → ℝ := fun i ↦ reinforcementProb p f ((i : ℝ) / (k n))
    exact ((measurable_of_countable φ).comp hcnt).stronglyMeasurable
  have hgu_bdd : ∀ u ∈ S_inj, ∃ C : ℝ, ∀ ω, ‖g_u u ω‖ ≤ C := by
    intro u _
    let φ_abs : ℕ → ℝ := fun i ↦ |reinforcementProb p f ((i : ℝ) / (k n))|
    refine ⟨∑ i ∈ Finset.range (k n + 1), φ_abs i, fun ω ↦ ?_⟩
    rw [Real.norm_eq_abs]
    have hle : samplePlusCount X (k n) u ω ≤ k n := samplePlusCount_le X (k n) u ω
    have hmem : samplePlusCount X (k n) u ω ∈ Finset.range (k n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    exact Finset.single_le_sum (f := φ_abs) (fun i _ ↦ abs_nonneg _) hmem
  have hterm_ce : ∀ u ∈ S_inj,
      P[fun ω ↦ I_u u ω * g_u u ω | ℱ n] =ᵐ[P]
        fun ω ↦ ((n.choose (k n) * (k n).factorial : ℝ))⁻¹ * g_u u ω := by
    intro u hu
    obtain ⟨C, hC⟩ := hgu_bdd u hu
    have hIu_meas : StronglyMeasurable[MeasurableSpace.comap (U n) inferInstance] (I_u u) :=
      stronglyMeasurable_const.indicator (hU_meas_set u)
    have hIu_int : Integrable (I_u u) P :=
      (integrable_const (1 : ℝ)).indicator (hU_mΩ u)
    have hprod_int : Integrable (fun ω ↦ g_u u ω * I_u u ω) P :=
      Integrable.bdd_mul hIu_int ((hgu_meas u hu).mono (ℱ.le n)).aestronglyMeasurable
        (ae_of_all _ hC)
    have hcomm : (fun ω ↦ I_u u ω * g_u u ω) = fun ω ↦ g_u u ω * I_u u ω :=
      funext fun ω ↦ mul_comm _ _
    have hpull := condExp_mul_of_stronglyMeasurable_left (hgu_meas u hu) hprod_int hIu_int
    have hind := condExp_indep_eq
      (show MeasurableSpace.comap (U n) inferInstance ≤ mΩ by
        intro s hs; obtain ⟨t, ht, rfl⟩ := hs; exact (ℱ.le (n + 1)) _ (h.measurable_U n ht))
      (ℱ.le n) hIu_meas (h.sample_indep n hn₀)
    have hint_val : P[I_u u] = ((n.choose (k n) * (k n).factorial : ℝ))⁻¹ := by
      dsimp [I_u]
      rw [integral_indicator_const (1 : ℝ) (hU_mΩ u), smul_eq_mul, mul_one]
      simp only [S_inj, Finset.mem_filter, Fintype.mem_piFinset] at hu
      have hr := h.sample_law n hn₀ u
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hu.2, hu.1⟩ hnot)] at hr
      exact hr
    rw [hcomm]
    filter_upwards [hpull, hind] with ω h1 h2
    have h1' : P[fun ω ↦ g_u u ω * I_u u ω | ℱ n] ω = g_u u ω * P[I_u u | ℱ n] ω := h1
    rw [h1', h2, hint_val, mul_comm]
  have hsum_ce : P[fun ω ↦ ∑ u ∈ S_inj, I_u u ω * g_u u ω | ℱ n] =ᵐ[P]
      fun ω ↦ ∑ u ∈ S_inj, ((n.choose (k n) * (k n).factorial : ℝ))⁻¹ * g_u u ω := by
    have hint_u : ∀ u ∈ S_inj, Integrable (fun ω ↦ I_u u ω * g_u u ω) P := by
      intro u hu
      obtain ⟨C, hC⟩ := hgu_bdd u hu
      have hcomm : (fun ω ↦ I_u u ω * g_u u ω) = fun ω ↦ g_u u ω * I_u u ω :=
        funext fun ω ↦ mul_comm _ _
      rw [hcomm]
      exact Integrable.bdd_mul ((integrable_const (1 : ℝ)).indicator (hU_mΩ u))
        ((hgu_meas u hu).mono (ℱ.le n)).aestronglyMeasurable (ae_of_all _ hC)
    have hlin := condExp_finset_sum_ae (ℱ n) (ℱ.le n) S_inj hint_u
    have hall := (ae_ball_iff S_inj.countable_toSet).mpr hterm_ce
    filter_upwards [hlin, hall] with ω hω hallω
    rw [hω]
    exact Finset.sum_congr rfl fun u hu ↦ hallω u hu
  have hce_half : P[fun ω ↦ (X (n + 1) ω + 1) / 2 | ℱ n] =ᵐ[P]
      fun ω ↦ ∑ u ∈ S_inj, ((n.choose (k n) * (k n).factorial : ℝ))⁻¹ * g_u u ω := by
    have hcongr1 : P[P[fun ω ↦ (X (n + 1) ω + 1) / 2 | 𝒢] | ℱ n] =ᵐ[P]
        P[fun ω ↦ reinforcementProb p f
          ((samplePlusCount X (k n) (U n ω) ω : ℝ) / (k n)) | ℱ n] :=
      condExp_congr_ae (h.cond_step_law n hn₀)
    have hcongr2 : P[fun ω ↦ reinforcementProb p f
        ((samplePlusCount X (k n) (U n ω) ω : ℝ) / (k n)) | ℱ n] =ᵐ[P]
        P[fun ω ↦ ∑ u ∈ S_inj, I_u u ω * g_u u ω | ℱ n] :=
      condExp_congr_ae hΦ_eq
    exact htower.trans (hcongr1.trans (hcongr2.trans hsum_ce))
  have hX_split : (X (n + 1) : Ω → ℝ) =
      (2 : ℝ) • (fun ω ↦ (X (n + 1) ω + 1) / 2) - (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [smul_eq_mul]; ring
  have hhalf_int : Integrable (fun ω ↦ (X (n + 1) ω + 1) / 2) P :=
    ((hX_int (n + 1)).add (integrable_const (1 : ℝ))).div_const 2
  have hce_X : P[X (n + 1) | ℱ n] =ᵐ[P]
      fun ω ↦ 2 * P[fun ω ↦ (X (n + 1) ω + 1) / 2 | ℱ n] ω - 1 := by
    nth_rw 1 [hX_split]
    have hsub := condExp_sub (hhalf_int.smul (2 : ℝ)) (integrable_const (1 : ℝ)) (ℱ n)
    have hmul : P[(2 : ℝ) • fun ω ↦ (X (n + 1) ω + 1) / 2 | ℱ n] =ᵐ[P]
        (2 : ℝ) • P[fun ω ↦ (X (n + 1) ω + 1) / 2 | ℱ n] :=
      condExp_smul (2 : ℝ) (fun ω ↦ (X (n + 1) ω + 1) / 2) (ℱ n)
    have hc := condExp_const (μ := P) (ℱ.le n) (1 : ℝ)
    filter_upwards [hsub, hmul] with ω h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, congrFun hc ω]
  filter_upwards [hce_X, hce_half] with ω h1 h2
  rw [h1, h2, hypergeomDrift_def]
  let A := (Finset.Icc 1 n).filter (fun m ↦ X m ω = 1)
  let B := (Finset.Icc 1 n).filter (fun m ↦ X m ω ≠ 1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    exact (Finset.mem_filter.mp hm2).2 (Finset.mem_filter.mp hm1).2
  have hunion : A ∪ B = Finset.Icc 1 n := by
    ext m; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
  have hfib : ∀ u ∈ S_inj, samplePlusCount X (k n) u ω ∈ Finset.range (k n + 1) := fun u _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (samplePlusCount_le X (k n) u ω))
  have hgroup : ∑ u ∈ S_inj, g_u u ω =
      ∑ i ∈ Finset.range (k n + 1),
        ∑ u ∈ S_inj.filter (fun u ↦ samplePlusCount X (k n) u ω = i), g_u u ω :=
    (Finset.sum_fiberwise_of_maps_to hfib (fun u ↦ g_u u ω)).symm
  have hfiber_val : ∀ i ∈ Finset.range (k n + 1),
      (∑ u ∈ S_inj.filter (fun u ↦ samplePlusCount X (k n) u ω = i), g_u u ω) =
      ((k n).factorial : ℝ) *
        (reinforcementProb p f ((i : ℝ) / (k n)) * (A.card.choose i : ℝ) *
          (B.card.choose (k n - i) : ℝ)) := by
    intro i hi
    have hik : i ≤ k n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcongr : ∑ u ∈ S_inj.filter (fun u ↦ samplePlusCount X (k n) u ω = i), g_u u ω =
        ∑ _u ∈ S_inj.filter (fun u ↦ samplePlusCount X (k n) u ω = i),
          reinforcementProb p f ((i : ℝ) / (k n)) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have heq := (Finset.mem_filter.mp hu).2
      simp [g_u, heq]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hfilter_eq : S_inj.filter (fun u ↦ samplePlusCount X (k n) u ω = i) =
        ((Fintype.piFinset fun _ : Fin (k n) ↦ A ∪ B).filter Function.Injective).filter
          (fun u : Fin (k n) → ℕ ↦ (Finset.univ.filter fun r ↦ u r ∈ A).card = i) := by
      rw [hunion]
      ext u
      simp only [S_inj, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun ⟨⟨hu_mem, hu_inj⟩, hcnt⟩ ↦ ⟨⟨hu_mem, hu_inj⟩, ?_⟩,
        fun ⟨⟨hu_mem, hu_inj⟩, hcnt⟩ ↦ ⟨⟨hu_mem, hu_inj⟩, ?_⟩⟩
      · have hcnt_eq : samplePlusCount X (k n) u ω =
            (Finset.univ.filter fun r ↦ u r ∈ A).card := by
          rw [samplePlusCount_def, Finset.card_filter]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [A, hu_mem r]
        rwa [← hcnt_eq]
      · have hcnt_eq : samplePlusCount X (k n) u ω =
            (Finset.univ.filter fun r ↦ u r ∈ A).card := by
          rw [samplePlusCount_def, Finset.card_filter]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [A, hu_mem r]
        rwa [hcnt_eq]
    rw [hfilter_eq, card_piFinset_inj_filter_count (k n) hdisj i hik]
    push_cast
    ring
  rw [← Finset.mul_sum, hgroup, Finset.sum_congr rfl hfiber_val, ← Finset.mul_sum]
  obtain ⟨hA_card, hB_card⟩ := card_Icc_filter_eq_one h.step_pm_one n ω
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1p : (n : ℝ) * (1 + walkPosition X n ω / n) / 2 = (A.card : ℝ) := by
    rw [hA_card]; field_simp [hnpos]; ring
  have h1m : (n : ℝ) * (1 - walkPosition X n ω / n) / 2 = (B.card : ℝ) := by
    rw [hB_card]; field_simp [hnpos]
  have hsum_ring : ∑ i ∈ Finset.range (k n + 1),
      reinforcementProb p f ((i : ℝ) / (k n)) *
        Ring.choose ((n : ℝ) * (1 + walkPosition X n ω / n) / 2) i *
        Ring.choose ((n : ℝ) * (1 - walkPosition X n ω / n) / 2) (k n - i) =
      ∑ i ∈ Finset.range (k n + 1),
        reinforcementProb p f ((i : ℝ) / (k n)) * (A.card.choose i : ℝ) *
          (B.card.choose (k n - i) : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h1p, h1m, Ring.choose_natCast, Ring.choose_natCast]
  rw [hsum_ring]
  have hfac_ne : ((k n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_inv, ← mul_assoc, ← mul_assoc]
  congr 1
  congr 1
  calc 2 * ((n.choose (k n) : ℝ)⁻¹ * ((k n).factorial : ℝ)⁻¹) * ((k n).factorial : ℝ)
      = 2 * (n.choose (k n) : ℝ)⁻¹ * (((k n).factorial : ℝ)⁻¹ * ((k n).factorial : ℝ)) := by
          ring
    _ = 2 * (n.choose (k n) : ℝ)⁻¹ := by rw [inv_mul_cancel₀ hfac_ne, mul_one]

/-! ### Theorem 4.9: Constant Sample Size without Replacement -/

private lemma walkPosition_div_eq_grid {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    let m := ((Finset.Icc 1 n).filter (fun j ↦ X j ω = 1)).card
    m ≤ n ∧ walkPosition X n ω / n = 2 * (m : ℝ) / n - 1 := by
  intro m
  have hm_le : m ≤ n := by
    calc m ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
      _ = n := by simp
  obtain ⟨hA_card, _⟩ := card_Icc_filter_eq_one hX n ω
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hm_le, ?_⟩
  have hA' : (m : ℝ) = (walkPosition X n ω + n) / 2 := hA_card
  rw [hA']
  field_simp [hnpos]
  ring

/-- **Theorem 4.9** (`\label{thm:main_5}`, first part): for the without-replacement elephant
random walk with constant sample size `k ≥ 1` and `p ∈ (0, 1)`, if `H = driftPoly k p f` has a
unique fixed point `xStar` in `[-1, 1]`, then `S_n / n → xStar` almost surely. -/
theorem thm_main_5 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithoutReplacementERW P ℱ X k (fun _ ↦ k) U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (-1 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar) := by
  obtain ⟨hxStar_ioo, hh_attr⟩ :=
    driftDiff_attractor_of_unique_fixedPoint hk hp0 hp1 hf hxStar_mem hxStar_uniq
  let clamp : ℝ → ℝ := fun y ↦ max (-1) (min 1 y)
  have hclamp_mem : ∀ y : ℝ, clamp y ∈ Icc (-1 : ℝ) 1 := fun y ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → clamp y = y := by
    intro y hy
    dsimp [clamp]
    rw [min_eq_right hy.2, max_eq_right hy.1]
  let F : ℝ → ℝ := fun y ↦ driftDiff k p f (clamp y) + (clamp y - y)
  have hF_eq : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → F y = driftDiff k p f y := by
    intro y hy; dsimp [F]; rw [hclamp_eq hy, sub_self, add_zero]
  have hF_cont : Continuous F := by
    have h1 : Continuous (driftDiff k p f) := by
      rw [show driftDiff k p f = fun x ↦ driftPoly k p f x - x from funext (driftDiff_def k p f)]
      have hpoly : Continuous (driftPoly k p f) := by
        rw [show driftPoly k p f =
            fun x ↦ (Polynomial.bernsteinOperator k
              (fun y ↦ 2 * reinforcementProb p f y - 1)).eval ((1 + x) / 2) from
            funext (driftPoly_eq_bernsteinOperator k p f)]
        fun_prop
      exact hpoly.sub continuous_id
    dsimp [F, clamp]
    fun_prop
  have hh_neg1 : 0 < driftDiff k p f (-1) := by
    rw [driftDiff_def, driftPoly_neg_one k]
    linarith [reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
      (hf 0 ⟨le_rfl, zero_le_one⟩).2]
  have hh_one : driftDiff k p f 1 < 0 := by
    rw [driftDiff_def, driftPoly_one hk]
    linarith [reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
      (hf 1 ⟨zero_le_one, le_rfl⟩).2]
  have hF_attr : ∀ y : ℝ, y ≠ xStar → F y * (y - xStar) < 0 := by
    intro y hy
    by_cases hlt : y < -1
    · have hcl : clamp y = -1 := by
        dsimp [clamp]; rw [min_eq_right (by linarith), max_eq_left hlt.le]
      have hFy : 0 < F y := by dsimp [F]; rw [hcl]; linarith
      nlinarith [hxStar_ioo.1]
    · by_cases hgt : 1 < y
      · have hcl : clamp y = 1 := by
          dsimp [clamp]; rw [min_eq_left hgt.le, max_eq_right (by norm_num)]
        have hFy : F y < 0 := by dsimp [F]; rw [hcl]; linarith
        nlinarith [hxStar_ioo.2]
      · push Not at hlt hgt
        rw [hF_eq ⟨hlt, hgt⟩]
        exact hh_attr y ⟨hlt, hgt⟩ hy
  have hF_bdd : ∀ y : ℝ, |F y| ≤ 3 * (1 + |y|) := by
    intro y
    have hb1 : |driftDiff k p f (clamp y)| ≤ 2 := by
      have h := driftDiff_bdd_linear (k := k) hp0.le hp1.le hf (hclamp_mem y)
      have hcl_abs : |clamp y| ≤ 1 := abs_le.mpr (hclamp_mem y)
      linarith
    have hb2 : |clamp y - y| ≤ 1 + |y| := by
      have hcl_abs : |clamp y| ≤ 1 := abs_le.mpr (hclamp_mem y)
      calc |clamp y - y| ≤ |clamp y| + |y| := abs_sub _ _
        _ ≤ 1 + |y| := by linarith
    calc |F y| ≤ |driftDiff k p f (clamp y)| + |clamp y - y| := abs_add_le _ _
      _ ≤ 2 + (1 + |y|) := add_le_add hb1 hb2
      _ ≤ 3 * (1 + |y|) := by linarith [abs_nonneg y]
  let Y : ℕ → Ω → ℝ := fun n ω ↦ walkPosition X n ω / n
  let D : ℕ → Ω → ℝ := fun n ω ↦
    P[X (n + 1) | ℱ n] ω - driftPoly k p f (Y n ω)
  have hce_all : ∀ᵐ ω ∂P, ∀ n ≥ k,
      P[X (n + 1) | ℱ n] ω = hypergeomDrift n k p f (Y n ω) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : k ≤ n
    · filter_upwards [condExp_step_withoutReplacement h hn (hk.trans hn) hk hn] with ω hω _
      exact hω
    · exact ae_of_all P fun _ hkn ↦ absurd hkn hn
  have hsum_inv_sq : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    simpa using (summable_nat_add_iff 1).mpr hp
  have hD_conv : ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * D n ω) atTop (𝓝 L) := by
    filter_upwards [hce_all] with ω hω
    have hD_abs : Summable (fun n : ℕ ↦ |((n : ℝ) + 1)⁻¹ * D n ω|) := by
      rw [← summable_nat_add_iff k]
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
        (((summable_nat_add_iff k).mpr hsum_inv_sq).mul_left (4 * (k : ℝ)))
      let n := j + k
      have hkn : k ≤ n := Nat.le_add_left k j
      have hn1 : 1 ≤ n := hk.trans hkn
      obtain ⟨hmn, hgrid⟩ := walkPosition_div_eq_grid h.step_pm_one hn1 ω
      let m := ((Finset.Icc 1 n).filter (fun r ↦ X r ω = 1)).card
      have hbd := abs_hypergeomDrift_sub_driftPoly_grid_le hn1 hk hkn hmn hp0.le hp1.le hf
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hrec : ((n : ℝ) + 1)⁻¹ * (2 * (k : ℝ) / n) ≤ 4 * (k : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) := by
        have hn_ge : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
        have hinv_le : (n : ℝ)⁻¹ ≤ 2 * ((n : ℝ) + 1)⁻¹ := by
          rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hn_pos hn1_pos]
          linarith
        calc ((n : ℝ) + 1)⁻¹ * (2 * (k : ℝ) / n)
            = 2 * (k : ℝ) * (((n : ℝ) + 1)⁻¹ * (n : ℝ)⁻¹) := by ring
          _ ≤ 2 * (k : ℝ) * (((n : ℝ) + 1)⁻¹ * (2 * ((n : ℝ) + 1)⁻¹)) := by gcongr
          _ = 4 * (k : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) := by rw [one_div, ← inv_pow]; ring
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn1_pos)]
      have hDn : D n ω = hypergeomDrift n k p f (2 * (m : ℝ) / n - 1) -
          driftPoly k p f (2 * (m : ℝ) / n - 1) := by
        dsimp [D, m]
        rw [hω n hkn]
        dsimp [Y]
        rw [hgrid]
      calc (((j + k : ℕ) : ℝ) + 1)⁻¹ * |D (j + k) ω|
          = ((n : ℝ) + 1)⁻¹ * |D n ω| := rfl
        _ ≤ ((n : ℝ) + 1)⁻¹ * (2 * (k : ℝ) / n) := by rw [hDn]; gcongr
        _ ≤ 4 * (k : ℝ) * (1 / (((j + k : ℕ) : ℝ) + 1) ^ 2) := hrec
    exact ⟨∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * D n ω, (Summable.of_abs hD_abs).hasSum.tendsto_sum_nat⟩
  have hX_bdd : ∀ n ω, |X n ω| ≤ 1 := by
    intro n ω
    rcases n with _ | n
    · simp [h.step_zero ω]
    · rcases h.step_pm_one n ω with h1 | h1 <;> simp [h1]
  have hY_rec : ∀ n ≥ k, ∀ ω,
      Y (n + 1) ω = Y n ω + ((n : ℝ) + 1)⁻¹ *
        (F (Y n ω) + D n ω + (X (n + 1) ω - P[X (n + 1) | ℱ n] ω)) := by
    intro n hn ω
    have hn1 : 1 ≤ n := hk.trans hn
    have hmem : Y n ω ∈ Icc (-1 : ℝ) 1 := walkPosition_div_mem_Icc h.step_pm_one hn1 ω
    rw [hF_eq hmem, driftDiff_def]
    dsimp [Y, D]
    rw [walkPosition_succ, Nat.cast_add_one]
    have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1pos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hnpos, hn1pos]
    ring
  exact ae_tendsto_sa_with_martingaleNoise h.adapted_X hX_bdd hF_cont hF_attr hF_bdd
    (by norm_num) hD_conv hY_rec

/-- **Theorem 4.9** (`\label{thm:main_5}`, second part): almost sure convergence `S_n / n → xStar`
to a unique fixed point `xStar ∈ (-1, 1)` under any of `(B1)` strictly decreasing `H`,
`(B2)` strictly convex or strictly concave `H`, or `(B3)` contracting `H`. -/
theorem thm_main_5_of_criteria {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithoutReplacementERW P ℱ X k (fun _ ↦ k) U p q f)
    (hcrit :
      StrictAntiOn (driftPoly k p f) (Icc (-1 : ℝ) 1) ∨
      (StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f) ∨
        StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f)) ∨
      ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
        |driftPoly k p f x - driftPoly k p f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar) := by
  have hex : ∃ xStar ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar := by
    rcases hcrit with hanti | hconv | ⟨c, hc0, hc1, hlip⟩
    · exact existsUnique_fixedPoint_driftPoly_of_strictAnti hk hp0 hp1 hf hanti
    · exact existsUnique_fixedPoint_driftPoly_of_strictConvex_or_concave hk hp0 hp1 hf hconv
    · exact existsUnique_fixedPoint_driftPoly_of_contracting hp0.le hp1.le hf hc0 hc1 hlip
  obtain ⟨xStar, hxStar_mem, hxStar_uniq⟩ := hex
  exact ⟨xStar, (driftDiff_attractor_of_unique_fixedPoint hk hp0 hp1 hf hxStar_mem hxStar_uniq).1,
    thm_main_5 hk hp0 hp1 hf h hxStar_mem hxStar_uniq⟩

/-! ### Theorem 4.10 and Remark on `k(n) = Θ(n^α)` -/

private lemma growingSampleRegime_of_eq_ge {k k' : ℕ → ℕ} {f : ℝ → ℝ} {N₀ : ℕ}
    (hF : GrowingSampleRegime k f) (heq : ∀ n ≥ N₀, k' n = k n) :
    GrowingSampleRegime k' f := by
  have hshift : ∀ {a b : ℕ → ℝ}, (∀ n ≥ N₀, a n = b n) → Summable b → Summable a := by
    intro a b hab hb
    rw [← summable_nat_add_iff N₀] at hb ⊢
    exact hb.congr fun j ↦ (hab (j + N₀) (Nat.le_add_left N₀ j)).symm
  rw [growingSampleRegime_def] at hF ⊢
  rcases hF with ⟨hf_cont, hsum⟩ | ⟨α, L, hα0, hα1, hL0, hhold, hsum⟩ |
      ⟨f', hf_d, hf'_cont, hsum⟩ | ⟨f', f'', M₂, hM₂, hf_d, hf'_d, hf''_b, hsum⟩
  · exact Or.inl ⟨hf_cont, hshift (fun n hn ↦ by rw [heq n hn]) hsum⟩
  · exact Or.inr (Or.inl ⟨α, L, hα0, hα1, hL0, hhold,
      hshift (fun n hn ↦ by rw [heq n hn]) hsum⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f', hf_d, hf'_cont,
      hshift (fun n hn ↦ by rw [heq n hn]) hsum⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨f', f'', M₂, hM₂, hf_d, hf'_d, hf''_b,
      hshift (fun n hn ↦ by rw [heq n hn]) hsum⟩))

/-- **Theorem 4.10** (`\label{thm:main_6}`, first part): for the without-replacement elephant
random walk with growing sample size `k(n)` satisfying `1 ≤ k(n) ≤ n` for `n ≥ n₀`, under
either `(F4)` or one of `(F1)`–`(F4)` together with `\eqref{series_convergence_criterion_8}`, if
`g = reinforcementProb p f` is continuous on `[0, 1]` and has a unique fixed point
`xStar ∈ [0, 1]`, then `S_n / n → 2 xStar - 1` almost surely. -/
theorem thm_main_6 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {k : ℕ → ℕ}
    (hk : ∀ n ≥ n₀, 1 ≤ k n ∧ k n ≤ n)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hF :
      (∃ f' f'' : ℝ → ℝ,
        (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x) ∧
        ContinuousOn f'' (Icc 0 1) ∧
        Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (k n : ℝ)⁻¹)) ∨
      (GrowingSampleRegime k f ∧
        Summable (fun n : ℕ ↦ Real.exp ((k n : ℝ) ^ 2 / n) * (k n : ℝ) ^ 2 / (n : ℝ) ^ 2)))
    (h : IsWithoutReplacementERW P ℱ X n₀ k U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (0 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 (2 * xStar - 1)) := by
  obtain ⟨_, hyStar_ioo, hh_attr⟩ :=
    limitDrift_attractor_of_unique_fixedPoint hp0 hp1 hf_cont hf hxStar_mem hxStar_uniq
  let yStar := 2 * xStar - 1
  let clamp : ℝ → ℝ := fun y ↦ max (-1) (min 1 y)
  have hclamp_mem : ∀ y : ℝ, clamp y ∈ Icc (-1 : ℝ) 1 := fun y ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → clamp y = y := by
    intro y hy; dsimp [clamp]; rw [min_eq_right hy.2, max_eq_right hy.1]
  let F : ℝ → ℝ := fun y ↦ limitDrift p f (clamp y) + (clamp y - y)
  have hF_eq : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → F y = limitDrift p f y := by
    intro y hy; dsimp [F]; rw [hclamp_eq hy, sub_self, add_zero]
  have hF_cont : Continuous F := by
    have hclamp_cont : Continuous clamp := by dsimp [clamp]; fun_prop
    let arg : ℝ → ℝ := fun y ↦ (1 + clamp y) / 2
    have harg_cont : Continuous arg := by dsimp [arg]; fun_prop
    have hf_comp : Continuous (fun y ↦ f (arg y)) :=
      hf_cont.comp_continuous harg_cont fun y ↦ by
        dsimp [arg]
        exact ⟨by linarith [(hclamp_mem y).1], by linarith [(hclamp_mem y).2]⟩
    have hlim_cont : Continuous (fun y ↦ limitDrift p f (clamp y)) := by
      have heq : (fun y ↦ limitDrift p f (clamp y)) =
          fun y ↦ 2 * ((2 * p - 1) * f (arg y) + (1 - p)) - 1 - clamp y := by
        ext y; simp only [limitDrift_def, scaledReinforcement_def, reinforcementProb_apply, arg]
      rw [heq]
      exact ((continuous_const.mul ((continuous_const.mul hf_comp).add continuous_const)).sub
        continuous_const).sub hclamp_cont
    exact hlim_cont.add (hclamp_cont.sub continuous_id)
  have hh_neg1 : 0 < limitDrift p f (-1) := by
    rw [limitDrift_def, scaledReinforcement_def, show (1 + (-1 : ℝ)) / 2 = 0 by ring]
    linarith [reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
      (hf 0 ⟨le_rfl, zero_le_one⟩).2]
  have hh_one : limitDrift p f 1 < 0 := by
    rw [limitDrift_def, scaledReinforcement_def, show (1 + (1 : ℝ)) / 2 = 1 by ring]
    linarith [reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
      (hf 1 ⟨zero_le_one, le_rfl⟩).2]
  have hF_attr : ∀ y : ℝ, y ≠ yStar → F y * (y - yStar) < 0 := by
    intro y hy
    by_cases hlt : y < -1
    · have hcl : clamp y = -1 := by
        dsimp [clamp]; rw [min_eq_right (by linarith), max_eq_left hlt.le]
      have hFy : 0 < F y := by dsimp [F]; rw [hcl]; linarith
      nlinarith [hyStar_ioo.1]
    · by_cases hgt : 1 < y
      · have hcl : clamp y = 1 := by
          dsimp [clamp]; rw [min_eq_left hgt.le, max_eq_right (by norm_num)]
        have hFy : F y < 0 := by dsimp [F]; rw [hcl]; linarith
        nlinarith [hyStar_ioo.2]
      · push Not at hlt hgt
        rw [hF_eq ⟨hlt, hgt⟩]
        exact hh_attr y ⟨hlt, hgt⟩ hy
  have hF_bdd : ∀ y : ℝ, |F y| ≤ 3 * (1 + |y|) := by
    intro y
    have hb1 : |limitDrift p f (clamp y)| ≤ 2 := by
      have h := limitDrift_bdd_linear hp0.le hp1.le hf (hclamp_mem y)
      have hcl_abs : |clamp y| ≤ 1 := abs_le.mpr (hclamp_mem y)
      linarith
    have hb2 : |clamp y - y| ≤ 1 + |y| := by
      have hcl_abs : |clamp y| ≤ 1 := abs_le.mpr (hclamp_mem y)
      calc |clamp y - y| ≤ |clamp y| + |y| := abs_sub _ _
        _ ≤ 1 + |y| := by linarith
    calc |F y| ≤ |limitDrift p f (clamp y)| + |clamp y - y| := abs_add_le _ _
      _ ≤ 2 + (1 + |y|) := add_le_add hb1 hb2
      _ ≤ 3 * (1 + |y|) := by linarith [abs_nonneg y]
  let N₀ : ℕ := max n₀ 2
  let Y : ℕ → Ω → ℝ := fun n ω ↦ walkPosition X n ω / n
  let D : ℕ → Ω → ℝ := fun n ω ↦
    P[X (n + 1) | ℱ n] ω - scaledReinforcement p f ((1 + Y n ω) / 2)
  have hce_all : ∀ᵐ ω ∂P, ∀ n ≥ N₀,
      P[X (n + 1) | ℱ n] ω = hypergeomDrift n (k n) p f (Y n ω) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : N₀ ≤ n
    · have hn₀' : n₀ ≤ n := (le_max_left n₀ 2).trans hn
      have hn1' : 1 ≤ n := hn₀.trans hn₀'
      obtain ⟨hk1', hkn'⟩ := hk n hn₀'
      filter_upwards [condExp_step_withoutReplacement h hn₀' hn1' hk1' hkn'] with ω hω _
      exact hω
    · exact ae_of_all P fun _ hN ↦ absurd hN hn
  have hD_conv : ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * D n ω) atTop (𝓝 L) := by
    filter_upwards [hce_all] with ω hω
    have hD_abs : Summable (fun n : ℕ ↦ |((n : ℝ) + 1)⁻¹ * D n ω|) := by
      rw [← summable_nat_add_iff N₀]
      rcases hF with ⟨f', f'', hf_d, hf'_d, hf''_cont, hsum⟩ | ⟨hRegime, hcrit8⟩
      · obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf''_cont
        have hM₂' : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ M₂ := fun t ht ↦ by
          simpa [Real.norm_eq_abs] using hM₂ t ht
        refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
          (((summable_nat_add_iff N₀).mpr hsum).mul_left ((3 / 4 : ℝ) * |2 * p - 1| * M₂))
        let n := j + N₀
        have hnN : N₀ ≤ n := Nat.le_add_left N₀ j
        have hn2 : 2 ≤ n := (le_max_right n₀ 2).trans hnN
        have hn₀' : n₀ ≤ n := (le_max_left n₀ 2).trans hnN
        have hn1 : 1 ≤ n := by omega
        obtain ⟨hk1, hkn⟩ := hk n hn₀'
        obtain ⟨hmn, hgrid⟩ := walkPosition_div_eq_grid h.step_pm_one hn1 ω
        have hbound := abs_hypergeomDrift_sub_scaledReinforcement_grid_le_div hn2 hk1 hkn hmn p
          hf_d hf'_d hf''_cont hM₂'
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn1_pos)]
        have hDn : D n ω =
            hypergeomDrift n (k n) p f
              (2 * (((Finset.Icc 1 n).filter (fun r ↦ X r ω = 1)).card : ℝ) / n - 1) -
            scaledReinforcement p f
              ((1 + (2 * (((Finset.Icc 1 n).filter (fun r ↦ X r ω = 1)).card : ℝ) / n - 1)) /
                2) := by
          dsimp [D]
          rw [hω n hnN]
          dsimp [Y]
          rw [hgrid]
        calc (((j + N₀ : ℕ) : ℝ) + 1)⁻¹ * |D (j + N₀) ω|
            = ((n : ℝ) + 1)⁻¹ * |D n ω| := rfl
          _ ≤ ((n : ℝ) + 1)⁻¹ * ((3 / 4 : ℝ) * |2 * p - 1| * M₂ / k n) := by
              rw [hDn]; gcongr
          _ = (3 / 4 : ℝ) * |2 * p - 1| * M₂ *
                ((((j + N₀ : ℕ) : ℝ) + 1)⁻¹ * (k (j + N₀) : ℝ)⁻¹) := by ring
      · let k' : ℕ → ℕ := fun n ↦ if n < N₀ then 1 else k n
        have hk'_pos : ∀ n ≥ 1, 1 ≤ k' n := fun n _ ↦ by
          dsimp [k']
          split_ifs with hlt
          · exact le_rfl
          · have hn₀' : n₀ ≤ n := (le_max_left n₀ 2).trans (Nat.le_of_not_lt hlt)
            exact (hk n hn₀').1
        have hRegime' : GrowingSampleRegime k' f :=
          growingSampleRegime_of_eq_ge hRegime fun n hn ↦ by
            dsimp [k']; rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt.mpr hn)]
        have hbias := (summable_nat_add_iff N₀).mpr (summable_step_mul_bernstein_bias hk'_pos p
          hRegime' (fun n hn ↦ walkPosition_div_mem_Icc h.step_pm_one hn ω))
        have hcrit_shift := ((summable_nat_add_iff N₀).mpr hcrit8).mul_left (2 : ℝ)
        refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
          (hcrit_shift.add hbias)
        let n := j + N₀
        have hnN : N₀ ≤ n := Nat.le_add_left N₀ j
        have hn₀' : n₀ ≤ n := (le_max_left n₀ 2).trans hnN
        have hn1 : 1 ≤ n := hn₀.trans hn₀'
        obtain ⟨hk1, hkn⟩ := hk n hn₀'
        obtain ⟨hmn, hgrid⟩ := walkPosition_div_eq_grid h.step_pm_one hn1 ω
        have hk'n : k' n = k n := by
          dsimp [k']; rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt.mpr hnN)]
        have htv := abs_hypergeomDrift_sub_driftPoly_grid_le hn1 hk1 hkn hmn hp0.le hp1.le hf
        have hn_pos : (0 : ℝ) < n := by positivity
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have htv_bound : ((n : ℝ) + 1)⁻¹ * (2 * (k n : ℝ) / n) ≤
            2 * (Real.exp ((k n : ℝ) ^ 2 / n) * (k n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
          have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk1
          have hk_sq : (k n : ℝ) ≤ (k n : ℝ) ^ 2 := by nlinarith
          have hexp_ge1 : 1 ≤ Real.exp ((k n : ℝ) ^ 2 / n) := Real.one_le_exp (by positivity)
          have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ (n : ℝ)⁻¹ :=
            inv_anti₀ hn_pos (by linarith)
          calc ((n : ℝ) + 1)⁻¹ * (2 * (k n : ℝ) / n)
              ≤ (n : ℝ)⁻¹ * (2 * (k n : ℝ) / n) := by gcongr
            _ = 2 * (1 * (k n : ℝ) / (n : ℝ) ^ 2) := by ring
            _ ≤ 2 * (Real.exp ((k n : ℝ) ^ 2 / n) * (k n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
                gcongr
        have htri : |D n ω| ≤
            |hypergeomDrift n (k n) p f (Y n ω) - driftPoly (k n) p f (Y n ω)| +
            |driftPolySeq k' p f n (Y n ω) - scaledReinforcement p f ((1 + Y n ω) / 2)| := by
          dsimp [D]
          rw [hω n hnN, driftPolySeq_def, hk'n]
          exact abs_sub_le _ _ _
        have htv_Y : |hypergeomDrift n (k n) p f (Y n ω) - driftPoly (k n) p f (Y n ω)| ≤
            2 * (k n : ℝ) / n := by
          dsimp [Y]
          rw [hgrid]
          exact htv
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn1_pos)]
        calc (((j + N₀ : ℕ) : ℝ) + 1)⁻¹ * |D (j + N₀) ω|
            = ((n : ℝ) + 1)⁻¹ * |D n ω| := rfl
          _ ≤ ((n : ℝ) + 1)⁻¹ *
                (|hypergeomDrift n (k n) p f (Y n ω) - driftPoly (k n) p f (Y n ω)| +
                 |driftPolySeq k' p f n (Y n ω) -
                   scaledReinforcement p f ((1 + Y n ω) / 2)|) := by gcongr
          _ = ((n : ℝ) + 1)⁻¹ *
                |hypergeomDrift n (k n) p f (Y n ω) - driftPoly (k n) p f (Y n ω)| +
              ((n : ℝ) + 1)⁻¹ * |driftPolySeq k' p f n (Y n ω) -
                scaledReinforcement p f ((1 + Y n ω) / 2)| := by ring
          _ ≤ ((n : ℝ) + 1)⁻¹ * (2 * (k n : ℝ) / n) +
              ((n : ℝ) + 1)⁻¹ * |driftPolySeq k' p f n (Y n ω) -
                scaledReinforcement p f ((1 + Y n ω) / 2)| := by gcongr
          _ ≤ 2 * (Real.exp ((k (j + N₀) : ℝ) ^ 2 / ((j + N₀ : ℕ) : ℝ)) *
                (k (j + N₀) : ℝ) ^ 2 / ((j + N₀ : ℕ) : ℝ) ^ 2) +
              (((j + N₀ : ℕ) : ℝ) + 1)⁻¹ * |driftPolySeq k' p f (j + N₀) (Y (j + N₀) ω) -
                scaledReinforcement p f ((1 + Y (j + N₀) ω) / 2)| := by gcongr
    exact ⟨∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * D n ω, (Summable.of_abs hD_abs).hasSum.tendsto_sum_nat⟩
  have hX_bdd : ∀ n ω, |X n ω| ≤ 1 := by
    intro n ω
    rcases n with _ | n
    · simp [h.step_zero ω]
    · rcases h.step_pm_one n ω with h1 | h1 <;> simp [h1]
  have hY_rec : ∀ n ≥ N₀, ∀ ω,
      Y (n + 1) ω = Y n ω + ((n : ℝ) + 1)⁻¹ *
        (F (Y n ω) + D n ω + (X (n + 1) ω - P[X (n + 1) | ℱ n] ω)) := by
    intro n hn ω
    have hn1 : 1 ≤ n := by omega
    have hmem : Y n ω ∈ Icc (-1 : ℝ) 1 := walkPosition_div_mem_Icc h.step_pm_one hn1 ω
    rw [hF_eq hmem, limitDrift_def]
    dsimp [Y, D]
    rw [walkPosition_succ, Nat.cast_add_one]
    have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1pos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hnpos, hn1pos]
    ring
  exact ae_tendsto_sa_with_martingaleNoise h.adapted_X hX_bdd hF_cont hF_attr hF_bdd
    (by norm_num) hD_conv hY_rec

/-- **Theorem 4.10** (`\label{thm:main_6}`, second part): almost sure convergence
`S_n / n → 2 xStar - 1` under the hypotheses of `thm_main_6` and any of `(G1)` strictly monotone
`f`, `(G2)` strictly convex or strictly concave `f`, or `(G3)` contracting `g`. -/
theorem thm_main_6_of_criteria {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {k : ℕ → ℕ}
    (hk : ∀ n ≥ n₀, 1 ≤ k n ∧ k n ≤ n)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hF :
      (∃ f' f'' : ℝ → ℝ,
        (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x) ∧
        ContinuousOn f'' (Icc 0 1) ∧
        Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (k n : ℝ)⁻¹)) ∨
      (GrowingSampleRegime k f ∧
        Summable (fun n : ℕ ↦ Real.exp ((k n : ℝ) ^ 2 / n) * (k n : ℝ) ^ 2 / (n : ℝ) ^ 2)))
    (h : IsWithoutReplacementERW P ℱ X n₀ k U p q f)
    (hG :
      ((1 / 2 < p ∧ StrictAntiOn f (Icc 0 1)) ∨ (p < 1 / 2 ∧ StrictMonoOn f (Icc 0 1))) ∨
      (StrictConvexOn ℝ (Icc (0 : ℝ) 1) f ∨ StrictConcaveOn ℝ (Icc (0 : ℝ) 1) f) ∨
      ∃ c : ℝ, 0 ≤ c ∧ c * |2 * p - 1| < 1 ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Ioo (0 : ℝ) 1,
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 (2 * xStar - 1)) := by
  have hex : ∃ xStar ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar := by
    rcases hG with hmono | hconv | ⟨c, hc0, hc1, hlip⟩
    · exact existsUnique_fixedPoint_reinforcementProb_of_strictAnti hp0 hp1 hf_cont hf hmono
    · exact existsUnique_fixedPoint_reinforcementProb_of_strictConvex_or_concave hp0 hp1 hp_half
        hf_cont hf hconv
    · exact existsUnique_fixedPoint_reinforcementProb_of_lipschitz hp0 hp1 hc0 hc1 hf hlip
  obtain ⟨xStar, hxStar_mem, hxStar_uniq⟩ := hex
  exact ⟨xStar, (limitDrift_attractor_of_unique_fixedPoint hp0 hp1 hf_cont hf
      hxStar_mem hxStar_uniq).1,
    thm_main_6 hn₀ hk hp0 hp1 hf_cont hf hF h hxStar_mem hxStar_uniq⟩

/-- **Remark after Theorem 4.10** (`\eqref{series_convergence_criterion_8}`): if
`k(n) = Θ(n^α)` with `0 < α < 1/2`, then `∑ exp(k(n)^2 / n) * k(n)^2 / n^2` converges. -/
theorem criterion_8_of_isTheta_rpow {k : ℕ → ℕ} {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hk : IsTheta (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ α)) :
    Summable (fun n : ℕ ↦ Real.exp ((k n : ℝ) ^ 2 / n) * (k n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
  rw [isTheta_def] at hk
  obtain ⟨C₁, C₂, hC₁, hC₁₂, hev⟩ := hk
  have hC₂ : 0 < C₂ := hC₁.trans hC₁₂
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  have hpow_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * α)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hpow_lim.eventually (eventually_ge_atTop (C₂ ^ 2)))
  let N₀ := max N₁ (max N₂ 1)
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 - 2 * α))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  rw [← summable_nat_add_iff N₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    (((summable_nat_add_iff N₀).mpr hp).mul_left (Real.exp 1 * C₂ ^ 2))
  let n := j + N₀
  have hn1 : 1 ≤ n := (le_max_right N₂ 1).trans ((le_max_right N₁ _).trans (Nat.le_add_left N₀ j))
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ _).trans (Nat.le_add_left N₀ j)
  have hnN₂ : N₂ ≤ n := (le_max_left N₂ 1).trans ((le_max_right N₁ _).trans (Nat.le_add_left N₀ j))
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_ub : (k n : ℝ) ≤ C₂ * (n : ℝ) ^ α := by
    have hlt := (hN₁ n hnN₁).2.le
    rwa [abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hn_pos.le α)] at hlt
  have hkn_sq : (k n : ℝ) ^ 2 ≤ C₂ ^ 2 * ((n : ℝ) ^ α) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg (k n)) hk_ub 2
    simpa [mul_pow] using this
  have hsq_rpow : ((n : ℝ) ^ α) ^ 2 = (n : ℝ) ^ (2 * α) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ α) 2, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hexp_arg : (k n : ℝ) ^ 2 / n ≤ 1 := by
    have hpow1 : (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (1 - 2 * α) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      simp
    have hC2_le : C₂ ^ 2 ≤ (n : ℝ) ^ (1 - 2 * α) := hN₂ n hnN₂
    rw [div_le_one hn_pos]
    calc (k n : ℝ) ^ 2 ≤ C₂ ^ 2 * (n : ℝ) ^ (2 * α) := by rwa [← hsq_rpow]
      _ ≤ (n : ℝ) ^ (1 - 2 * α) * (n : ℝ) ^ (2 * α) :=
          mul_le_mul_of_nonneg_right hC2_le (Real.rpow_nonneg hn_pos.le _)
      _ = n := by rw [mul_comm, hpow1]
  have hexp_le : Real.exp ((k n : ℝ) ^ 2 / n) ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp_arg
  have hrpow_div : (n : ℝ) ^ (2 * α) / (n : ℝ) ^ 2 = ((n : ℝ) ^ (2 - 2 * α))⁻¹ := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos,
      ← Real.rpow_neg hn_pos.le]
    congr 1
    push_cast
    ring
  calc Real.exp ((k (j + N₀) : ℝ) ^ 2 / (j + N₀ : ℕ)) * (k (j + N₀) : ℝ) ^ 2 /
        ((j + N₀ : ℕ) : ℝ) ^ 2
      = Real.exp ((k n : ℝ) ^ 2 / n) * ((k n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by ring
    _ ≤ Real.exp 1 * (C₂ ^ 2 * (n : ℝ) ^ (2 * α) / (n : ℝ) ^ 2) := by
        gcongr
        rw [← hsq_rpow]
        exact hkn_sq
    _ = Real.exp 1 * C₂ ^ 2 * (((j + N₀ : ℕ) : ℝ) ^ (2 - 2 * α))⁻¹ := by
        rw [mul_div_assoc, hrpow_div]; ring

end

end Papers.arxiv_2507_14626
