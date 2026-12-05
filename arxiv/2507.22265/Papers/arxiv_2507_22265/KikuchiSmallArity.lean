module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.Defs
public import Papers.arxiv_2507_22265.SpectralTrace

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Scalar Moment Refutation for Small Arities (`k = 0, 1`)

Provides self-contained even-power moment refutation bounds under `(2 * p)`-wise `η`-biased
distributions for weighted `0`-XOR and `1`-XOR schemes, together with the sharp satisfiability
counterexample showing `m > n` is necessary when `k = 1`.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Direct Scalar Moment Refutation for `k = 0` and `k = 1` (and `k = 1` Counterexample) -/

/-- Even-power moment bound for a weighted signed sum `∑ c ∈ S, w c * signVal (b c)` under a
`(2 * p)`-wise `η`-biased distribution `D`:
`E[(∑ c ∈ S, w c * signVal (b c)) ^ (2 * p)] ≤ (4 * p * #S) ^ p + η * (#S) ^ (2 * p)`. -/
theorem expect_signedSum_pow_le {m p : ℕ} (hp : 0 < p) {η : ℝ} (hη : 0 ≤ η)
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (2 * p) η D)
    (S : Finset (Fin m)) {w : Fin m → ℝ} (hw : ∀ c, |w c| ≤ 1) :
    (∑ b : Fin m → Bool, (D b).toReal * (∑ c ∈ S, w c * signVal (b c)) ^ (2 * p)) ≤
      (4 * (p : ℝ) * (#S : ℝ)) ^ p + η * (#S : ℝ) ^ (2 * p) := by
  classical
  -- Expand `(∑ c ∈ S, w c * signVal (b c)) ^ (2 * p)` over tuples `cs : Fin (2 * p) → Fin m`
  have hexp : ∀ b : Fin m → Bool,
      (∑ c ∈ S, w c * signVal (b c)) ^ (2 * p) =
        ∑ cs : Fin (2 * p) → Fin m,
          if ∀ s : Fin (2 * p), cs s ∈ S then
            (∏ s : Fin (2 * p), w (cs s)) * (∏ s : Fin (2 * p), signVal (b (cs s)))
          else 0 := by
    intro b
    have h1 : (∑ c ∈ S, w c * signVal (b c)) =
        ∑ c : Fin m, if c ∈ S then w c * signVal (b c) else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have h2 : (∑ c : Fin m, if c ∈ S then w c * signVal (b c) else 0) ^ (2 * p) =
        ∏ _s : Fin (2 * p), ∑ c : Fin m, if c ∈ S then w c * signVal (b c) else 0 := by
      simp
    rw [h1, h2, Fintype.prod_sum]
    refine sum_congr rfl fun cs _ ↦ ?_
    by_cases hall : ∀ s : Fin (2 * p), cs s ∈ S
    · rw [ite_eq_left hall]
      have hterm : ∀ s : Fin (2 * p),
          (if cs s ∈ S then w (cs s) * signVal (b (cs s)) else 0) =
            w (cs s) * signVal (b (cs s)) := fun s ↦ ite_eq_left (hall s)
      simp_rw [hterm, prod_mul_distrib]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨s₀, hs₀⟩ := hall
      exact prod_eq_zero (mem_univ s₀) (ite_eq_right hs₀)
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  -- Split into even-multiplicity tuples (`oddSupport cs = ∅`) and non-even tuples
  have hterm : ∀ cs : Fin (2 * p) → Fin m,
      (∑ b : Fin m → Bool, (D b).toReal *
        if ∀ s : Fin (2 * p), cs s ∈ S then
          (∏ s : Fin (2 * p), w (cs s)) * (∏ s : Fin (2 * p), signVal (b (cs s)))
        else 0) ≤
      (if (∀ s, cs s ∈ S) ∧ oddSupport cs = ∅ then (1 : ℝ) else 0) +
      η * (if ∀ s, cs s ∈ S then (1 : ℝ) else 0) := by
    intro cs
    by_cases hall : ∀ s, cs s ∈ S
    · simp_rw [ite_eq_left hall]
      have hcond : ((∀ s, cs s ∈ S) ∧ oddSupport cs = ∅) ↔ oddSupport cs = ∅ :=
        ⟨fun h ↦ h.2, fun h ↦ ⟨hall, h⟩⟩
      simp only [hcond]
      have hw1 : |∏ s : Fin (2 * p), w (cs s)| ≤ 1 := by
        rw [abs_prod]
        have h1 : ∀ T : Finset (Fin (2 * p)), (∏ s ∈ T, |w (cs s)|) ≤ 1 := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [prod_insert ha]
            have hpn : (0 : ℝ) ≤ ∏ x ∈ s, |w (cs x)| :=
              prod_nonneg fun _ _ ↦ abs_nonneg _
            nlinarith [hw (cs a), abs_nonneg (w (cs a))]
        exact h1 univ
      have hpull : (∑ b : Fin m → Bool, (D b).toReal *
          ((∏ s : Fin (2 * p), w (cs s)) * (∏ s : Fin (2 * p), signVal (b (cs s))))) =
          (∏ s : Fin (2 * p), w (cs s)) *
            (∑ b : Fin m → Bool, (D b).toReal * ∏ s : Fin (2 * p), signVal (b (cs s))) := by
        rw [mul_sum]
        refine sum_congr rfl fun b _ ↦ by ring
      rw [hpull]
      by_cases hodd : oddSupport cs = ∅
      · rw [ite_eq_left hodd]
        have hsign : ∀ b : Fin m → Bool, (∏ s : Fin (2 * p), signVal (b (cs s))) = 1 := fun b ↦ by
          rw [prod_signVal_eq_chi_oddSupport, hodd, chi_empty]
        simp_rw [hsign, mul_one, sum_toReal, mul_one]
        linarith [le_abs_self (∏ s : Fin (2 * p), w (cs s))]
      · rw [ite_eq_right hodd, zero_add, mul_one]
        have hne : (oddSupport cs).Nonempty := nonempty_iff_ne_empty.mpr hodd
        have hbias := abs_expect_prod_signVal_le_of_isKWiseSmallBias hD cs hne
        calc _ ≤ |(∏ s : Fin (2 * p), w (cs s)) *
              (∑ b : Fin m → Bool, (D b).toReal * ∏ s : Fin (2 * p), signVal (b (cs s)))| :=
              le_abs_self _
          _ = |∏ s : Fin (2 * p), w (cs s)| *
              |∑ b : Fin m → Bool, (D b).toReal * ∏ s : Fin (2 * p), signVal (b (cs s))| :=
              abs_mul _ _
          _ ≤ 1 * η := mul_le_mul hw1 hbias (abs_nonneg _) zero_le_one
          _ = η := one_mul _
    · simp only [hall, ↓reduceIte, false_and, mul_zero, sum_const_zero, zero_add, le_rfl]
  -- Count even-multiplicity tuples `cs : Fin (2 * p) → Fin m` in `S`: at most `(4 * p * #S) ^ p`
  have hcount_guided : ∀ (L : ℕ) (seen : Finset (Fin m)) (F : Finset (Fin L)),
      #seen + #F ≤ p →
      #({cs : Fin L → Fin m | (∀ s, cs s ∈ S) ∧
        ∀ s, s ∉ F → cs s ∈ seen ∨ ∃ t < s, cs t = cs s} : Finset (Fin L → Fin m)) ≤
      (#S) ^ #F * p ^ (L - #F) := by
    intro L
    induction L with
    | zero =>
      intro seen F _
      have hF0 : #F = 0 := by have := card_le_univ F; simpa using this
      rw [hF0]
      exact (card_le_univ _).trans_eq (by simp)
    | succ L ih =>
      intro seen F hpF
      let e : (Fin (L + 1) → Fin m) ≃ Fin m × (Fin L → Fin m) :=
        (Fin.consEquiv (fun _ ↦ Fin m)).symm
      let F' : Finset (Fin L) := univ.filter (fun s : Fin L ↦ s.succ ∈ F)
      have hFcard : #F = #F' + (if (0 : Fin (L + 1)) ∈ F then 1 else 0) := by
        have hsplit : F = (F'.image Fin.succ) ∪ (if (0 : Fin (L + 1)) ∈ F then {0} else ∅) := by
          ext x
          refine Fin.cases ?_ ?_ x
          · by_cases h0 : (0 : Fin (L + 1)) ∈ F <;> simp [h0]
          · intro s; by_cases h0 : (0 : Fin (L + 1)) ∈ F <;> simp [h0, F', Fin.succ_ne_zero]
        have hdisjF : Disjoint (F'.image Fin.succ)
            (if (0 : Fin (L + 1)) ∈ F then {0} else ∅) := by
          rw [disjoint_left]
          intro x h1 h2
          obtain ⟨s, _, rfl⟩ := mem_image.mp h1
          by_cases h0 : (0 : Fin (L + 1)) ∈ F
          · rw [ite_eq_left h0, mem_singleton] at h2; exact Fin.succ_ne_zero s h2
          · rw [ite_eq_right h0] at h2; exact notMem_empty _ h2
        rw [hsplit, card_union_of_disjoint hdisjF, card_image_of_injective _ (Fin.succ_injective _)]
        by_cases h0 : (0 : Fin (L + 1)) ∈ F <;> simp [h0]
      have hF'le : #F' ≤ L := (card_le_univ F').trans_eq (by simp)
      rw [card_filter, ← e.symm.sum_comp, Fintype.sum_prod_type]
      have hguided_iff : ∀ (c₀ : Fin m) (rest : Fin L → Fin m),
          ((∀ s, e.symm (c₀, rest) s ∈ S) ∧
            ∀ s, s ∉ F → e.symm (c₀, rest) s ∈ seen ∨
              ∃ t < s, e.symm (c₀, rest) t = e.symm (c₀, rest) s) ↔
          (c₀ ∈ S ∧ ((0 : Fin (L + 1)) ∉ F → c₀ ∈ seen)) ∧
          ((∀ s, rest s ∈ S) ∧
            ∀ s, s ∉ F' → rest s ∈ insert c₀ seen ∨ ∃ t < s, rest t = rest s) := by
        intro c₀ rest
        constructor
        · rintro ⟨hS, hg⟩
          have hc0 : c₀ ∈ S := by simpa [e] using hS 0
          have h0seen : (0 : Fin (L + 1)) ∉ F → c₀ ∈ seen := fun h0F ↦ by
            rcases hg 0 h0F with h | ⟨t, ht, _⟩
            · simpa [e] using h
            · exact absurd ht (Fin.not_lt_zero t)
          refine ⟨⟨hc0, h0seen⟩, fun s ↦ by simpa [e] using hS s.succ, fun s hsF' ↦ ?_⟩
          have hsF : s.succ ∉ F := by simpa [F'] using hsF'
          rcases hg s.succ hsF with h | ⟨t, ht, hEq⟩
          · exact Or.inl (mem_insert_of_mem (by simpa [e] using h))
          · refine Fin.cases ?_ ?_ t ht hEq
            · intro _ hEq0; exact Or.inl (mem_insert.mpr (Or.inl (by simpa [e] using hEq0.symm)))
            · intro t' ht' hEq'
              exact Or.inr ⟨t', Fin.succ_lt_succ_iff.mp ht', by simpa [e] using hEq'⟩
        · rintro ⟨⟨hc0, h0seen⟩, hSrest, hgrest⟩
          refine ⟨fun s ↦ Fin.cases (by simpa [e] using hc0)
              (fun s' ↦ by simpa [e] using hSrest s') s, fun s hsF ↦ ?_⟩
          refine Fin.cases ?_ ?_ s hsF
          · intro h0F; exact Or.inl (by simpa [e] using h0seen h0F)
          · intro s' hs'F
            have hs'F' : s' ∉ F' := by simpa [F'] using hs'F
            rcases hgrest s' hs'F' with h | ⟨t', ht', hEq'⟩
            · rcases mem_insert.mp h with hEq | hseen
              · exact Or.inr ⟨0, Fin.succ_pos s', by simpa [e] using hEq.symm⟩
              · exact Or.inl (by simpa [e] using hseen)
            · exact Or.inr ⟨t'.succ, Fin.succ_lt_succ_iff.mpr ht', by simpa [e] using hEq'⟩
      by_cases h0F : (0 : Fin (L + 1)) ∈ F
      · have hcardEq : #F = #F' + 1 := by simpa [h0F] using hFcard
        have hexp1 : L + 1 - #F = L - #F' := by omega
        rw [hexp1, hcardEq, pow_succ', mul_assoc]
        calc ∑ c₀ : Fin m, ∑ rest : Fin L → Fin m, _
            ≤ ∑ c₀ : Fin m, if c₀ ∈ S then (#S) ^ #F' * p ^ (L - #F') else 0 := by
              refine sum_le_sum fun c₀ _ ↦ ?_
              by_cases hc0 : c₀ ∈ S
              · rw [ite_eq_left hc0]
                have hinner :
                    (∑ rest : Fin L → Fin m,
                      if (∀ s, e.symm (c₀, rest) s ∈ S) ∧
                        ∀ s, s ∉ F → e.symm (c₀, rest) s ∈ seen ∨
                          ∃ t < s, e.symm (c₀, rest) t = e.symm (c₀, rest) s
                      then 1 else 0) =
                    #({rest : Fin L → Fin m | (∀ s, rest s ∈ S) ∧
                      ∀ s, s ∉ F' → rest s ∈ insert c₀ seen ∨ ∃ t < s, rest t = rest s} :
                        Finset (Fin L → Fin m)) := by
                  rw [card_filter]
                  refine sum_congr rfl fun rest _ ↦ ?_
                  simp only [hguided_iff c₀ rest, hc0, true_and, h0F, not_true_eq_false,
                    IsEmpty.forall_iff]
                rw [hinner]
                exact ih (insert c₀ seen) F' (by have := card_insert_le c₀ seen; omega)
              · rw [ite_eq_right hc0]
                refine le_of_eq (sum_eq_zero fun rest _ ↦ ?_)
                have hnot : ¬((∀ s, e.symm (c₀, rest) s ∈ S) ∧ _) := fun h ↦
                  hc0 ((hguided_iff c₀ rest).mp h).1.1
                rw [ite_eq_right hnot]
          _ = #S * ((#S) ^ #F' * p ^ (L - #F')) := by
              rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]
      · have hcardEq : #F = #F' := by simpa [h0F] using hFcard
        have hexp1 : L + 1 - #F = (L - #F') + 1 := by omega
        rw [hexp1, hcardEq, pow_succ', ← mul_assoc, mul_comm ((#S) ^ #F') p, mul_assoc]
        calc ∑ c₀ : Fin m, ∑ rest : Fin L → Fin m, _
            ≤ ∑ c₀ : Fin m, if c₀ ∈ seen then (#S) ^ #F' * p ^ (L - #F') else 0 := by
              refine sum_le_sum fun c₀ _ ↦ ?_
              by_cases hc0 : c₀ ∈ seen
              · rw [ite_eq_left hc0]
                have hinner :
                    (∑ rest : Fin L → Fin m,
                      if (∀ s, e.symm (c₀, rest) s ∈ S) ∧
                        ∀ s, s ∉ F → e.symm (c₀, rest) s ∈ seen ∨
                          ∃ t < s, e.symm (c₀, rest) t = e.symm (c₀, rest) s
                      then 1 else 0) ≤
                    #({rest : Fin L → Fin m | (∀ s, rest s ∈ S) ∧
                      ∀ s, s ∉ F' → rest s ∈ insert c₀ seen ∨ ∃ t < s, rest t = rest s} :
                        Finset (Fin L → Fin m)) := by
                  rw [card_filter]
                  refine sum_le_sum fun rest _ ↦ ?_
                  simp only [hguided_iff c₀ rest]
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exact absurd h1.2 h2
                  · exact Nat.zero_le _
                  · exact le_rfl
                exact hinner.trans (ih (insert c₀ seen) F' (by
                  rw [insert_eq_of_mem hc0]; omega))
              · rw [ite_eq_right hc0]
                refine le_of_eq (sum_eq_zero fun rest _ ↦ ?_)
                have hnot : ¬((∀ s, e.symm (c₀, rest) s ∈ S) ∧ _) := fun h ↦
                  hc0 (((hguided_iff c₀ rest).mp h).1.2 h0F)
                rw [ite_eq_right hnot]
          _ = #seen * ((#S) ^ #F' * p ^ (L - #F')) := by
              rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]
          _ ≤ p * ((#S) ^ #F' * p ^ (L - #F')) := Nat.mul_le_mul_right _ (by omega)
  have hcount_even : (#({cs : Fin (2 * p) → Fin m |
      (∀ s, cs s ∈ S) ∧ oddSupport cs = ∅} : Finset (Fin (2 * p) → Fin m)) : ℝ) ≤
      (4 * (p : ℝ) * (#S : ℝ)) ^ p := by
    by_cases hS0 : #S = 0
    · have hempty : ({cs : Fin (2 * p) → Fin m |
          (∀ s, cs s ∈ S) ∧ oddSupport cs = ∅} : Finset (Fin (2 * p) → Fin m)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro cs hcs
        have h0 := (mem_filter.mp hcs).2.1 ⟨0, by omega⟩
        rw [card_eq_zero.mp hS0] at h0
        exact notMem_empty _ h0
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    · have hS1 : 1 ≤ #S := Nat.pos_of_ne_zero hS0
      -- Cover by `F` with `#F ≤ p`
      have hcov : ({cs : Fin (2 * p) → Fin m |
            (∀ s, cs s ∈ S) ∧ oddSupport cs = ∅} : Finset (Fin (2 * p) → Fin m)) ⊆
          (univ.filter (fun F : Finset (Fin (2 * p)) ↦ #F ≤ p)).biUnion (fun F ↦
            univ.filter (fun cs : Fin (2 * p) → Fin m ↦
              (∀ s, cs s ∈ S) ∧ ∀ s, s ∉ F → cs s ∈ (∅ : Finset (Fin m)) ∨
                ∃ t < s, cs t = cs s)) := by
        intro cs hcs
        have hc := (mem_filter.mp hcs).2
        let F₀ : Finset (Fin (2 * p)) :=
          univ.filter (fun s : Fin (2 * p) ↦ ∀ t : Fin (2 * p), t < s → cs t ≠ cs s)
        have hF₀ : #F₀ ≤ p := by
          simpa [F₀] using card_firstOccurrences_le_div_two hc.2
        refine mem_biUnion.mpr ⟨F₀, mem_filter.mpr ⟨mem_univ _, hF₀⟩,
          mem_filter.mpr ⟨mem_univ _, hc.1, fun s hs ↦ ?_⟩⟩
        have hnot : ¬∀ t : Fin (2 * p), t < s → cs t ≠ cs s :=
          fun hall ↦ hs (mem_filter.mpr ⟨mem_univ _, hall⟩)
        push Not at hnot
        exact Or.inr hnot
      -- Note `(#S)^f * p^(2p - f) ≤ (#S)^p * p^p` ONLY if `p ≤ #S`! What if `#S < p`?
      -- Wait: if `#S < p`, trivially ALL `(#S)^(2p) ≤ (p * #S)^p` directly!!
      by_cases hSp : #S ≤ p
      · have htriv : #({cs : Fin (2 * p) → Fin m |
            (∀ s, cs s ∈ S) ∧ oddSupport cs = ∅} : Finset (Fin (2 * p) → Fin m)) ≤
            (#S) ^ (2 * p) := by
          calc _ ≤ #({cs : Fin (2 * p) → Fin m | ∀ s, cs s ∈ S} :
                Finset (Fin (2 * p) → Fin m)) :=
                card_le_card (fun cs hcs ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcs).2.1⟩)
            _ = (#S) ^ (2 * p) := by
                have heq : ({cs : Fin (2 * p) → Fin m | ∀ s, cs s ∈ S} :
                    Finset (Fin (2 * p) → Fin m)) = Fintype.piFinset (fun _ ↦ S) := by
                  ext cs; simp [Fintype.mem_piFinset]
                rw [heq, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
        have hpow_le : ((#S : ℝ)) ^ (2 * p) ≤ (4 * (p : ℝ) * (#S : ℝ)) ^ p := by
          rw [pow_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ p
          have hSpR : (#S : ℝ) ≤ p := by exact_mod_cast hSp
          nlinarith [Nat.cast_nonneg (α := ℝ) #S]
        exact (Nat.cast_le.mpr htriv).trans (by simpa using hpow_le)
      · have hpS : p ≤ #S := by omega
        have hnat : #({cs : Fin (2 * p) → Fin m |
            (∀ s, cs s ∈ S) ∧ oddSupport cs = ∅} : Finset (Fin (2 * p) → Fin m)) ≤
            (4 * p * #S) ^ p := by
          calc _ ≤ #((univ.filter (fun F : Finset (Fin (2 * p)) ↦ #F ≤ p)).biUnion (fun F ↦
                univ.filter (fun cs : Fin (2 * p) → Fin m ↦
                  (∀ s, cs s ∈ S) ∧ ∀ s, s ∉ F → cs s ∈ (∅ : Finset (Fin m)) ∨
                    ∃ t < s, cs t = cs s))) := card_le_card hcov
            _ ≤ ∑ F ∈ univ.filter (fun F : Finset (Fin (2 * p)) ↦ #F ≤ p),
                  #({cs : Fin (2 * p) → Fin m |
                    (∀ s, cs s ∈ S) ∧ ∀ s, s ∉ F → cs s ∈ (∅ : Finset (Fin m)) ∨
                      ∃ t < s, cs t = cs s} : Finset (Fin (2 * p) → Fin m)) := card_biUnion_le
            _ ≤ ∑ F ∈ univ.filter (fun F : Finset (Fin (2 * p)) ↦ #F ≤ p),
                  (#S) ^ #F * p ^ (2 * p - #F) := by
                  refine sum_le_sum fun F hF ↦ hcount_guided (2 * p) ∅ F (by
                    have := (mem_filter.mp hF).2; simp; omega)
            _ ≤ ∑ _F ∈ univ.filter (fun F : Finset (Fin (2 * p)) ↦ #F ≤ p),
                  (p * #S) ^ p := by
                  refine sum_le_sum fun F hF ↦ ?_
                  have hFp : #F ≤ p := (mem_filter.mp hF).2
                  rw [mul_pow]
                  have hsplit : 2 * p - #F = p + (p - #F) := by omega
                  rw [hsplit, pow_add]
                  calc (#S) ^ #F * (p ^ p * p ^ (p - #F))
                      = p ^ p * ((#S) ^ #F * p ^ (p - #F)) := by ring
                    _ ≤ p ^ p * ((#S) ^ #F * (#S) ^ (p - #F)) :=
                        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpS _))
                    _ = p ^ p * (#S) ^ p := by rw [← pow_add, Nat.add_sub_of_le hFp]
            _ = #(univ.filter (fun F : Finset (Fin (2 * p)) ↦ #F ≤ p)) * (p * #S) ^ p := by
                  simp
            _ ≤ 4 ^ p * (p * #S) ^ p := by
                  refine Nat.mul_le_mul_right _ ?_
                  calc _ ≤ #(univ : Finset (Finset (Fin (2 * p)))) := card_filter_le _ _
                    _ = 2 ^ (2 * p) := by simp
                    _ = 4 ^ p := by rw [pow_mul]; norm_num
            _ = (4 * p * #S) ^ p := by rw [← mul_pow, mul_assoc]
        exact_mod_cast hnat
  have hcount_all : (#({cs : Fin (2 * p) → Fin m | ∀ s, cs s ∈ S} :
      Finset (Fin (2 * p) → Fin m)) : ℝ) = (#S : ℝ) ^ (2 * p) := by
    have heq : ({cs : Fin (2 * p) → Fin m | ∀ s, cs s ∈ S} :
        Finset (Fin (2 * p) → Fin m)) = Fintype.piFinset (fun _ ↦ S) := by
      ext cs; simp [Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    push_cast; rfl
  calc ∑ cs : Fin (2 * p) → Fin m, _
      ≤ ∑ cs : Fin (2 * p) → Fin m,
          ((if (∀ s, cs s ∈ S) ∧ oddSupport cs = ∅ then (1 : ℝ) else 0) +
            η * (if ∀ s, cs s ∈ S then (1 : ℝ) else 0)) := sum_le_sum fun cs _ ↦ hterm cs
    _ = (#({cs : Fin (2 * p) → Fin m |
          (∀ s, cs s ∈ S) ∧ oddSupport cs = ∅} : Finset (Fin (2 * p) → Fin m)) : ℝ) +
        η * (#({cs : Fin (2 * p) → Fin m | ∀ s, cs s ∈ S} :
          Finset (Fin (2 * p) → Fin m)) : ℝ) := by
        rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter]
        simp
    _ ≤ (4 * (p : ℝ) * (#S : ℝ)) ^ p + η * (#S : ℝ) ^ (2 * p) := by
        rw [hcount_all]; gcongr

/-- **Direct `0`-XOR Refutation Bound**: for any weighted `0`-XOR scheme `ψ` and `(2 * p)`-wise
`η`-biased `D`, `Pr[ψ.val b > ε] ≤ (4 * p / (ε ^ 2 * m)) ^ p + η / ε ^ (2 * p)`. -/
theorem refute_zero_xor_prob {n m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (2 * p) η D)
    (ψ : WeightedKXORScheme 0 n m) :
    (D.toOuterMeasure {b | ε < ψ.val b}).toReal ≤
      (4 * (p : ℝ) / (ε ^ 2 * (m : ℝ))) ^ p + η / ε ^ (2 * p) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hval_eq : ∀ b : Fin m → Bool,
      ψ.val b = |(∑ c : Fin m, ψ.weights c * signVal (b c)) / m| := by
    intro b
    have heval : ∀ x : Fin n → Bool,
        ψ.eval b x = (∑ c : Fin m, ψ.weights c * signVal (b c)) / m := by
      intro x
      rw [WeightedKXORScheme.eval_eq_sum_div]
      congr 1
      refine sum_congr rfl fun c _ ↦ ?_
      have he0 : ψ.hypergraph.edges c = ∅ := card_eq_zero.mp (ψ.hypergraph.card_eq c)
      rw [he0, chi_empty, mul_one]
    apply le_antisymm
    · rw [WeightedKXORScheme.val_le_iff]; intro x; rw [heval x]
    · rw [← heval (fun _ ↦ false)]; exact ψ.abs_eval_le_val b _
  have hset : {b : Fin m → Bool | ε < ψ.val b} =
      {b : Fin m → Bool |
        (ε * m) ^ (2 * p) < (∑ c : Fin m, ψ.weights c * signVal (b c)) ^ (2 * p)} := by
    ext b
    simp only [Set.mem_ofPred_eq, hval_eq, abs_div, abs_of_pos hmR, lt_div_iff₀ hmR]
    constructor
    · intro h
      have h1 : (ε * m) ^ (2 * p) < |∑ c : Fin m, ψ.weights c * signVal (b c)| ^ (2 * p) :=
        pow_lt_pow_left₀ h (by positivity) (by omega)
      rwa [pow_mul |∑ c : Fin m, ψ.weights c * signVal (b c)| 2 p, sq_abs, ← pow_mul] at h1
    · intro h
      rw [pow_mul (∑ c : Fin m, ψ.weights c * signVal (b c)) 2 p,
        ← sq_abs (∑ c : Fin m, ψ.weights c * signVal (b c)), ← pow_mul] at h
      exact lt_of_pow_lt_pow_left₀ (2 * p) (abs_nonneg _) h
  rw [hset]
  have hmarkov := pmf_prob_gt_le_expect_div D
    (X := fun b ↦ (∑ c : Fin m, ψ.weights c * signVal (b c)) ^ (2 * p))
    (t := (ε * (m : ℝ)) ^ (2 * p))
    (fun b ↦ by rw [pow_mul]; positivity) (pow_pos (by positivity) (2 * p))
  have hmom := expect_signedSum_pow_le hp hη hD univ ψ.abs_weight_le_one
  simp only [card_univ, Fintype.card_fin] at hmom
  calc (D.toOuterMeasure _).toReal
      ≤ (∑ b, (D b).toReal * (∑ c : Fin m, ψ.weights c * signVal (b c)) ^ (2 * p)) /
          (ε * m) ^ (2 * p) := hmarkov
    _ ≤ ((4 * (p : ℝ) * (m : ℝ)) ^ p + η * (m : ℝ) ^ (2 * p)) / (ε * m) ^ (2 * p) := by gcongr
    _ = (4 * (p : ℝ) / (ε ^ 2 * (m : ℝ))) ^ p + η / ε ^ (2 * p) := by
        rw [add_div]
        congr 1
        · rw [pow_mul (ε * (m : ℝ)) 2 p, ← div_pow]
          congr 1; field_simp
        · rw [mul_pow]; field_simp

/-- **Direct `1`-XOR Refutation Bound**: for any weighted `1`-XOR scheme `ψ` and `(2 * p)`-wise
`η`-biased `D`, `Pr[ψ.val b > ε] ≤ n * ((16 * p * n / (ε ^ 2 * m)) ^ p + η * (2 / ε) ^ (2 * p))`. -/
theorem refute_one_xor_prob {n m p : ℕ} (hn : 0 < n) (hm : 0 < m) (hp : 0 < p)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (2 * p) η D)
    (ψ : WeightedKXORScheme 1 n m) :
    (D.toOuterMeasure {b | ε < ψ.val b}).toReal ≤
      (n : ℝ) * ((16 * (p : ℝ) * (n : ℝ) / (ε ^ 2 * (m : ℝ))) ^ p +
        η * (2 / ε) ^ (2 * p)) := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let bucket (v : Fin n) : Finset (Fin m) := univ.filter (fun c ↦ ψ.hypergraph.edges c = {v})
  let lam (v : Fin n) : ℝ := (ε / 2) * max (#(bucket v) : ℝ) ((m : ℝ) / n)
  have hlam_pos : ∀ v, 0 < lam v := fun v ↦
    mul_pos (by positivity) (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  have hsum_lam : (∑ v : Fin n, lam v) ≤ ε * m := by
    have hdisj : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint bucket := by
      intro v₁ _ v₂ _ hne
      change Disjoint (bucket v₁) (bucket v₂)
      rw [disjoint_left]
      intro c h1 h2
      have e1 := (mem_filter.mp h1).2
      have e2 := (mem_filter.mp h2).2
      exact hne (singleton_injective (e1.symm.trans e2))
    have hcov : (univ : Finset (Fin n)).biUnion bucket = univ := by
      ext c
      simp only [mem_biUnion, mem_univ, true_and, bucket, mem_filter, iff_true]
      obtain ⟨v, hv⟩ := card_eq_one.mp (ψ.hypergraph.card_eq c)
      exact ⟨v, hv⟩
    have hsum_card : (∑ v : Fin n, (#(bucket v) : ℝ)) = m := by
      have hnat : ∑ v : Fin n, #(bucket v) = m := by
        rw [← card_biUnion hdisj, hcov, card_univ, Fintype.card_fin]
      exact_mod_cast hnat
    calc ∑ v : Fin n, lam v
        ≤ ∑ v : Fin n, (ε / 2) * ((#(bucket v) : ℝ) + (m : ℝ) / n) := by
          refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
            (max_le (by linarith [show (0 : ℝ) ≤ (m : ℝ) / n by positivity])
              (by linarith [Nat.cast_nonneg (α := ℝ) #(bucket v)])) (by positivity)
      _ = (ε / 2) * ((∑ v : Fin n, (#(bucket v) : ℝ)) + (n : ℝ) * ((m : ℝ) / n)) := by
          rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ε * m := by rw [hsum_card]; field_simp; ring
  -- If `∀ v, |∑ c ∈ bucket v, w c * signVal (b c)| ≤ lam v`, then `ψ.val b ≤ ε`
  have hsub : {b : Fin m → Bool | ε < ψ.val b} ⊆
      ⋃ v ∈ (univ : Finset (Fin n)),
        {b : Fin m → Bool | (lam v) ^ (2 * p) <
          (∑ c ∈ bucket v, ψ.weights c * signVal (b c)) ^ (2 * p)} := by
    intro b hb
    by_contra hnot
    simp only [Set.mem_iUnion, mem_univ, true_imp_iff, Set.mem_ofPred_eq, not_exists,
      not_lt] at hnot
    have hval_le : ψ.val b ≤ ε := by
      rw [WeightedKXORScheme.val_le_iff]
      intro x
      have hdisj : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint bucket := by
        intro v₁ _ v₂ _ hne
        change Disjoint (bucket v₁) (bucket v₂)
        rw [disjoint_left]
        intro c h1 h2
        exact hne (singleton_injective ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
      have hcov : (univ : Finset (Fin n)).biUnion bucket = univ := by
        ext c
        simp only [mem_biUnion, mem_univ, true_and, bucket, mem_filter, iff_true]
        exact card_eq_one.mp (ψ.hypergraph.card_eq c)
      rw [WeightedKXORScheme.eval_eq_sum_div, abs_div, abs_of_pos hmR, div_le_iff₀ hmR, ← hcov,
        sum_biUnion hdisj]
      have hper_v : ∀ v : Fin n,
          |∑ c ∈ bucket v, ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x| ≤
            lam v := by
        intro v
        have heq : (∑ c ∈ bucket v, ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) =
            (∑ c ∈ bucket v, ψ.weights c * signVal (b c)) * signVal (x v) := by
          rw [sum_mul]
          refine sum_congr rfl fun c hc ↦ ?_
          rw [(mem_filter.mp hc).2, chi_singleton]
        rw [heq, abs_mul, abs_signVal, mul_one]
        have hpow := hnot v
        rw [pow_mul (∑ c ∈ bucket v, ψ.weights c * signVal (b c)) 2 p,
          ← sq_abs (∑ c ∈ bucket v, ψ.weights c * signVal (b c)), ← pow_mul] at hpow
        exact le_of_pow_le_pow_left₀ (by omega) (hlam_pos v).le hpow
      calc |∑ v : Fin n, ∑ c ∈ bucket v,
            ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x|
          ≤ ∑ v : Fin n,
              |∑ c ∈ bucket v, ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : Fin n, lam v := sum_le_sum fun v _ ↦ hper_v v
        _ ≤ ε * m := hsum_lam
    exact not_le_of_gt hb hval_le
  have hunion := pmf_prob_biUnion_le D (univ : Finset (Fin n))
    (fun v ↦ {b : Fin m → Bool | (lam v) ^ (2 * p) <
      (∑ c ∈ bucket v, ψ.weights c * signVal (b c)) ^ (2 * p)})
  have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)
  have hper_v : ∀ v : Fin n,
      (D.toOuterMeasure {b : Fin m → Bool | (lam v) ^ (2 * p) <
        (∑ c ∈ bucket v, ψ.weights c * signVal (b c)) ^ (2 * p)}).toReal ≤
      (16 * (p : ℝ) * (n : ℝ) / (ε ^ 2 * (m : ℝ))) ^ p + η * (2 / ε) ^ (2 * p) := by
    intro v
    have hmarkov := pmf_prob_gt_le_expect_div D
      (X := fun b ↦ (∑ c ∈ bucket v, ψ.weights c * signVal (b c)) ^ (2 * p))
      (fun b ↦ by rw [pow_mul]; positivity) (pow_pos (hlam_pos v) (2 * p))
    have hmom := expect_signedSum_pow_le hp hη hD (bucket v) ψ.abs_weight_le_one
    have hM_le_max : (#(bucket v) : ℝ) ≤ max (#(bucket v) : ℝ) ((m : ℝ) / n) := le_max_left _ _
    have hmn_le_max : (m : ℝ) / n ≤ max (#(bucket v) : ℝ) ((m : ℝ) / n) := le_max_right _ _
    have hmax_pos : 0 < max (#(bucket v) : ℝ) ((m : ℝ) / n) :=
      lt_of_lt_of_le (by positivity) hmn_le_max
    have hbase1 : 4 * (p : ℝ) * (#(bucket v) : ℝ) / (lam v) ^ 2 ≤
        16 * (p : ℝ) * (n : ℝ) / (ε ^ 2 * (m : ℝ)) := by
      have hlam_sq : (lam v) ^ 2 = (ε ^ 2 / 4) * (max (#(bucket v) : ℝ) ((m : ℝ) / n)) ^ 2 := by
        unfold lam; ring
      rw [hlam_sq]
      calc 4 * (p : ℝ) * (#(bucket v) : ℝ) /
            ((ε ^ 2 / 4) * (max (#(bucket v) : ℝ) ((m : ℝ) / n)) ^ 2)
          ≤ 4 * (p : ℝ) * max (#(bucket v) : ℝ) ((m : ℝ) / n) /
            ((ε ^ 2 / 4) * (max (#(bucket v) : ℝ) ((m : ℝ) / n)) ^ 2) := by gcongr
        _ = 16 * (p : ℝ) / (ε ^ 2 * max (#(bucket v) : ℝ) ((m : ℝ) / n)) := by field_simp; ring
        _ ≤ 16 * (p : ℝ) / (ε ^ 2 * ((m : ℝ) / n)) := by gcongr
        _ = 16 * (p : ℝ) * (n : ℝ) / (ε ^ 2 * (m : ℝ)) := by field_simp
    have hbase2 : (#(bucket v) : ℝ) / lam v ≤ 2 / ε := by
      unfold lam
      calc (#(bucket v) : ℝ) / ((ε / 2) * max (#(bucket v) : ℝ) ((m : ℝ) / n))
          ≤ max (#(bucket v) : ℝ) ((m : ℝ) / n) /
              ((ε / 2) * max (#(bucket v) : ℝ) ((m : ℝ) / n)) := by gcongr
        _ = 2 / ε := by field_simp
    calc (D.toOuterMeasure _).toReal
        ≤ ((4 * (p : ℝ) * (#(bucket v) : ℝ)) ^ p + η * (#(bucket v) : ℝ) ^ (2 * p)) /
            (lam v) ^ (2 * p) :=
          hmarkov.trans (div_le_div_of_nonneg_right hmom (by positivity))
      _ = (4 * (p : ℝ) * (#(bucket v) : ℝ) / (lam v) ^ 2) ^ p +
            η * ((#(bucket v) : ℝ) / lam v) ^ (2 * p) := by
          rw [add_div]
          congr 1
          · rw [pow_mul (lam v) 2 p, ← div_pow]
          · rw [mul_div_assoc, ← div_pow]
      _ ≤ (16 * (p : ℝ) * (n : ℝ) / (ε ^ 2 * (m : ℝ))) ^ p + η * (2 / ε) ^ (2 * p) := by
          gcongr
  calc (D.toOuterMeasure {b | ε < ψ.val b}).toReal
      ≤ ∑ v : Fin n, _ := hmono.trans hunion
    _ ≤ ∑ _v : Fin n, _ := sum_le_sum fun v _ ↦ hper_v v
    _ = (n : ℝ) * _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Sharpness Counterexample for `k = 1` with `m ≤ n`**: whenever `m ≤ n`, the `1`-uniform
hypergraph with `m` distinct singleton clauses `{0}, ..., {m - 1}` is 100% satisfiable
(`xorVal H b = 1`) for EVERY right-hand side `b : Fin m → Bool`. Hence Theorem 7 requires `k ≥ 2`
(as `main.tex:567` implicitly assumes `k ≥ 3` for odd arities). -/
theorem one_xor_satisfiable_of_le {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ H : UniformMultiHypergraph 1 n m, ∀ b : Fin m → Bool, H.xorVal b = 1 := by
  let H : UniformMultiHypergraph 1 n m :=
    { edges := fun c ↦ {⟨c.val, lt_of_lt_of_le c.isLt hmn⟩}
      card_eq := fun _ ↦ card_singleton _ }
  refine ⟨H, fun b ↦ ?_⟩
  rw [UniformMultiHypergraph.xorVal_eq]
  apply le_antisymm (H.toKXORScheme.val_le_one b)
  let x : Fin n → Bool := fun v ↦ if hv : v.val < m then b ⟨v.val, hv⟩ else false
  have heval : H.toKXORScheme.eval b x = 1 := by
    rw [WeightedKXORScheme.eval_eq_sum_div]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hterm : ∀ c : Fin m,
        H.toKXORScheme.weights c * signVal (b c) * chi ℝ (H.toKXORScheme.hypergraph.edges c) x =
          1 := by
      intro c
      simp only [UniformMultiHypergraph.toKXORScheme_weights,
        UniformMultiHypergraph.toKXORScheme_hypergraph, one_mul, H, chi_singleton, x, c.isLt,
        ↓reduceDIte, signVal_mul_signVal, ↓reduceIte]
    simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hmR]
  have hle := H.toKXORScheme.abs_eval_le_val b x
  rw [heval, abs_one] at hle
  exact hle

end Papers.arxiv_2507_22265
