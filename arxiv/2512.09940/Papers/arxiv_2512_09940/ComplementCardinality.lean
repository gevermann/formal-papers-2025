module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Johnston, "Totalities of Infinite
   Sets", arXiv:2512.09940 (v2), https://arxiv.org/abs/2512.09940. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NormalNumber.Basic
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2512_09940.Defs

import PaperLib.Analysis.Real.RadixExpansion
import PaperLib.NumberTheory.Equidistribution.NormalNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Complement-Refined Cardinality of Real Sets

This module formalizes Section 1 (Definition 1 and its concrete examples, including base-10 normal
numbers) of William Johnston, *Totalities of Infinite Sets* (`arXiv:2512.09940v2`).

## Main declarations

- `Papers.arxiv_2512_09940.CompCard.chain_lt` and
  `Papers.arxiv_2512_09940.compCard_aleph1SubFin_anti`: the strict order chain
  `n < ℵ₀ < ℵ₁ \ ℵ₁ < ℵ₁ \ ℵ₀ < ℵ₁ \ n` and finite-complement anti-monotonicity on `CompCard`.
- `Papers.arxiv_2512_09940.realCompCard_mono` and `isTotality_realCompCard`: monotonicity and
  totality property of `realCompCard`.
- `Papers.arxiv_2512_09940.realCompCard_eq_of_equiv`: unconditional invariance under set and
  complement bijections (without assuming CH).
- `Papers.arxiv_2512_09940.realCompCard_eq_iff_equiv`,
  `Papers.arxiv_2512_09940.not_realCompCard_imp_equiv_of_not_ch`, and
  `Papers.arxiv_2512_09940.realCompCard_eq_iff_equiv_iff_ch`: bijective-equivalence
  characterization of `realCompCard` and its equivalence with `Cardinal.ContinuumHypothesis`.
- `Papers.arxiv_2512_09940.realCompCard_surjective`: explicit surjectivity of `realCompCard`
  onto `CompCard`.
- `Papers.arxiv_2512_09940.unitIntervalInterleave`,
  `Papers.arxiv_2512_09940.unitIntervalInterleaveEquiv`,
  `Papers.arxiv_2512_09940.range_unitIntervalInterleave_subset`, and
  `Papers.arxiv_2512_09940.realCompCard_normalNumbersBase10`: digit-interleaving bijection from
  `[0, 1]` onto a subset of `[0, 1] \ normalNumbersBase10` omitting every nonzero repeated digit
  `rr`, and Borel's 1909 theorem showing `|𝐍| = ℵ₁ \ ℵ₁ < ℵ₁ \ ℵ₀ = |𝕀|`.

## Source correspondence

- `TotalitiesOfInfiniteSetsArXiv.tex`, Section 1, Definition 1 (lines 163–170) and Examples
  (lines 173–177).
-/

public section

namespace Papers.arxiv_2512_09940

open Set Cardinal MeasureTheory Filter

namespace CompCard

/-- The strict comparison chain of Definition 1:
`n < ℵ₀ < ℵ₁ \ ℵ₁ < ℵ₁ \ ℵ₀ < ℵ₁ \ n` for every `n : ℕ`. -/
theorem chain_lt (n : ℕ) :
    CompCard.fin n < CompCard.aleph0 ∧
      CompCard.aleph0 < CompCard.aleph1SubAleph1 ∧
      CompCard.aleph1SubAleph1 < CompCard.aleph1SubAleph0 ∧
      CompCard.aleph1SubAleph0 < CompCard.aleph1SubFin n :=
  ⟨fin_lt_aleph0 n, aleph0_lt_aleph1SubAleph1, aleph1SubAleph1_lt_aleph1SubAleph0,
    (aleph1SubAleph0_lt_aleph1SubFin (n + 1)).trans
      (aleph1SubFin_lt_aleph1SubFin_iff.mpr n.lt_succ_self)⟩

end CompCard

private theorem not_countable_real_univ : ¬ (Set.univ : Set ℝ).Countable := by
  intro hc
  have hle : (#(Set.univ : Set ℝ)) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [Cardinal.mk_univ, Cardinal.mk_real] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

private theorem not_countable_real_Ioo {a b : ℝ} (hab : a < b) :
    ¬ (Set.Ioo a b).Countable := by
  intro hc
  have hle : (#(Set.Ioo a b)) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [Cardinal.mk_Ioo_real hab] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

theorem realCompCard_empty : realCompCard ∅ = .fin 0 := by
  simp

@[simp]
theorem realCompCard_univ : realCompCard Set.univ = .aleph1SubFin 0 := by
  rw [realCompCard_of_uncountable_compl_finite not_countable_real_univ (by simp)]
  simp

/-- Finite-complement anti-monotonicity in `CompCard`: for `n < m`,
`CompCard.aleph1SubFin m < CompCard.aleph1SubFin n` (removing more elements leaves a strictly
smaller subset, preserving monotonicity of `realCompCard`), witnessed on `ℝ \ {0, 1}` vs
`ℝ \ {0}`. -/
theorem compCard_aleph1SubFin_anti {n m : ℕ} (hnm : n < m) :
    CompCard.aleph1SubFin m < CompCard.aleph1SubFin n ∧
      realCompCard ({(0 : ℝ), 1}ᶜ) < realCompCard ({(0 : ℝ)}ᶜ) := by
  refine ⟨CompCard.aleph1SubFin_lt_aleph1SubFin_iff.mpr hnm, ?_⟩
  have hu01 : ¬ ({(0 : ℝ), 1}ᶜ : Set ℝ).Countable := fun hc ↦
    not_countable_real_univ
      (by simpa using (Set.toFinite ({(0 : ℝ), 1} : Set ℝ)).countable.union hc)
  have hu0 : ¬ ({(0 : ℝ)}ᶜ : Set ℝ).Countable := fun hc ↦
    not_countable_real_univ
      (by simpa using (Set.finite_singleton (0 : ℝ)).countable.union hc)
  rw [realCompCard_of_uncountable_compl_finite hu01 (by simp),
    realCompCard_of_uncountable_compl_finite hu0 (by simp)]
  simp only [compl_compl, CompCard.aleph1SubFin_lt_aleph1SubFin_iff, Set.ncard_singleton]
  have h01 : ({(0 : ℝ), 1} : Set ℝ).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
  omega

/-- Monotonicity of `realCompCard`: if `A ⊆ B`, then `realCompCard A ≤ realCompCard B`. -/
theorem realCompCard_mono : Monotone realCompCard := by
  intro A B hAB
  by_cases hBf : B.Finite
  · have hAf : A.Finite := hBf.subset hAB
    rw [realCompCard_of_finite hAf, realCompCard_of_finite hBf]
    exact CompCard.fin_le_fin_iff.mpr (Set.ncard_le_ncard hAB hBf)
  · by_cases hAf : A.Finite
    · rw [realCompCard_of_finite hAf]
      by_cases hBc : B.Countable
      · rw [realCompCard_of_countable_infinite hBf hBc]
        exact (CompCard.fin_lt_aleph0 _).le
      · have hB_ge : CompCard.aleph1SubAleph1 ≤ realCompCard B := by
          by_cases hBcf : Bᶜ.Finite
          · rw [realCompCard_of_uncountable_compl_finite hBc hBcf]
            have hc := CompCard.chain_lt Bᶜ.ncard
            exact (hc.2.2.1.trans hc.2.2.2).le
          · by_cases hBcc : Bᶜ.Countable
            · rw [realCompCard_of_uncountable_compl_countable_infinite hBc hBcf hBcc]
              exact (CompCard.chain_lt 0).2.2.1.le
            · rw [realCompCard_of_uncountable_compl_uncountable hBc hBcc]
        exact ((CompCard.fin_lt_aleph0 _).trans CompCard.aleph0_lt_aleph1SubAleph1).le.trans hB_ge
    · by_cases hBc : B.Countable
      · have hAc : A.Countable := hBc.mono hAB
        rw [realCompCard_of_countable_infinite hAf hAc, realCompCard_of_countable_infinite hBf hBc]
      · by_cases hAc : A.Countable
        · rw [realCompCard_of_countable_infinite hAf hAc]
          by_cases hBcf : Bᶜ.Finite
          · rw [realCompCard_of_uncountable_compl_finite hBc hBcf]
            have hc := CompCard.chain_lt Bᶜ.ncard
            exact (hc.2.1.trans (hc.2.2.1.trans hc.2.2.2)).le
          · by_cases hBcc : Bᶜ.Countable
            · rw [realCompCard_of_uncountable_compl_countable_infinite hBc hBcf hBcc]
              exact ((CompCard.chain_lt 0).2.1.trans (CompCard.chain_lt 0).2.2.1).le
            · rw [realCompCard_of_uncountable_compl_uncountable hBc hBcc]
              exact (CompCard.chain_lt 0).2.1.le
        · have hBc_sub_Ac : Bᶜ ⊆ Aᶜ := Set.compl_subset_compl.mpr hAB
          by_cases hAcf : Aᶜ.Finite
          · have hBcf : Bᶜ.Finite := hAcf.subset hBc_sub_Ac
            rw [realCompCard_of_uncountable_compl_finite hAc hAcf,
              realCompCard_of_uncountable_compl_finite hBc hBcf]
            exact CompCard.aleph1SubFin_le_aleph1SubFin_iff.mpr
              (Set.ncard_le_ncard hBc_sub_Ac hAcf)
          · by_cases hBcf : Bᶜ.Finite
            · rw [realCompCard_of_uncountable_compl_finite hBc hBcf]
              by_cases hAcc : Aᶜ.Countable
              · rw [realCompCard_of_uncountable_compl_countable_infinite hAc hAcf hAcc]
                exact (CompCard.aleph1SubAleph0_lt_aleph1SubFin _).le
              · rw [realCompCard_of_uncountable_compl_uncountable hAc hAcc]
                have hc := CompCard.chain_lt Bᶜ.ncard
                exact (hc.2.2.1.trans hc.2.2.2).le
            · by_cases hAcc : Aᶜ.Countable
              · have hBcc : Bᶜ.Countable := hAcc.mono hBc_sub_Ac
                rw [realCompCard_of_uncountable_compl_countable_infinite hAc hAcf hAcc,
                  realCompCard_of_uncountable_compl_countable_infinite hBc hBcf hBcc]
              · rw [realCompCard_of_uncountable_compl_uncountable hAc hAcc]
                by_cases hBcc : Bᶜ.Countable
                · rw [realCompCard_of_uncountable_compl_countable_infinite hBc hBcf hBcc]
                  exact CompCard.aleph1SubAleph1_lt_aleph1SubAleph0.le
                · rw [realCompCard_of_uncountable_compl_uncountable hBc hBcc]

/-- `realCompCard` is a well-defined monotonic totality on `Set ℝ` (`IsTotality realCompCard`). -/
theorem isTotality_realCompCard : IsTotality realCompCard where
  finite_eq _ hA := realCompCard_of_finite hA
  monotone := realCompCard_mono

/-- Unconditional invariance of `realCompCard`: if there exist bijections `A ≃ B` and
`Aᶜ ≃ Bᶜ`, then `realCompCard A = realCompCard B` (without assuming CH). -/
theorem realCompCard_eq_of_equiv {A B : Set ℝ} (h1 : Nonempty (A ≃ B))
    (h2 : Nonempty ((Aᶜ : Set ℝ) ≃ (Bᶜ : Set ℝ))) : realCompCard A = realCompCard B := by
  obtain ⟨e1⟩ := h1
  obtain ⟨e2⟩ := h2
  have hfin_iff : A.Finite ↔ B.Finite := by
    rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
    exact e1.finite_iff
  have hcnt_iff : A.Countable ↔ B.Countable := by
    rw [← Set.countable_coe_iff, ← Set.countable_coe_iff]
    exact e1.countable_iff
  have hcfin_iff : Aᶜ.Finite ↔ Bᶜ.Finite := by
    rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
    exact e2.finite_iff
  have hccnt_iff : Aᶜ.Countable ↔ Bᶜ.Countable := by
    rw [← Set.countable_coe_iff, ← Set.countable_coe_iff]
    exact e2.countable_iff
  by_cases hAf : A.Finite
  · have hBf : B.Finite := hfin_iff.mp hAf
    rw [realCompCard_of_finite hAf, realCompCard_of_finite hBf, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq, Nat.card_congr e1]
  · have hBf : B.Infinite := fun h ↦ hAf (hfin_iff.mpr h)
    by_cases hAc : A.Countable
    · have hBc : B.Countable := hcnt_iff.mp hAc
      rw [realCompCard_of_countable_infinite hAf hAc, realCompCard_of_countable_infinite hBf hBc]
    · have hBc : ¬ B.Countable := fun h ↦ hAc (hcnt_iff.mpr h)
      by_cases hAcf : Aᶜ.Finite
      · have hBcf : Bᶜ.Finite := hcfin_iff.mp hAcf
        rw [realCompCard_of_uncountable_compl_finite hAc hAcf,
          realCompCard_of_uncountable_compl_finite hBc hBcf, ← Nat.card_coe_set_eq,
          ← Nat.card_coe_set_eq, Nat.card_congr e2]
      · have hBcf : Bᶜ.Infinite := fun h ↦ hAcf (hcfin_iff.mpr h)
        by_cases hAcc : Aᶜ.Countable
        · have hBcc : Bᶜ.Countable := hccnt_iff.mp hAcc
          rw [realCompCard_of_uncountable_compl_countable_infinite hAc hAcf hAcc,
            realCompCard_of_uncountable_compl_countable_infinite hBc hBcf hBcc]
        · have hBcc : ¬ Bᶜ.Countable := fun h ↦ hAcc (hccnt_iff.mpr h)
          rw [realCompCard_of_uncountable_compl_uncountable hAc hAcc,
            realCompCard_of_uncountable_compl_uncountable hBc hBcc]

private theorem card_pair_of_realCompCard (hch : Cardinal.ContinuumHypothesis) (S : Set ℝ) :
    (#S, #(Sᶜ : Set ℝ)) = match realCompCard S with
      | .fin n => ((n : Cardinal.{0}), Cardinal.aleph 1)
      | .aleph0 => (Cardinal.aleph0, Cardinal.aleph 1)
      | .aleph1SubAleph1 => (Cardinal.aleph 1, Cardinal.aleph 1)
      | .aleph1SubAleph0 => (Cardinal.aleph 1, Cardinal.aleph0)
      | .aleph1SubFin n => (Cardinal.aleph 1, (n : Cardinal.{0})) := by
  have hreal : (#ℝ) = Cardinal.aleph 1 := by
    rw [Cardinal.mk_real, Cardinal.continuumHypothesis_iff.mp hch]
  have huncount_card : ∀ T : Set ℝ, ¬ T.Countable → (#T) = Cardinal.aleph 1 := by
    intro T hTu
    refine le_antisymm ?_ ?_
    · rw [← hreal]
      exact Cardinal.mk_set_le T
    · rw [Cardinal.aleph_one_le_iff, Cardinal.aleph0_lt_mk_iff]
      exact ⟨fun hc ↦ hTu (Set.countable_coe_iff.mp hc)⟩
  have count_inf_card : ∀ T : Set ℝ, T.Infinite → T.Countable → (#T) = Cardinal.aleph0 := by
    intro T hTinf hTc
    have : Infinite T := hTinf.to_subtype
    exact le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr hTc) (Cardinal.aleph0_le_mk T)
  have fin_card : ∀ T : Set ℝ, T.Finite → (#T) = (T.ncard : Cardinal.{0}) := by
    intro T hTf
    have : Fintype T := hTf.fintype
    rw [Cardinal.mk_fintype, Set.ncard_eq_toFinset_card' T]
    simp
  by_cases hSf : S.Finite
  · have hScu : ¬ Sᶜ.Countable := by
      intro hScc
      exact not_countable_real_univ (by simpa using hSf.countable.union hScc)
    rw [realCompCard_of_finite hSf, fin_card S hSf, huncount_card Sᶜ hScu]
  · by_cases hSc : S.Countable
    · have hScu : ¬ Sᶜ.Countable := by
        intro hScc
        exact not_countable_real_univ (by simpa using hSc.union hScc)
      rw [realCompCard_of_countable_infinite hSf hSc, count_inf_card S hSf hSc,
        huncount_card Sᶜ hScu]
    · by_cases hScf : Sᶜ.Finite
      · rw [realCompCard_of_uncountable_compl_finite hSc hScf, huncount_card S hSc,
          fin_card Sᶜ hScf]
      · by_cases hScc : Sᶜ.Countable
        · rw [realCompCard_of_uncountable_compl_countable_infinite hSc hScf hScc,
            huncount_card S hSc, count_inf_card Sᶜ hScf hScc]
        · rw [realCompCard_of_uncountable_compl_uncountable hSc hScc,
            huncount_card S hSc, huncount_card Sᶜ hScc]

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), every uncountable subset of `ℝ`
has cardinality `ℵ₁`, so two subsets of `ℝ` have the same `realCompCard` if and only if there
exist a bijection between them and a bijection between their complements (Definition 1). -/
theorem realCompCard_eq_iff_equiv (hch : Cardinal.ContinuumHypothesis) (A B : Set ℝ) :
    realCompCard A = realCompCard B ↔
      Nonempty (A ≃ B) ∧ Nonempty ((Aᶜ : Set ℝ) ≃ (Bᶜ : Set ℝ)) := by
  have hnat_ne_aleph0 : ∀ n : ℕ, (n : Cardinal.{0}) ≠ Cardinal.aleph0 :=
    fun n ↦ Cardinal.lt_aleph0_iff_fintype.mpr ⟨inferInstance⟩ |>.ne
  have hnat_ne_aleph1 : ∀ n : ℕ, (n : Cardinal.{0}) ≠ Cardinal.aleph 1 :=
    fun n ↦ ((Cardinal.lt_aleph0_iff_fintype.mpr ⟨inferInstance⟩).trans
      Cardinal.aleph0_lt_aleph_one).ne
  rw [← Cardinal.eq, ← Cardinal.eq, ← Prod.mk.injEq,
    card_pair_of_realCompCard hch A, card_pair_of_realCompCard hch B]
  cases realCompCard A <;> cases realCompCard B <;>
    simp only [Prod.mk.injEq, Nat.cast_inj, CompCard.fin.injEq, CompCard.aleph1SubFin.injEq,
      reduceCtorEq, false_iff, and_true, true_and] <;>
    first
    | exact hnat_ne_aleph0 _
    | exact (hnat_ne_aleph0 _).symm
    | exact hnat_ne_aleph1 _
    | exact (hnat_ne_aleph1 _).symm
    | exact Cardinal.aleph0_lt_aleph_one.ne
    | exact Cardinal.aleph0_lt_aleph_one.ne'
    | exact fun h ↦ hnat_ne_aleph1 _ h.1
    | exact fun h ↦ (hnat_ne_aleph1 _).symm h.1
    | exact fun h ↦ Cardinal.aleph0_lt_aleph_one.ne h.1
    | exact fun h ↦ Cardinal.aleph0_lt_aleph_one.ne' h.1

/-! ### Concrete Examples from Section 1 -/

private theorem seven_ne_sqrt_two : (7 : ℝ) ≠ Real.sqrt 2 := by
  intro h
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
  norm_num [Real.sq_sqrt] at hsq

private theorem seven_ne_pi : (7 : ℝ) ≠ Real.pi := by
  have := Real.pi_lt_four
  linarith

private theorem sqrt_two_ne_pi : Real.sqrt 2 ≠ Real.pi := by
  have h1 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 := Real.pi_gt_three
  linarith

private theorem ncard_four_elem_example :
    ({(7 : ℝ), Real.sqrt 2, Real.pi, 100} : Set ℝ).ncard = 4 := by
  have h1 : (7 : ℝ) ∉ ({Real.sqrt 2, Real.pi, 100} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨seven_ne_sqrt_two, seven_ne_pi, by norm_num⟩
  have h2 : Real.sqrt 2 ∉ ({Real.pi, 100} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨sqrt_two_ne_pi, fun h ↦ ?_⟩
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    norm_num [Real.sq_sqrt] at hsq
  have h3 : Real.pi ∉ ({(100 : ℝ)} : Set ℝ) := by
    simp only [Set.mem_singleton_iff]
    have := Real.pi_lt_four
    linarith
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem h3, Set.ncard_singleton]

/-- Example 1 of Section 1: `|{7, √2, π, 100}| = 4`. -/
theorem realCompCard_four_elem_example :
    realCompCard {7, Real.sqrt 2, Real.pi, 100} = .fin 4 := by
  have hfin : ({(7 : ℝ), Real.sqrt 2, Real.pi, 100} : Set ℝ).Finite := by simp
  rw [realCompCard_of_finite hfin, ncard_four_elem_example]

/-- Example 2a of Section 1: `|ℕ| = ℵ₀` (for `ℕ` embedded in `ℝ`). -/
theorem realCompCard_range_natCast :
    realCompCard (Set.range ((↑) : ℕ → ℝ)) = .aleph0 := by
  have hinf : (Set.range ((↑) : ℕ → ℝ)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  exact realCompCard_of_countable_infinite hinf (Set.countable_range _)

/-- Example 2b of Section 1: `|ℚ| = ℵ₀` (for `ℚ` embedded in `ℝ`). -/
theorem realCompCard_range_ratCast :
    realCompCard (Set.range ((↑) : ℚ → ℝ)) = .aleph0 := by
  have hinf : (Set.range ((↑) : ℚ → ℝ)).Infinite :=
    Set.infinite_range_of_injective Rat.cast_injective
  exact realCompCard_of_countable_infinite hinf (Set.countable_range _)

/-- Example 2 of Section 1: `|ℕ| = |ℚ|` in `realCompCard`. -/
theorem realCompCard_natCast_eq_ratCast :
    realCompCard (Set.range ((↑) : ℕ → ℝ)) = realCompCard (Set.range ((↑) : ℚ → ℝ)) := by
  rw [realCompCard_range_natCast, realCompCard_range_ratCast]

/-- Example 3 of Section 1: `|(0, 1)| = ℵ₁ \ ℵ₁`. -/
theorem realCompCard_Ioo_zero_one :
    realCompCard (Set.Ioo (0 : ℝ) 1) = .aleph1SubAleph1 := by
  have hu : ¬ (Set.Ioo (0 : ℝ) 1).Countable := not_countable_real_Ioo zero_lt_one
  have hcu : ¬ (Set.Ioo (0 : ℝ) 1)ᶜ.Countable := by
    intro hc
    have hsub : Set.Ioo (1 : ℝ) 2 ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt]
      exact Or.inr hx.1.le
    exact not_countable_real_Ioo one_lt_two (hc.mono hsub)
  exact realCompCard_of_uncountable_compl_uncountable hu hcu

/-- Example 4 of Section 1: `|𝕀| = ℵ₁ \ ℵ₀` for the set `𝕀 = {x : ℝ | Irrational x}` of
irrationals. -/
theorem realCompCard_irrationals :
    realCompCard {x : ℝ | Irrational x} = .aleph1SubAleph0 := by
  have hcompl : ({x : ℝ | Irrational x}ᶜ : Set ℝ) = Set.range ((↑) : ℚ → ℝ) := by
    ext x
    simp [Irrational]
  have hcc : ({x : ℝ | Irrational x}ᶜ : Set ℝ).Countable := by
    rw [hcompl]
    exact Set.countable_range _
  have hcinf : ({x : ℝ | Irrational x}ᶜ : Set ℝ).Infinite := by
    rw [hcompl]
    exact Set.infinite_range_of_injective Rat.cast_injective
  have hu : ¬ ({x : ℝ | Irrational x} : Set ℝ).Countable := by
    intro hc
    exact not_countable_real_univ (by simpa using hc.union hcc)
  exact realCompCard_of_uncountable_compl_countable_infinite hu hcinf hcc

/-- Example 5 of Section 1: `|ℝ \ {7, √2, π, 100}| = ℵ₁ \ 4`. -/
theorem realCompCard_compl_four_elem_example :
    realCompCard ({(7 : ℝ), Real.sqrt 2, Real.pi, 100}ᶜ) = .aleph1SubFin 4 := by
  have hfin : ({(7 : ℝ), Real.sqrt 2, Real.pi, 100} : Set ℝ).Finite := by simp
  have hu : ¬ ({(7 : ℝ), Real.sqrt 2, Real.pi, 100}ᶜ : Set ℝ).Countable := by
    intro hc
    exact not_countable_real_univ (by simpa using hfin.countable.union hc)
  have hccfin : (({(7 : ℝ), Real.sqrt 2, Real.pi, 100}ᶜ : Set ℝ)ᶜ).Finite := by
    simp
  rw [realCompCard_of_uncountable_compl_finite hu hccfin, compl_compl, ncard_four_elem_example]

/-- Every value in `CompCard` is realized by `realCompCard` on an explicit subset of `ℝ`. -/
theorem realCompCard_surjective : Function.Surjective realCompCard := by
  intro c
  cases c with
  | fin n =>
    refine ⟨((↑) : ℕ → ℝ) '' (Finset.range n : Set ℕ), ?_⟩
    have hfin : (((↑) : ℕ → ℝ) '' (Finset.range n : Set ℕ)).Finite :=
      (Finset.range n).finite_toSet.image _
    rw [realCompCard_of_finite hfin, Set.ncard_image_of_injective _ Nat.cast_injective,
      Set.ncard_coe_finset, Finset.card_range]
  | aleph0 =>
    exact ⟨Set.range ((↑) : ℕ → ℝ), realCompCard_range_natCast⟩
  | aleph1SubAleph1 =>
    exact ⟨Set.Ioo (0 : ℝ) 1, realCompCard_Ioo_zero_one⟩
  | aleph1SubAleph0 =>
    exact ⟨{x : ℝ | Irrational x}, realCompCard_irrationals⟩
  | aleph1SubFin n =>
    let S : Set ℝ := ((↑) : ℕ → ℝ) '' (Finset.range n : Set ℕ)
    have hSfin : S.Finite := (Finset.range n).finite_toSet.image _
    have hSnc : S.ncard = n := by
      dsimp only [S]
      rw [Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
        Finset.card_range]
    have hu : ¬ (Sᶜ : Set ℝ).Countable := by
      intro hc
      exact not_countable_real_univ (by simpa using hSfin.countable.union hc)
    have hccfin : ((Sᶜ : Set ℝ)ᶜ).Finite := by rw [compl_compl]; exact hSfin
    refine ⟨Sᶜ, ?_⟩
    rw [realCompCard_of_uncountable_compl_finite hu hccfin, compl_compl, hSnc]

/-- Under the negation of the Continuum Hypothesis, `realCompCard` does not determine subsets of
`ℝ` up to bijection: there exist subsets `A, B ⊆ ℝ` with `realCompCard A = realCompCard B` yet
`IsEmpty (A ≃ B)`. -/
theorem not_realCompCard_imp_equiv_of_not_ch (hnch : ¬ Cardinal.ContinuumHypothesis) :
    ∃ A B : Set ℝ, realCompCard A = realCompCard B ∧ IsEmpty (A ≃ B) := by
  have h1_lt : Cardinal.aleph 1 < Cardinal.continuum.{0} := by
    refine lt_of_le_of_ne (Cardinal.aleph_one_le_iff.mpr Cardinal.aleph0_lt_continuum) ?_
    intro heq
    exact hnch (Cardinal.continuumHypothesis_iff.mpr heq.symm)
  have hle : #((Cardinal.aleph 1 : Cardinal.{0}).out) ≤ #(Set.Ioo (0 : ℝ) 1) := by
    rw [Cardinal.mk_out, Cardinal.mk_Ioo_real zero_lt_one]
    exact h1_lt.le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  let g : (Cardinal.aleph 1 : Cardinal.{0}).out → ℝ := Subtype.val ∘ e
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  let A : Set ℝ := Set.range g
  have hA_card : (#A) = Cardinal.aleph 1 := by
    dsimp only [A]
    rw [Cardinal.mk_range_eq g hg, Cardinal.mk_out]
  have hAu : ¬ A.Countable := by
    intro hc
    have hle0 : (#A) ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [hA_card] at hle0
    exact not_lt_of_ge hle0 Cardinal.aleph0_lt_aleph_one
  have hAcu : ¬ Aᶜ.Countable := by
    intro hc
    have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Aᶜ := by
      rintro x hx ⟨y, rfl⟩
      exact not_lt_of_ge hx.1.le (e y).2.2
    exact not_countable_real_Ioo one_lt_two (hc.mono hsub)
  refine ⟨A, Set.Ioo (0 : ℝ) 1, ?_, ?_⟩
  · rw [realCompCard_of_uncountable_compl_uncountable hAu hAcu, realCompCard_Ioo_zero_one]
  · refine ⟨fun eqv ↦ h1_lt.ne ?_⟩
    rw [← hA_card, Cardinal.mk_congr eqv, Cardinal.mk_Ioo_real zero_lt_one]

/-- The bijective-equivalence characterization of `realCompCard` holds for all subsets of `ℝ` if
and only if the Continuum Hypothesis holds. -/
theorem realCompCard_eq_iff_equiv_iff_ch :
    (∀ A B : Set ℝ, realCompCard A = realCompCard B →
      Nonempty (A ≃ B) ∧ Nonempty ((Aᶜ : Set ℝ) ≃ (Bᶜ : Set ℝ))) ↔
      Cardinal.ContinuumHypothesis := by
  refine ⟨fun h ↦ ?_, fun hch A B hAB ↦ (realCompCard_eq_iff_equiv hch A B).mp hAB⟩
  by_contra hnch
  obtain ⟨A, B, hAB, hempty⟩ := not_realCompCard_imp_equiv_of_not_ch hnch
  obtain ⟨eqv⟩ := (h A B hAB).1
  exact hempty.false eqv

/-! ### Base-10 Normal Numbers (Section 1, Borel's Theorem & Digit Interleaving) -/

/-- The set `𝐍` of base-10 normal real numbers (`Real.IsNormalInBase 10`). -/
def normalNumbersBase10 : Set ℝ :=
  {x : ℝ | Real.IsNormalInBase 10 x}

/-- The digit-interleaving injection `f(0.a₀ a₁ a₂ …) = 0.a₀ 0 a₁ 0 a₂ 0 …` from infinite base-10
digit sequences `ℕ → Fin 10` into `[0, 1] \ normalNumbersBase10`. -/
@[expose]
noncomputable def digitInterleave (a : ℕ → Fin 10) : ℝ :=
  ∑' n : ℕ, ((a n : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * n + 1)

theorem digitInterleave_def (a : ℕ → Fin 10) :
    digitInterleave a = ∑' n : ℕ, ((a n : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * n + 1) := rfl

private theorem summable_digitInterleave_term (a : ℕ → Fin 10) :
    Summable (fun n : ℕ ↦ ((a n : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * n + 1)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (10 : ℝ)⁻¹ < 1)).mul_left 9)
  have ha : ((a n : ℕ) : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ (a n).2
  have hpow : (10 : ℝ)⁻¹ ^ (2 * n + 1) ≤ (10 : ℝ)⁻¹ ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    ((a n : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * n + 1)
      ≤ 9 * (10 : ℝ)⁻¹ ^ (2 * n + 1) := by gcongr
    _ ≤ 9 * (10 : ℝ)⁻¹ ^ n := by gcongr

private theorem digitInterleave_nonneg (a : ℕ → Fin 10) : 0 ≤ digitInterleave a :=
  tsum_nonneg fun n ↦ by positivity

private theorem digitInterleave_tail_le (a : ℕ → Fin 10) (m : ℕ) :
    (∑' k : ℕ, ((a (m + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1)) ≤
      9 * (10 : ℝ)⁻¹ ^ (2 * m + 3) * (1 - (100 : ℝ)⁻¹)⁻¹ := by
  have hsumm_geom : Summable (fun k : ℕ ↦ ((100 : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsumm_rhs :
      Summable (fun k : ℕ ↦ 9 * (10 : ℝ)⁻¹ ^ (2 * m + 3) * ((100 : ℝ)⁻¹) ^ k) :=
    hsumm_geom.mul_left _
  have hterm_le : ∀ k : ℕ,
      ((a (m + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1) ≤
        9 * (10 : ℝ)⁻¹ ^ (2 * m + 3) * ((100 : ℝ)⁻¹) ^ k := fun k ↦ by
    have ha : ((a (m + 1 + k) : ℕ) : ℝ) ≤ 9 := by
      exact_mod_cast Nat.le_of_lt_succ (a (m + 1 + k)).2
    have hpow : (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1) =
        (10 : ℝ)⁻¹ ^ (2 * m + 3) * ((100 : ℝ)⁻¹) ^ k := by
      have h100 : (100 : ℝ)⁻¹ = ((10 : ℝ)⁻¹) ^ 2 := by norm_num
      rw [h100, ← pow_mul, ← pow_add]
      ring_nf
    rw [hpow, ← mul_assoc]
    gcongr
  have hsumm_lhs :
      Summable (fun k : ℕ ↦ ((a (m + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hsumm_rhs
  calc
    (∑' k : ℕ, ((a (m + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1))
      ≤ ∑' k : ℕ, 9 * (10 : ℝ)⁻¹ ^ (2 * m + 3) * ((100 : ℝ)⁻¹) ^ k :=
        hsumm_lhs.tsum_le_tsum hterm_le hsumm_rhs
    _ = 9 * (10 : ℝ)⁻¹ ^ (2 * m + 3) * (1 - (100 : ℝ)⁻¹)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]

private theorem digitInterleave_tail_lt (a : ℕ → Fin 10) (m : ℕ) :
    (∑' k : ℕ, ((a (m + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1)) <
      (10 : ℝ)⁻¹ ^ (2 * m + 1) := by
  have hle := digitInterleave_tail_le a m
  have hpos : (0 : ℝ) < (10 : ℝ)⁻¹ ^ (2 * m + 1) := by positivity
  have hsplit : (10 : ℝ)⁻¹ ^ (2 * m + 3) = (10 : ℝ)⁻¹ ^ (2 * m + 1) * (10 : ℝ)⁻¹ ^ 2 := by
    rw [← pow_add]
  have hconst : 9 * ((10 : ℝ)⁻¹ ^ 2 * (1 - (100 : ℝ)⁻¹)⁻¹) < 1 := by norm_num
  have hmul : (10 : ℝ)⁻¹ ^ (2 * m + 1) * (9 * ((10 : ℝ)⁻¹ ^ 2 * (1 - (100 : ℝ)⁻¹)⁻¹)) <
      (10 : ℝ)⁻¹ ^ (2 * m + 1) * 1 :=
    mul_lt_mul_of_pos_left hconst hpos
  rw [hsplit] at hle
  linarith

theorem digitInterleave_lt_one (a : ℕ → Fin 10) : digitInterleave a < 1 := by
  have h := digitInterleave_tail_lt a 0
  have hsum := (summable_digitInterleave_term a).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsum
  have ha0 : ((a 0 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ (a 0).2
  have hpow0 : (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ (2 * 0 + 1) := by positivity
  have h0 : ((a 0 : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * 0 + 1) ≤ 9 * ((10 : ℝ)⁻¹ ^ (2 * 0 + 1)) :=
    mul_le_mul_of_nonneg_right ha0 hpow0
  have h0' : 9 * ((10 : ℝ)⁻¹ ^ (2 * 0 + 1)) = 9 / 10 := by norm_num
  have h1 : (10 : ℝ)⁻¹ ^ (2 * 0 + 1) = 1 / 10 := by norm_num
  have hshift :
      (∑' i : ℕ, ((a (i + 1) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (i + 1) + 1)) =
      (∑' k : ℕ, ((a (0 + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (0 + 1 + k) + 1)) := by
    refine tsum_congr fun k ↦ ?_
    congr 1
    · congr 3; omega
    · congr 1; omega
  rw [digitInterleave_def]
  linarith [hsum, hshift]

/-- Every interleaved value `digitInterleave a` lies in `[0, 1]`. -/
theorem digitInterleave_mem_Icc (a : ℕ → Fin 10) :
    digitInterleave a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨digitInterleave_nonneg a, (digitInterleave_lt_one a).le⟩

/-- `digitInterleave` is injective because the interleaved `0` digits prevent trailing `9`s. -/
theorem digitInterleave_injective : Function.Injective digitInterleave := by
  intro a b hab
  by_contra hne
  have hex : ∃ n : ℕ, a n ≠ b n := Function.ne_iff.mp hne
  let m := Nat.find hex
  have hm_ne : a m ≠ b m := Nat.find_spec hex
  have hm_lt : ∀ i < m, a i = b i := by
    intro i hi
    by_contra h
    exact Nat.find_min hex hi h
  have hlt_or : (a m : ℕ) < (b m : ℕ) ∨ (b m : ℕ) < (a m : ℕ) :=
    Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hm_ne)
  suffices hstrict : ∀ u v : ℕ → Fin 10, (∀ i < m, u i = v i) → (u m : ℕ) < (v m : ℕ) →
      digitInterleave u < digitInterleave v by
    rcases hlt_or with h1 | h2
    · exact (hstrict a b hm_lt h1).ne hab
    · exact (hstrict b a (fun i hi ↦ (hm_lt i hi).symm) h2).ne hab.symm
  intro u v huv hlt
  have hsu := (summable_digitInterleave_term u).sum_add_tsum_nat_add (m + 1)
  have hsv := (summable_digitInterleave_term v).sum_add_tsum_nat_add (m + 1)
  have hprefix :
      ∑ i ∈ Finset.range (m + 1), ((u i : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * i + 1) +
        (10 : ℝ)⁻¹ ^ (2 * m + 1) ≤
      ∑ i ∈ Finset.range (m + 1), ((v i : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * i + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum_eq :
        ∑ i ∈ Finset.range m, ((u i : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * i + 1) =
        ∑ i ∈ Finset.range m, ((v i : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * i + 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [huv i (Finset.mem_range.mp hi)]
    have hdiff : ((u m : ℕ) : ℝ) + 1 ≤ ((v m : ℕ) : ℝ) := by exact_mod_cast hlt
    have hmul : (((u m : ℕ) : ℝ) + 1) * (10 : ℝ)⁻¹ ^ (2 * m + 1) ≤
        ((v m : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * m + 1) :=
      mul_le_mul_of_nonneg_right hdiff (by positivity)
    linarith
  have htail_u :
      (∑' i : ℕ, ((u (i + (m + 1)) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (i + (m + 1)) + 1)) <
        (10 : ℝ)⁻¹ ^ (2 * m + 1) := by
    have hshift_u :
        (∑' i : ℕ, ((u (i + (m + 1)) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (i + (m + 1)) + 1)) =
        (∑' k : ℕ, ((u (m + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1)) := by
      refine tsum_congr fun k ↦ ?_
      congr 1
      · congr 3; omega
      · congr 1; omega
    rw [hshift_u]
    exact digitInterleave_tail_lt u m
  have htail_v :
      (0 : ℝ) ≤ ∑' i : ℕ, ((v (i + (m + 1)) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (i + (m + 1)) + 1) :=
    tsum_nonneg fun k ↦ by positivity
  rw [digitInterleave_def, digitInterleave_def]
  linarith

private theorem digitInterleave_even_digit_zero (a : ℕ → Fin 10) (m : ℕ) :
    ⌊Int.fract (digitInterleave a) * (10 : ℝ) ^ (2 * m + 1 + 1)⌋₊ % 10 = 0 := by
  have hfract : Int.fract (digitInterleave a) = digitInterleave a :=
    Int.fract_eq_self.mpr ⟨digitInterleave_nonneg a, digitInterleave_lt_one a⟩
  have hsum := (summable_digitInterleave_term a).sum_add_tsum_nat_add (m + 1)
  have hmul_sum :
      (∑ i ∈ Finset.range (m + 1), ((a i : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * i + 1)) *
        (10 : ℝ) ^ (2 * m + 2) =
      ((∑ i ∈ Finset.range (m + 1), (a i : ℕ) * 10 ^ (2 * (m - i) + 1) : ℕ) : ℝ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (10 : ℝ)⁻¹ ^ (2 * i + 1) * (10 : ℝ) ^ (2 * m + 2) =
        (10 : ℝ) ^ (2 * (m - i) + 1) := by
      rw [inv_pow, inv_mul_eq_div, div_eq_iff (by positivity), ← pow_add]
      congr 1
      omega
    rw [mul_assoc, hpow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have htail_nonneg :
      (0 : ℝ) ≤ (∑' k : ℕ, ((a (m + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1)) *
        (10 : ℝ) ^ (2 * m + 2) :=
    mul_nonneg (tsum_nonneg fun k ↦ by positivity) (by positivity)
  have htail_lt_one :
      (∑' k : ℕ, ((a (m + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1)) *
        (10 : ℝ) ^ (2 * m + 2) < 1 := by
    have htsum_bound := digitInterleave_tail_le a m
    have hpow_prod : (10 : ℝ)⁻¹ ^ (2 * m + 3) * (10 : ℝ) ^ (2 * m + 2) = (10 : ℝ)⁻¹ := by
      rw [inv_pow, inv_mul_eq_div, div_eq_iff (by positivity)]
      have hsucc : (10 : ℝ) ^ (2 * m + 3) = (10 : ℝ) ^ (2 * m + 2) * 10 := by
        rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ]
      rw [hsucc]
      ring
    calc
      (∑' k : ℕ, ((a (m + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1)) *
          (10 : ℝ) ^ (2 * m + 2)
        ≤ 9 * (10 : ℝ)⁻¹ ^ (2 * m + 3) * (1 - (100 : ℝ)⁻¹)⁻¹ * (10 : ℝ) ^ (2 * m + 2) := by
          gcongr
      _ = 9 * ((10 : ℝ)⁻¹ ^ (2 * m + 3) * (10 : ℝ) ^ (2 * m + 2)) * (1 - (100 : ℝ)⁻¹)⁻¹ := by ring
      _ = 9 * (10 : ℝ)⁻¹ * (1 - (100 : ℝ)⁻¹)⁻¹ := by rw [hpow_prod]
      _ < 1 := by norm_num
  set M : ℕ := ∑ i ∈ Finset.range (m + 1), (a i : ℕ) * 10 ^ (2 * (m - i) + 1)
  have hshift_tail :
      (∑' i : ℕ, ((a (i + (m + 1)) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (i + (m + 1)) + 1)) =
      (∑' k : ℕ, ((a (m + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1)) := by
    refine tsum_congr fun k ↦ ?_
    congr 1
    · congr 3; omega
    · congr 1; omega
  have hprod : Int.fract (digitInterleave a) * (10 : ℝ) ^ (2 * m + 1 + 1) =
      (M : ℝ) + (∑' k : ℕ, ((a (m + 1 + k) : ℕ) : ℝ) * (10 : ℝ)⁻¹ ^ (2 * (m + 1 + k) + 1)) *
        (10 : ℝ) ^ (2 * m + 2) := by
    have hexp : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [hfract, hexp, digitInterleave_def, ← hsum, hshift_tail, add_mul, hmul_sum]
  have hfloor : ⌊Int.fract (digitInterleave a) * (10 : ℝ) ^ (2 * m + 1 + 1)⌋₊ = M := by
    rw [hprod, Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  rw [hfloor]
  refine Nat.mod_eq_zero_of_dvd ?_
  refine Finset.dvd_sum fun i hi ↦ ?_
  exact dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega)) _

/-- In any interleaved decimal expansion `digitInterleave a`, the two-digit block `rr` for any
nonzero base-10 digit `r` never occurs (Section 1, line 177). -/
theorem digitInterleave_wordCount_double_eq_zero (a : ℕ → Fin 10) (r : Fin 10) (hr : r ≠ 0)
    (N : ℕ) : Real.wordCount 10 (digitInterleave a) ![r, r] N = 0 := by
  rw [Real.wordCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hmatch
  have hr_val : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
  rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 := hmatch 1
    have hzero1 := digitInterleave_even_digit_zero a m
    have hidx : m + m + 1 = 2 * m + 1 := by ring
    simp only [Fin.val_one, Nat.cast_ofNat] at h1
    rw [hidx, hzero1] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact hr_val h1.symm
  · have h0 := hmatch 0
    have hzero0 := digitInterleave_even_digit_zero a m
    simp only [Fin.val_zero, add_zero, Nat.cast_ofNat] at h0
    rw [hzero0] at h0
    simp only [Matrix.cons_val_zero] at h0
    exact hr_val h0.symm

/-- Every interleaved number `digitInterleave a` omits every nonzero repeated digit block `rr` and
hence is not base-10 normal (`Real.IsNormalInBase 10`). -/
theorem digitInterleave_not_isNormalBase10 (a : ℕ → Fin 10) :
    ¬ Real.IsNormalInBase 10 (digitInterleave a) := by
  intro hnorm
  have ht := hnorm.tendsto_wordCount_div ![(1 : Fin 10), 1]
  have hzero :
      ∀ N : ℕ, (Real.wordCount 10 (digitInterleave a) ![(1 : Fin 10), 1] N : ℝ) / (N : ℝ) = 0 := by
    intro N
    rw [digitInterleave_wordCount_double_eq_zero a 1 (by decide) N]
    simp
  simp_rw [hzero] at ht
  have hlim := tendsto_const_nhds_iff.mp ht
  norm_num at hlim

/-- Digit-interleaving map `f : [0, 1] → [0, 1] \ normalNumbersBase10` from Section 1 (line 177),
sending `x ∈ [0, 1)` to `digitInterleave (Real.digits x 10)` and `1` (represented as `0.999…`) to
`digitInterleave (fun _ ↦ 9)`. -/
noncomputable def unitIntervalInterleave (x : Set.Icc (0 : ℝ) 1) : ℝ := by
  classical
  exact if x.1 < 1 then digitInterleave (Real.digits x.1 10)
    else digitInterleave (fun _ ↦ (9 : Fin 10))

@[simp]
theorem unitIntervalInterleave_of_lt_one {x : Set.Icc (0 : ℝ) 1} (hx : x.1 < 1) :
    unitIntervalInterleave x = digitInterleave (Real.digits x.1 10) := by
  classical
  simp only [unitIntervalInterleave, hx, ↓reduceIte]

@[simp]
theorem unitIntervalInterleave_of_not_lt_one {x : Set.Icc (0 : ℝ) 1} (hx : ¬ x.1 < 1) :
    unitIntervalInterleave x = digitInterleave (fun _ ↦ (9 : Fin 10)) := by
  classical
  simp only [unitIntervalInterleave, hx, ↓reduceIte]

/-- `unitIntervalInterleave` is injective on `[0, 1]` (giving a bijection from `[0, 1]` onto its
image `S ⊆ [0, 1] \ normalNumbersBase10`). -/
theorem unitIntervalInterleave_injective : Function.Injective unitIntervalInterleave := by
  intro x y hxy
  have hnot_proper_nine : ¬ Real.IsProperDigits (fun _ : ℕ ↦ (9 : Fin 10)) :=
    Real.not_isProperDigits_iff.mpr ⟨0, fun _ _ ↦ rfl⟩
  by_cases hx : x.1 < 1 <;> by_cases hy : y.1 < 1
  · rw [unitIntervalInterleave_of_lt_one hx, unitIntervalInterleave_of_lt_one hy] at hxy
    have hdig : Real.digits x.1 10 = Real.digits y.1 10 := digitInterleave_injective hxy
    have hx_eq : Real.ofDigits (Real.digits x.1 10) = x.1 :=
      Real.ofDigits_digits (by decide : 1 < 10) ⟨x.2.1, hx⟩
    have hy_eq : Real.ofDigits (Real.digits y.1 10) = y.1 :=
      Real.ofDigits_digits (by decide : 1 < 10) ⟨y.2.1, hy⟩
    exact Subtype.ext (by rw [← hx_eq, ← hy_eq, hdig])
  · rw [unitIntervalInterleave_of_lt_one hx, unitIntervalInterleave_of_not_lt_one hy] at hxy
    have hdig : Real.digits x.1 10 = fun _ ↦ (9 : Fin 10) := digitInterleave_injective hxy
    have hprop := Real.isProperDigits_digits (by decide : 1 < 10) ⟨x.2.1, hx⟩
    rw [hdig] at hprop
    exact (hnot_proper_nine hprop).elim
  · rw [unitIntervalInterleave_of_not_lt_one hx, unitIntervalInterleave_of_lt_one hy] at hxy
    have hdig : Real.digits y.1 10 = fun _ ↦ (9 : Fin 10) := (digitInterleave_injective hxy).symm
    have hprop := Real.isProperDigits_digits (by decide : 1 < 10) ⟨y.2.1, hy⟩
    rw [hdig] at hprop
    exact (hnot_proper_nine hprop).elim
  · exact Subtype.ext (le_antisymm (x.2.2.trans (not_lt.mp hy)) (y.2.2.trans (not_lt.mp hx)))

/-- Every image point of `unitIntervalInterleave` lies in `[0, 1] \ normalNumbersBase10`. -/
theorem unitIntervalInterleave_mem_Icc_sdiff_normalNumbersBase10 (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalInterleave x ∈ Set.Icc (0 : ℝ) 1 \ normalNumbersBase10 := by
  by_cases hx : x.1 < 1
  · rw [unitIntervalInterleave_of_lt_one hx]
    exact ⟨digitInterleave_mem_Icc _, digitInterleave_not_isNormalBase10 _⟩
  · rw [unitIntervalInterleave_of_not_lt_one hx]
    exact ⟨digitInterleave_mem_Icc _, digitInterleave_not_isNormalBase10 _⟩

/-- Explicit bijection from `[0, 1]` onto the interleaved image `Set.range unitIntervalInterleave`
contained in `[0, 1] \ normalNumbersBase10`. -/
noncomputable def unitIntervalInterleaveEquiv :
    Set.Icc (0 : ℝ) 1 ≃ Set.range unitIntervalInterleave :=
  Equiv.ofInjective unitIntervalInterleave unitIntervalInterleave_injective

@[simp]
theorem unitIntervalInterleaveEquiv_apply (x : Set.Icc (0 : ℝ) 1) :
    (unitIntervalInterleaveEquiv x : ℝ) = unitIntervalInterleave x := by
  unfold unitIntervalInterleaveEquiv
  simp

/-- The image of `[0, 1]` under `unitIntervalInterleave` is contained in
`[0, 1] \ normalNumbersBase10`. -/
theorem range_unitIntervalInterleave_subset :
    Set.range unitIntervalInterleave ⊆ Set.Icc (0 : ℝ) 1 \ normalNumbersBase10 := by
  rintro _ ⟨x, rfl⟩
  exact unitIntervalInterleave_mem_Icc_sdiff_normalNumbersBase10 x

/-- The complement of `normalNumbersBase10` in `ℝ` is uncountable. -/
theorem not_countable_compl_normalNumbersBase10 :
    ¬ (normalNumbersBase10ᶜ : Set ℝ).Countable := by
  intro hc
  have hsub : Set.range digitInterleave ⊆ normalNumbersBase10ᶜ := by
    rintro _ ⟨a, rfl⟩
    exact digitInterleave_not_isNormalBase10 a
  have hrange_count : (Set.range digitInterleave).Countable := hc.mono hsub
  have : Countable (Set.range digitInterleave) := hrange_count.to_subtype
  have : Countable (ℕ → Fin 10) :=
    Function.Injective.countable (f := Set.rangeFactorization digitInterleave)
      fun a b h ↦ digitInterleave_injective (Subtype.ext_iff.mp h)
  have hle : (#(ℕ → Fin 10)) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hgt : Cardinal.aleph0 < (#(ℕ → Fin 10)) := by
    rw [Cardinal.mk_pi]
    simp only [Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_ofNat,
      Cardinal.mk_denumerable, Cardinal.lift_id]
    exact (Cardinal.cantor Cardinal.aleph0).trans_le
      (Cardinal.power_le_power_right (by norm_num : (2 : Cardinal.{0}) ≤ 10))
  exact not_lt_of_ge hle hgt

/-- Section 1 application to base-10 normal numbers `𝐍`: by Borel's 1909 theorem
(`Real.ae_restrict_Ioo_isNormalInBase`), almost every real number in `(0, 1)` is base-10 normal
(hence `𝐍` is uncountable), while `digitInterleave` embeds `ℕ → Fin 10` into `𝐍ᶜ` (hence `𝐍ᶜ` is
uncountable). Therefore `|𝐍| = ℵ₁ \ ℵ₁`, which is strictly smaller than `|𝕀| = ℵ₁ \ ℵ₀`. -/
theorem realCompCard_normalNumbersBase10 :
    realCompCard normalNumbersBase10 = .aleph1SubAleph1 ∧
      realCompCard normalNumbersBase10 < realCompCard {x : ℝ | Irrational x} := by
  have hae : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
      x ∈ normalNumbersBase10 :=
    Real.ae_restrict_Ioo_isNormalInBase (by decide : 1 < 10)
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo, MeasureTheory.ae_iff] at hae
  have hnull : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 \ normalNumbersBase10) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hae
    simp only [Set.mem_sdiff, Set.mem_Ioo] at hx
    simp [hx.1.1, hx.1.2, hx.2]
  have hu : ¬ normalNumbersBase10.Countable := by
    intro hc
    have h0 : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 ∩ normalNumbersBase10) = 0 :=
      (hc.mono Set.inter_subset_right).measure_zero _
    have hioo : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) = 0 := by
      refine le_antisymm ?_ zero_le
      calc
        MeasureTheory.volume (Set.Ioo (0 : ℝ) 1)
          = MeasureTheory.volume
              ((Set.Ioo (0 : ℝ) 1 ∩ normalNumbersBase10) ∪
                (Set.Ioo (0 : ℝ) 1 \ normalNumbersBase10)) := by
              rw [Set.inter_union_sdiff]
        _ ≤ MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 ∩ normalNumbersBase10) +
              MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 \ normalNumbersBase10) :=
              measure_union_le _ _
        _ = 0 := by rw [h0, hnull, add_zero]
    rw [Real.volume_Ioo] at hioo
    norm_num at hioo
  have hval :=
    realCompCard_of_uncountable_compl_uncountable hu not_countable_compl_normalNumbersBase10
  refine ⟨hval, ?_⟩
  rw [hval, realCompCard_irrationals]
  exact CompCard.aleph1SubAleph1_lt_aleph1SubAleph0

end Papers.arxiv_2512_09940
