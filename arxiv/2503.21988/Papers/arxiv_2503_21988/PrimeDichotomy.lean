module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadav Kohen, "A Linear Representation for
   Constant Term Sequences mod $p^a$ with Applications to Uniform Recurrence", arXiv:2503.21988,
   https://arxiv.org/abs/2503.21988. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21988.LinearRep

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Data.Nat.Digits

/-!
# Prime-Modulus Dichotomy, Check Bounds, and Recurrence of Constant-Term Sequences

This module formalizes Section 4 of *A Linear Representation for Constant Term Sequences mod $p^a$
with Applications to Uniform Recurrence*, together with reusable finite-ring dichotomy machinery
for prime-power moduli:

1. **Asymptotic density-$1$ permanence (`hasAsymptoticDensity_one_*`)**: closure under index
   shifts (`n ↦ n + k`), finite intersections, and Euclidean-quotient pullbacks (`n ↦ n / M`).
2. **Generic finite-ring dichotomy engines (`[CommRing R] [Finite R]`)**:
   - `hasAsymptoticDensity_one_rzStateVec_of_nilpotent`: when `P ^ p = expandVars p P`,
     `laurentDeg P - 1 ≤ m`, and `(constantTerm (P ^ n₀)) ^ t = 0` (`0 < t`), the state-vector
     sequence `rzStateVec P m` vanishes with asymptotic natural density `1`.
   - `exists_v0_mem_iterate_rzMorphism_of_isUnit`: when `constantTerm (P ^ n)` is a unit in `R`,
     `rzStateVec P m 0` appears in `(rzMorphism P p m).iterWord (rzStateVec P m n) t₀` for a
     uniform `t₀ = (s' + s) * (Fintype.card Rˣ - 1) + s`.
   - `isUniformlyRecurrentOneSided_rzFixedPoint_of_forall_v0_mem`,
     `isLinearlyRecurrentOneSided_rzStateVec_of_forall_v0_mem`, and
     `isRecurrentOneSided_rzStateVec_of_v0_mem_pos`.
3. **Section 4 classification modulo a prime $p$**:
   - `rzCheckBound`, `exists_lt_rzCheckBound_of_dvd_constantTerm`,
     `singleVarCheckBoundConjecture`, `not_singleVarCheckBound_deg_zero`.
   - `hasAsymptoticDensity_one_constantTerm_mod_prime`,
     `not_isUniformlyRecurrentOneSided_constantTerm_mod_prime`.
   - `exists_v0_mem_iterate_rzMorphism_zmod`,
     `isLinearlyRecurrentOneSided_constantTerm_mod_prime_of_forall_not_dvd`,
     `constantTerm_mod_prime_dichotomy`, `isLinearlyRecurrentOneSided_constantTerm_mod_prime_iff`.
   - Sliding-window and linear-combination extensions (`_window_`, `_linearCombination_`).
   - `isRecurrentOneSided_constantTerm_mod_prime`, the `x^(p - 1) + x⁻¹` question witness, and
     the identically-zero witness `P = x + x⁻¹`, `Q = x - x⁻¹`.

## Main declarations

- `ConstantTermSeq.hasAsymptoticDensity_one_shift`,
  `ConstantTermSeq.hasAsymptoticDensity_one_iInter_fin`,
  `ConstantTermSeq.hasAsymptoticDensity_one_div`.
- `ConstantTermSeq.hasAsymptoticDensity_one_rzStateVec_of_nilpotent`,
  `ConstantTermSeq.exists_v0_mem_iterate_rzMorphism_of_isUnit`,
  `ConstantTermSeq.isUniformlyRecurrentOneSided_rzFixedPoint_of_forall_v0_mem`,
  `ConstantTermSeq.isLinearlyRecurrentOneSided_rzStateVec_of_forall_v0_mem`,
  `ConstantTermSeq.isRecurrentOneSided_rzStateVec_of_v0_mem_pos`.
- `ConstantTermSeq.rzCheckBound`, `ConstantTermSeq.exists_lt_rzCheckBound_of_dvd_constantTerm`,
  `ConstantTermSeq.exists_lt_rzCheckBound_zmod`, `ConstantTermSeq.singleVarCheckBoundConjecture`,
  `ConstantTermSeq.not_singleVarCheckBound_deg_zero`.
- `ConstantTermSeq.hasAsymptoticDensity_one_constantTerm_mod_prime`,
  `ConstantTermSeq.not_isUniformlyRecurrentOneSided_constantTerm_mod_prime`,
  `ConstantTermSeq.exists_v0_mem_iterate_rzMorphism_zmod`,
  `ConstantTermSeq.isLinearlyRecurrentOneSided_constantTerm_mod_prime_of_forall_not_dvd`,
  `ConstantTermSeq.constantTerm_mod_prime_dichotomy`,
  `ConstantTermSeq.isLinearlyRecurrentOneSided_constantTerm_mod_prime_iff`.
- `isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_of_forall_not_dvd`,
  `hasAsymptoticDensity_one_window_constantTerm_mod_prime`,
  `isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_iff`,
  `isLinearlyRecurrentOneSided_linearCombination_constantTerm_mod_prime_of_forall_not_dvd`,
  `hasAsymptoticDensity_one_linearCombination_constantTerm_mod_prime`,
  `isLinearlyRecurrentOneSided_linearCombination_constantTerm_mod_prime_iff`.
- `ConstantTermSeq.isRecurrentOneSided_constantTerm_mod_prime`,
  `ConstantTermSeq.question_pow_sub_one_add_neg_one_dvd`,
  `ConstantTermSeq.question_pow_sub_one_add_neg_one_not_recurrent`,
  `ConstantTermSeq.erratum_symm_antisymm_constTerm_zero`.

## Source correspondence

`LinRepForConstantTerms.tex` (Section 4):
- `\label{check_bound}`: `ConstantTermSeq.rzCheckBound`,
  `ConstantTermSeq.exists_lt_rzCheckBound_of_dvd_constantTerm`,
  `ConstantTermSeq.exists_lt_rzCheckBound_zmod`.
- Unlabeled single-variable conjecture: `ConstantTermSeq.singleVarCheckBoundConjecture`,
  `ConstantTermSeq.not_singleVarCheckBound_deg_zero`.
- `\label{zero_density}`: `ConstantTermSeq.hasAsymptoticDensity_one_constantTerm_mod_prime`,
  `ConstantTermSeq.exists_forall_lt_constantTerm_mod_prime_eq_zero`,
  `ConstantTermSeq.not_isUniformlyRecurrentOneSided_constantTerm_mod_prime`.
- `\label{v0_appears}`: `ConstantTermSeq.exists_v0_mem_iterate_rzMorphism_zmod`.
- `\label{main}`:
  `ConstantTermSeq.isLinearlyRecurrentOneSided_constantTerm_mod_prime_of_forall_not_dvd`,
  `ConstantTermSeq.constantTerm_mod_prime_dichotomy`,
  `ConstantTermSeq.isLinearlyRecurrentOneSided_constantTerm_mod_prime_iff`.
- `\label{combinations}`:
  `ConstantTermSeq.isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_of_forall_not_dvd`,
  `ConstantTermSeq.hasAsymptoticDensity_one_window_constantTerm_mod_prime`,
  `ConstantTermSeq.isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_iff`,
  and linear-combination specializations.
- `\label{recurrent}` and Question: `ConstantTermSeq.isRecurrentOneSided_constantTerm_mod_prime`,
  `ConstantTermSeq.question_pow_sub_one_add_neg_one_dvd`,
  `ConstantTermSeq.question_pow_sub_one_add_neg_one_not_recurrent`.

## Formalization Notes

- **Formalization note on Proposition `\ref{check_bound}`**: in the proof of Proposition
  `\ref{check_bound}`, the paper rewrites $2 m + 1 = 2 \deg(P) - 1$ for $m = \deg(P) - 1$. That
  identity assumes $\deg(P) \ge 1$; for constant polynomials ($\deg(P) = 0$), $m = 0$ gives
  $2 m + 1 = 1$ whereas $2 \cdot 0 - 1$ truncates in $\mathbb{N}$. We use $2(\deg(P) - 1) + 1$
  uniformly for all $\deg(P) \in \mathbb{N}$.
- **Formalization note on the unlabeled single-variable conjecture**: the statement requires
  nonconstancy ($\deg(P) > 0$); for the constant polynomial $P = p$ ($\deg(P) = 0$),
  $p \mid \mathrm{ct}[P^1]$ holds while $p \nmid \mathrm{ct}[P^0] = 1$ for $n_0 < p^0 = 1$
  (`ConstantTermSeq.not_singleVarCheckBound_deg_zero`).
- **Statement discrepancy in Theorem `\ref{zero_density}`, Theorem `\ref{main}`, and
  Corollary `\ref{combinations}`**: when $\mathrm{ct}[P^n Q] \bmod p$ is identically zero (or when
  the sliding-window output $b_n$ is identically $F(0, \dots, 0)$), the sequence is constant and
  therefore uniformly and linearly recurrent even if $p \mid \mathrm{ct}[P^{n_0}]$ for some $n_0$.
  For instance, $P(x) = x + x^{-1}$ and $Q(x) = x - x^{-1}$ satisfy $p \mid \mathrm{ct}[P^1] = 0$
  yet $\mathrm{ct}[P^n Q] = 0$ for all $n \in \mathbb{N}$
  (`ConstantTermSeq.erratum_symm_antisymm_constTerm_zero`). We therefore prove the density-$1$
  and forward implications unconditionally, form the unconditional dichotomy, and state the exact
  biconditionals under the nonconstancy hypothesis that the sequence does not identically equal
  its density-$1$ value.
-/

@[expose] public section

open Filter ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2503_21988

namespace ConstantTermSeq

/-! ### 1. Asymptotic Density-$1$ Permanence Helpers -/

section DensityHelpers

private lemma hasAsymptoticDensity_one_of_subset {U S : Set ℕ} (hUS : U ⊆ S)
    (hU : HasAsymptoticDensity U 1) : HasAsymptoticDensity S 1 := by
  rw [hasAsymptoticDensity_iff, Metric.tendsto_atTop] at hU ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hU ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  have hle₁ : natInitialDensity U n ≤ natInitialDensity S n := natInitialDensity_mono_set hUS n
  have hle₂ : natInitialDensity S n ≤ 1 := natInitialDensity_le_one S n
  rw [Real.dist_eq, abs_lt] at h1 ⊢
  constructor <;> linarith

/-- Shifting a density-`1` set backwards by `k` preserves asymptotic natural density `1`. -/
theorem hasAsymptoticDensity_one_shift {S : Set ℕ} (hS : HasAsymptoticDensity S 1) (k : ℕ) :
    HasAsymptoticDensity {n | n + k ∈ S} 1 := by
  classical
  let T : Set ℕ := {n | n + k ∈ S}
  have hcount : ∀ N : ℕ,
      natInitialCount S (N + k) = natInitialCount S k + natInitialCount T N := fun N ↦ by
    have hdisj : Disjoint (Finset.range k) (Finset.Ico k (k + N)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hunion : Finset.range (N + k) = Finset.range k ∪ Finset.Ico k (k + N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [natInitialCount_eq_card_filter, hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) hdisj), ← natInitialCount_eq_card_filter]
    congr 1
    rw [natInitialCount_eq_card_filter]
    refine Finset.card_bij (fun m _ ↦ m - k)
      (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun n hn ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, T, Set.mem_ofPred_eq]
        at hm ⊢
      exact ⟨by omega, by rw [Nat.sub_add_cancel hm.1.1]; exact hm.2⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
      omega
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, T, Set.mem_ofPred_eq]
        at hn ⊢
      exact ⟨n + k, ⟨⟨by omega, by omega⟩, hn.2⟩, Nat.add_sub_cancel n k⟩
  have hlo : Tendsto (fun N : ℕ ↦
      natInitialDensity S (N + k) * (1 + (k : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ))
      atTop (nhds 1) := by
    have ht1 : Tendsto (fun N : ℕ ↦ natInitialDensity S (N + k)) atTop (nhds 1) :=
      hS.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun N hN ↦ le_trans hN (Nat.le_add_right N k)⟩)
    have ht2 : Tendsto (fun N : ℕ ↦ (k : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)
    simpa using (ht1.mul (tendsto_const_nhds.add ht2)).sub ht2
  rw [hasAsymptoticDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (Eventually.of_forall (natInitialDensity_le_one T))
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcast : (natInitialCount T N : ℝ) =
      (natInitialCount S (N + k) : ℝ) - (natInitialCount S k : ℝ) := by
    have hc := congrArg (Nat.cast (R := ℝ)) (hcount N)
    push_cast at hc
    linarith
  have hk_le : (natInitialCount S k : ℝ) ≤ (k : ℝ) :=
    Nat.cast_le.mpr (natInitialCount_le S k)
  change _ ≤ natInitialDensity T N
  rw [natInitialDensity_def T N, hcast, sub_div]
  have hmul : natInitialDensity S (N + k) * (1 + (k : ℝ) / (N : ℝ)) =
      (natInitialCount S (N + k) : ℝ) / (N : ℝ) := by
    rw [natInitialDensity_def]
    push_cast
    field_simp [hN0]
  rw [hmul]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hk_le (Nat.cast_nonneg N)) _

private lemma hasAsymptoticDensity_one_inter {S₁ S₂ : Set ℕ}
    (h₁ : HasAsymptoticDensity S₁ 1) (h₂ : HasAsymptoticDensity S₂ 1) :
    HasAsymptoticDensity (S₁ ∩ S₂) 1 := by
  classical
  have hdc : HasAsymptoticDensity (S₁ ∩ S₂)ᶜ 0 := by
    have hle : ∀ N : ℕ, natInitialDensity (S₁ ∩ S₂)ᶜ N ≤
        natInitialDensity S₁ᶜ N + natInitialDensity S₂ᶜ N := fun N ↦ by
      have hcard : natInitialCount (S₁ ∩ S₂)ᶜ N ≤
          natInitialCount S₁ᶜ N + natInitialCount S₂ᶜ N := by
        rw [natInitialCount_eq_card_filter, natInitialCount_eq_card_filter,
          natInitialCount_eq_card_filter]
        have hsub : (Finset.range N).filter (· ∈ (S₁ ∩ S₂)ᶜ) ⊆
            (Finset.range N).filter (· ∈ S₁ᶜ) ∪ (Finset.range N).filter (· ∈ S₂ᶜ) := by
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Set.mem_compl_iff,
            Set.mem_inter_iff, not_and_or] at hn ⊢
          rcases hn.2 with h1 | h2
          · exact Or.inl ⟨hn.1, h1⟩
          · exact Or.inr ⟨hn.1, h2⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [natInitialDensity_def, natInitialDensity_def, natInitialDensity_def, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg N)
    have htend : Tendsto (fun N ↦ natInitialDensity S₁ᶜ N + natInitialDensity S₂ᶜ N)
        atTop (nhds 0) := by
      simpa using h₁.compl.add h₂.compl
    exact squeeze_zero (natInitialDensity_nonneg _) hle htend
  have heq : (S₁ ∩ S₂)ᶜᶜ = S₁ ∩ S₂ := compl_compl _
  simpa only [heq, sub_zero] using hdc.compl

/-- Finite intersections of asymptotic density-`1` subsets of `ℕ` have asymptotic density `1`. -/
theorem hasAsymptoticDensity_one_iInter_fin {l : ℕ} {S : Fin l → Set ℕ}
    (hS : ∀ i : Fin l, HasAsymptoticDensity (S i) 1) :
    HasAsymptoticDensity {n | ∀ i, n ∈ S i} 1 := by
  induction l with
  | zero =>
    have heq : {n | ∀ i : Fin 0, n ∈ S i} = Set.univ := by ext n; simp
    rw [heq]
    exact hasAsymptoticDensity_univ
  | succ l ih =>
    have heq : {n | ∀ i : Fin (l + 1), n ∈ S i} =
        S 0 ∩ {n | ∀ i : Fin l, n ∈ S i.succ} := by
      ext n; simp [Fin.forall_fin_succ]
    rw [heq]
    exact hasAsymptoticDensity_one_inter (hS 0) (ih fun i ↦ hS i.succ)

/-- Pulling back a density-`1` set along integer division `n ↦ n / M` (`0 < M`) preserves
asymptotic natural density `1`. -/
theorem hasAsymptoticDensity_one_div {M : ℕ} (hM : 0 < M) {S : Set ℕ}
    (hS : HasAsymptoticDensity S 1) :
    HasAsymptoticDensity {n | n / M ∈ S} 1 := by
  classical
  let T : Set ℕ := {n | n / M ∈ S}
  have hcount : ∀ N : ℕ, natInitialCount Tᶜ N ≤ M * natInitialCount Sᶜ (N / M + 1) := fun N ↦ by
    have hsub : (Finset.range N).filter (· ∈ Tᶜ) ⊆
        ((Finset.range (N / M + 1)).filter (· ∈ Sᶜ)).biUnion
          fun r ↦ Finset.Ico (r * M) (r * M + M) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_compl_iff, T, Set.mem_ofPred_eq]
        at hn
      have hn_lt : n < M * (N / M + 1) := by
        rw [mul_comm, Nat.add_one_mul]
        exact hn.1.trans (Nat.lt_div_mul_add hM)
      refine Finset.mem_biUnion.mpr ⟨n / M, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hn_lt), hn.2⟩, ?_⟩
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · exact Nat.div_mul_le_self n M
      · have hmod := Nat.div_add_mod n M
        have hlt := Nat.mod_lt n hM
        rw [mul_comm] at hmod
        omega
    rw [natInitialCount_eq_card_filter]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    rw [Finset.sum_congr rfl fun r _ ↦ Nat.card_Ico (r * M) (r * M + M)]
    simp only [Nat.add_sub_cancel_left, Finset.sum_const, smul_eq_mul,
      ← natInitialCount_eq_card_filter, mul_comm]
    exact le_rfl
  have hdc : HasAsymptoticDensity Tᶜ 0 := by
    have ht_div : Tendsto (fun N : ℕ ↦ N / M + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun K ↦ ⟨K * M, fun N hN ↦
        le_trans ((Nat.le_div_iff_mul_le hM).mpr hN) (Nat.le_add_right _ 1)⟩
    have ht1 : Tendsto (fun N : ℕ ↦ natInitialDensity Sᶜ (N / M + 1)) atTop (nhds 0) := by
      simpa only [Function.comp_def, sub_self] using hS.compl.comp ht_div
    have ht2 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (M : ℝ) / (N : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
    have ht_prod : Tendsto (fun N : ℕ ↦
        natInitialDensity Sᶜ (N / M + 1) * (1 + (M : ℝ) / (N : ℝ))) atTop (nhds 0) := by
      simpa using ht1.mul ht2
    refine squeeze_zero' (Eventually.of_forall (natInitialDensity_nonneg Tᶜ)) ?_ ht_prod
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hqpos : (0 : ℝ) < ((N / M + 1 : ℕ) : ℝ) := by positivity
    have hc : (natInitialCount Tᶜ N : ℝ) ≤
        (M : ℝ) * (natInitialCount Sᶜ (N / M + 1) : ℝ) := by
      exact_mod_cast hcount N
    have hmul_le : (M : ℝ) * ((N / M + 1 : ℕ) : ℝ) ≤ (N : ℝ) + (M : ℝ) := by
      have h1 : M * (N / M + 1) ≤ N + M := by
        rw [Nat.mul_add_one]
        exact Nat.add_le_add_right (Nat.mul_div_le N M) M
      exact_mod_cast h1
    rw [natInitialDensity_def, natInitialDensity_def]
    calc
      (natInitialCount Tᶜ N : ℝ) / (N : ℝ)
        ≤ ((M : ℝ) * (natInitialCount Sᶜ (N / M + 1) : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hc hNpos.le
      _ = (natInitialCount Sᶜ (N / M + 1) : ℝ) / ((N / M + 1 : ℕ) : ℝ) *
            (((M : ℝ) * ((N / M + 1 : ℕ) : ℝ)) / (N : ℝ)) := by
            field_simp [hqpos.ne', hNpos.ne']
      _ ≤ (natInitialCount Sᶜ (N / M + 1) : ℝ) / ((N / M + 1 : ℕ) : ℝ) *
            (1 + (M : ℝ) / (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [show (1 : ℝ) + (M : ℝ) / (N : ℝ) = ((N : ℝ) + (M : ℝ)) / (N : ℝ) by
              field_simp [hNpos.ne']]
            exact div_le_div_of_nonneg_right hmul_le hNpos.le
  have heq : Tᶜᶜ = T := compl_compl T
  simpa only [heq, sub_zero] using hdc.compl

end DensityHelpers

/-! ### 2. Generic `[CommRing R] [Finite R]` Dichotomy Engines -/

section GenericEngines

private lemma getElem_digits_eq {p n j : ℕ} (hp : 2 ≤ p) (hj : j < (Nat.digits p n).length) :
    (Nat.digits p n)[j] = (n / p ^ j) % p := by
  have hp1 : 1 < p := hp
  induction j generalizing n with
  | zero =>
    have hn0 : n ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp
      (List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le _) hj))
    have hg := congrArg (·[0]?) (Nat.digits_eq_cons_digits_div hp1 hn0)
    rw [List.getElem?_eq_getElem hj, List.getElem?_cons_zero] at hg
    simpa using Option.some.inj hg
  | succ j ih =>
    have hn0 : n ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp
      (List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le _) hj))
    have hj' : j < (Nat.digits p (n / p)).length := by
      rw [Nat.digits_eq_cons_digits_div hp1 hn0, List.length_cons] at hj
      omega
    have hg := congrArg (·[j + 1]?) (Nat.digits_eq_cons_digits_div hp1 hn0)
    rw [List.getElem?_eq_getElem hj, List.getElem?_cons_succ, List.getElem?_eq_getElem hj'] at hg
    rw [Option.some.inj hg, ih hj', pow_succ', ← Nat.div_div_eq_div_mul]

private lemma getElem_paddedDigits_val {p e n j : ℕ} [NeZero p] (hp : 2 ≤ p)
    (hn : n < p ^ e) (hj : j < e) :
    ((Nat.digits p n ++ List.replicate (e - (Nat.digits p n).length) 0).map
      (Fin.ofNat p))[j]'(by
        have hlen := (Nat.digits_length_le_iff hp n).mpr hn
        simp only [List.length_map, List.length_append, List.length_replicate]; omega) =
      ⟨(n / p ^ j) % p, Nat.mod_lt _ (by omega)⟩ := by
  have hlen : (Nat.digits p n).length ≤ e := (Nat.digits_length_le_iff hp n).mpr hn
  rw [List.getElem_map]
  ext
  by_cases hj_dig : j < (Nat.digits p n).length
  · rw [List.getElem_append_left hj_dig, getElem_digits_eq hp hj_dig, Fin.val_ofNat,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
  · have hge : (Nat.digits p n).length ≤ j := not_lt.mp hj_dig
    rw [List.getElem_append_right hge, List.getElem_replicate]
    have hn_lt_pow : n < p ^ j := by
      have hpow_dig : n < p ^ (Nat.digits p n).length :=
        (Nat.digits_length_le_iff hp n).mp le_rfl
      exact hpow_dig.trans_le (Nat.pow_le_pow_right (by omega) hge)
    simp only [Nat.div_eq_of_lt hn_lt_pow, Nat.zero_mod, Fin.val_ofNat]

private lemma single_mul_matrix_mul_single {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (a : α) (M : Matrix α α R) :
    Matrix.single a a (1 : R) * M * Matrix.single a a 1 =
      M a a • Matrix.single a a 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.single, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · by_cases hi : a = i <;> by_cases hj : a = j <;> simp [hi, hj]
    · intro x _ hx; simp [hx.symm]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · intro y _ hy; simp [hy.symm]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma smul_single_pow_eq {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (a : α) (c : R) {t : ℕ} (ht : 0 < t) :
    (c • Matrix.single a a (1 : R)) ^ t = c ^ t • Matrix.single a a 1 := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t _ ih =>
    rw [pow_succ, ih, smul_mul_smul_comm, ← pow_succ]
    have hsq : Matrix.single a a (1 : R) * Matrix.single a a 1 = Matrix.single a a 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.single]
      rw [Finset.sum_eq_single a]
      · by_cases hi : a = i <;> by_cases hj : a = j <;> simp [hi, hj]
      · intro x _ hx; simp [hx.symm]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    rw [hsq]

/-- Over any commutative ring `R`, if `P ^ p = expandVars p P`, `laurentDeg P - 1 ≤ m`,
and `constantTerm (P ^ n₀)` is nilpotent in `R`, then `rzStateVec P m n = 0` with asymptotic
natural density `1`. -/
theorem hasAsymptoticDensity_one_rzStateVec_of_nilpotent {R : Type*} [CommRing R]
    {r p m : ℕ} (hp : p.Prime) {P : AddMonoidAlgebra R (Fin r → ℤ)}
    (hFrob : P ^ p = expandVars p P) (hP : laurentDeg P - 1 ≤ m)
    (hnilp : ∃ n₀ t : ℕ, 0 < t ∧ (constantTerm (P ^ n₀)) ^ t = 0) :
    HasAsymptoticDensity {n | rzStateVec P m n = 0} 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨n₀, t, ht_pos, hct_pow⟩ := hnilp
  let s : ℕ := m + 1
  let d₀ : List (Fin p) := (Nat.digits p n₀).map (Fin.ofNat p)
  let w₀ : List (Fin p) := List.replicate s 0 ++ d₀ ++ List.replicate s 0
  let W : List (Fin p) := (List.replicate t w₀).flatten
  let L : ℕ := W.length
  have hw₀_pos : 0 < w₀.length := by
    simp only [w₀, List.length_append, List.length_replicate, s]; omega
  have hL_pos : 0 < L := by
    dsimp only [L, W]
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_pos ht_pos hw₀_pos
  let B : Fin L → Fin p := fun idx ↦ W[idx]
  refine InfiniteWord.hasAsymptoticDensity_one_of_forall_contains_block hp.two_le hL_pos B
    fun q n hn_lt ⟨r_blk, hr_lt, hmatch⟩ ↦ ?_
  let e_tot : ℕ := L * q
  let w_pad : List (Fin p) :=
    (Nat.digits p n ++ List.replicate (e_tot - (Nat.digits p n).length) 0).map (Fin.ofNat p)
  have hlen_dig : (Nat.digits p n).length ≤ e_tot :=
    (Nat.digits_length_le_iff hp.two_le n).mpr hn_lt
  have hlen_pad : w_pad.length = e_tot := by
    simp only [w_pad, List.length_map, List.length_append, List.length_replicate]; omega
  have hslice_eq : (w_pad.drop (r_blk * L)).take L = W := by
    have hbound : r_blk * L + L ≤ e_tot := by
      have : (r_blk + 1) * L ≤ q * L := Nat.mul_le_mul_right L hr_lt
      rw [Nat.add_one_mul] at this
      exact this.trans_eq (Nat.mul_comm q L)
    have hlen_take : ((w_pad.drop (r_blk * L)).take L).length = L := by
      rw [List.length_take, List.length_drop, hlen_pad]
      exact Nat.min_eq_left (by omega)
    refine List.ext_getElem hlen_take fun idx hidx1 hidx2 ↦ ?_
    have hidx_tot : r_blk * L + idx < e_tot := by
      rw [hlen_take] at hidx1; omega
    rw [List.getElem_take, List.getElem_drop,
      getElem_paddedDigits_val hp.two_le hn_lt hidx_tot]
    have hB := hmatch ⟨idx, hidx2⟩
    dsimp only [B] at hB
    exact Fin.ext hB
  have hw_decomp : w_pad = w_pad.take (r_blk * L) ++ W ++ w_pad.drop (r_blk * L + L) := by
    have h1 : w_pad.drop (r_blk * L) = W ++ w_pad.drop (r_blk * L + L) := by
      have ht := (List.take_append_drop L (w_pad.drop (r_blk * L))).symm
      rwa [hslice_eq, List.drop_drop] at ht
    calc
      w_pad = w_pad.take (r_blk * L) ++ w_pad.drop (r_blk * L) :=
          (List.take_append_drop (r_blk * L) w_pad).symm
      _ = w_pad.take (r_blk * L) ++ (W ++ w_pad.drop (r_blk * L + L)) := by rw [h1]
      _ = w_pad.take (r_blk * L) ++ W ++ w_pad.drop (r_blk * L + L) :=
          (List.append_assoc _ _ _).symm
  let rep := rzLinearRep P (1 : AddMonoidAlgebra R (Fin r → ℤ)) p m
  let e₀₀ : Matrix (LaurentBoxIdx r m) (LaurentBoxIdx r m) R :=
    Matrix.single laurentBoxZero laurentBoxZero 1
  have hrep_s : rep.wordProd (List.replicate s 0) = e₀₀ :=
    rzLinearRep_wordProd_replicate_zero hp.two_le P 1 (le_refl (m + 1))
  have hd₀_entry : rep.wordProd d₀ laurentBoxZero laurentBoxZero = constantTerm (P ^ n₀) := by
    have hev : rep.evalWord d₀ = rep.eval n₀ := rfl
    have heval : rep.eval n₀ = constantTerm (P ^ n₀ * 1) :=
      rzLinearRep_eval_eq hp.two_le hFrob hP (by simp) n₀
    rw [mul_one] at heval
    rw [← heval, ← hev, InfiniteWord.LinearRep.evalWord_eq_dotProduct]
    simp only [rep, rzLinearRep_init, rzLinearRep_final, laurentVec_one_eq_piSingle,
      Matrix.mulVec_single_one]
    change _ = (Pi.single laurentBoxZero (1 : R) ⬝ᵥ
      ((rzLinearRep P 1 p m).wordProd d₀).col laurentBoxZero)
    rw [dotProduct, Finset.sum_eq_single laurentBoxZero]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  have hw₀_prod : rep.wordProd w₀ = constantTerm (P ^ n₀) • e₀₀ := by
    dsimp only [w₀]
    rw [InfiniteWord.LinearRep.wordProd_append, InfiniteWord.LinearRep.wordProd_append, hrep_s,
      single_mul_matrix_mul_single, hd₀_entry]
  have hW_prod : rep.wordProd W = 0 := by
    dsimp only [W]
    have hflat : ∀ (k : ℕ) (u : List (Fin p)),
        rep.wordProd (List.replicate k u).flatten = (rep.wordProd u) ^ k := fun k u ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, InfiniteWord.LinearRep.wordProd_append, ih,
          pow_succ']
    rw [hflat t w₀, hw₀_prod, smul_single_pow_eq _ _ ht_pos, hct_pow, zero_smul]
  have hpad_prod : rep.wordProd w_pad = 0 := by
    rw [hw_decomp, InfiniteWord.LinearRep.wordProd_append,
      InfiniteWord.LinearRep.wordProd_append, hW_prod, mul_zero, zero_mul]
  have hstate_eq : rzStateVec P m n = rep.wordProd w_pad *ᵥ rep.final := by
    rw [← rzLinearRep_stateVec_eq hp.two_le hFrob hP n]
    change rep.stateVec n = _
    rw [InfiniteWord.LinearRep.stateVec_def]
    have hw_split : w_pad =
        (Nat.digits p n).map (Fin.ofNat p) ++
          List.replicate (e_tot - (Nat.digits p n).length) 0 := by
      simp [w_pad, List.map_append, List.map_replicate]
    rw [hw_split, InfiniteWord.LinearRep.wordProd_append, ← Matrix.mulVec_mulVec,
      InfiniteWord.LinearRep.wordProd_replicate_zero_mulVec rep
        (rzLinearRep_step_zero_mulVec_final P 1 m)]
  rw [hstate_eq, hpad_prod, Matrix.zero_mulVec]

private lemma mem_expandWord_iter {k : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism k α)
    {x : α} {w : List α} (hx : x ∈ w) (b : ℕ) {y : α} (hy : y ∈ φ.iterWord x b) :
    y ∈ φ.expandWord^[b] w := by
  induction b generalizing y with
  | zero =>
    rw [TauCeti.UniformMorphism.iterWord_zero, List.mem_singleton] at hy
    subst hy
    exact hx
  | succ b ih =>
    rw [TauCeti.UniformMorphism.iterWord_succ, TauCeti.UniformMorphism.expandWord_def,
      List.mem_flatMap] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    rw [Function.iterate_succ_apply', TauCeti.UniformMorphism.expandWord_def, List.mem_flatMap]
    exact ⟨z, ih hz, hyz⟩

private lemma mem_iterWord_add {k : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism k α)
    {u x y : α} {a b : ℕ} (hx : x ∈ φ.iterWord u a) (hy : y ∈ φ.iterWord x b) :
    y ∈ φ.iterWord u (a + b) := by
  rw [TauCeti.UniformMorphism.iterWord_def, add_comm a b, Function.iterate_add_apply,
    ← TauCeti.UniformMorphism.iterWord_def]
  exact mem_expandWord_iter φ hx b hy

private lemma rzMatrix_zero_pow_mulVec_mem_iterWord {R : Type*} [CommRing R] {r p m : ℕ}
    (hp : p.Prime) (P : AddMonoidAlgebra R (Fin r → ℤ)) (u : LaurentBoxIdx r m → R) :
    (rzMatrix P p m 0) ^ (m + 1) *ᵥ u ∈
      (rzMorphism P p m).iterWord u (m + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hhead : ∀ k : ℕ, ∃ rest,
      (rzMorphism P p m).iterWord u k = ((rzMatrix P p m 0) ^ k *ᵥ u) :: rest := fun k ↦ by
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih =>
      obtain ⟨rest, hk⟩ := ih
      rw [TauCeti.UniformMorphism.iterWord_succ, hk, TauCeti.UniformMorphism.expandWord_cons]
      have hwb : ∃ rest_wb, (rzMorphism P p m).wordBlock ((rzMatrix P p m 0) ^ k *ᵥ u) =
          ((rzMorphism P p m).block ((rzMatrix P p m 0) ^ k *ᵥ u) 0) :: rest_wb := by
        cases hw : (rzMorphism P p m).wordBlock ((rzMatrix P p m 0) ^ k *ᵥ u) with
        | nil =>
          have hl := congrArg List.length hw
          rw [TauCeti.UniformMorphism.length_wordBlock, List.length_nil] at hl
          exact absurd hl hp.ne_zero
        | cons a l =>
          have ha0 : a = (rzMorphism P p m).block ((rzMatrix P p m 0) ^ k *ᵥ u) 0 := by
            have hg := congrArg (·[0]?) hw
            rw [List.getElem?_cons_zero, List.getElem?_eq_getElem (by simp [hp.pos]),
              TauCeti.UniformMorphism.getElem_wordBlock] at hg
            exact (Option.some.inj hg).symm
          exact ⟨l, by rw [ha0]⟩
      obtain ⟨rest_wb, hwb_eq⟩ := hwb
      refine ⟨rest_wb ++ (rzMorphism P p m).expandWord rest, ?_⟩
      rw [hwb_eq, List.cons_append, rzMorphism_block, Fin.val_zero, Matrix.mulVec_mulVec, pow_succ']
  obtain ⟨rest, hcons⟩ := hhead (m + 1)
  rw [hcons]
  exact List.mem_cons_self

private lemma exists_pow_range_eq_constantTerm {R : Type*} [CommRing R] [Finite R]
    {p r : ℕ} (hp : 2 ≤ p) (P : AddMonoidAlgebra R (Fin r → ℤ)) :
    ∃ s' : ℕ, ∀ n : ℕ, ∃ i < p ^ s', constantTerm (P ^ i) = constantTerm (P ^ n) := by
  classical
  have := Fintype.ofFinite R
  have hfin : (Set.range fun n : ℕ ↦ constantTerm (P ^ n)).Finite :=
    Set.finite_univ.subset (Set.subset_univ _)
  let F : Finset R := hfin.toFinset
  choose idx hidx using fun x (hx : x ∈ F) ↦ Set.mem_range.mp (hfin.mem_toFinset.mp hx)
  let N : ℕ := F.attach.sup fun x ↦ idx x.1 x.2 + 1
  refine ⟨N, fun n ↦ ?_⟩
  have hmem : constantTerm (P ^ n) ∈ F := hfin.mem_toFinset.mpr ⟨n, rfl⟩
  let i : ℕ := idx (constantTerm (P ^ n)) hmem
  have hi_lt_N : i < N :=
    (Nat.lt_succ_self i).trans_le (Finset.le_sup (f := fun x : {x // x ∈ F} ↦ idx x.1 x.2 + 1)
      (Finset.mem_attach F ⟨constantTerm (P ^ n), hmem⟩))
  have hN_le_pow : N ≤ p ^ N := (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp N)).le
  exact ⟨i, hi_lt_N.trans_le hN_le_pow, hidx _ hmem⟩

/-- Over any finite commutative ring `R`, if `P ^ p = expandVars p P` and `laurentDeg P - 1 ≤ m`,
there exists a uniform `t₀` such that whenever `constantTerm (P ^ n)` is a unit in `R`,
`rzStateVec P m 0` appears in `(rzMorphism P p m).iterWord (rzStateVec P m n) t₀`. -/
theorem exists_v0_mem_iterate_rzMorphism_of_isUnit {R : Type*} [CommRing R] [Finite R]
    {r p m : ℕ} (hp : p.Prime) {P : AddMonoidAlgebra R (Fin r → ℤ)}
    (hFrob : P ^ p = expandVars p P) (hP : laurentDeg P - 1 ≤ m) :
    ∃ t₀ : ℕ, ∀ n : ℕ, IsUnit (constantTerm (P ^ n)) →
      rzStateVec P m 0 ∈ (rzMorphism P p m).iterWord (rzStateVec P m n) t₀ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have := Fintype.ofFinite R
  have := Fintype.ofFinite Rˣ
  let φ := rzMorphism P p m
  let v₀ : LaurentBoxIdx r m → R := rzStateVec P m 0
  let s : ℕ := m + 1
  obtain ⟨s', hs'⟩ := exists_pow_range_eq_constantTerm hp.two_le P
  let K : ℕ := Fintype.card Rˣ - 1
  refine ⟨(s' + s) * K + s, fun n hn_unit ↦ ?_⟩
  let c : R := constantTerm (P ^ n)
  have hmem_s : ∀ w : ℕ,
      constantTerm (P ^ w) • v₀ ∈ φ.iterWord (rzStateVec P m w) s := fun w ↦ by
    have hmul := rzMatrix_zero_pow_mulVec hp.two_le P (le_refl s) (rzStateVec P m w)
    rw [rzStateVec_apply_boxZero] at hmul
    rw [← hmul]
    exact rzMatrix_zero_pow_mulVec_mem_iterWord hp P (rzStateVec P m w)
  have hmem_v₀ : c • v₀ ∈ φ.iterWord v₀ (s' + s) := by
    obtain ⟨i, hi_lt, hi_eq⟩ := hs' n
    have hi_in : rzStateVec P m i ∈ φ.iterWord v₀ s' := by
      have heq := (isProlongable_rzMorphism P m).iterWord_eq_map_range hp.two_le s'
      change φ.iterWord v₀ s' = (List.range (p ^ s')).map (φ.fixedPoint v₀) at heq
      rw [heq, List.mem_map]
      refine ⟨i, List.mem_range.mpr hi_lt, ?_⟩
      change rzFixedPoint P p m i = rzStateVec P m i
      exact rzFixedPoint_eq_rzStateVec hp.two_le hFrob hP i
    have hi_s : c • v₀ ∈ φ.iterWord (rzStateVec P m i) s := by
      dsimp only [c]
      rw [← hi_eq]
      exact hmem_s i
    exact mem_iterWord_add φ hi_in hi_s
  have hpow_mem : ∀ j : ℕ,
      (c ^ (j + 1)) • v₀ ∈ φ.iterWord (rzStateVec P m n) ((s' + s) * j + s) := fun j ↦ by
    induction j with
    | zero => simpa using hmem_s n
    | succ j ih =>
      have hsmul : (c ^ (j + 2)) • v₀ ∈ φ.iterWord ((c ^ (j + 1)) • v₀) (s' + s) := by
        rw [rzMorphism_iterWord_smul, List.mem_map]
        refine ⟨c • v₀, hmem_v₀, ?_⟩
        rw [smul_smul, ← pow_succ]
      rw [Nat.mul_succ, add_right_comm]
      exact mem_iterWord_add φ ih hsmul
  have hunit_pow : c ^ (K + 1) = 1 := by
    obtain ⟨u, hu⟩ := hn_unit
    have hcard_pos : 0 < Fintype.card Rˣ := Fintype.card_pos
    have hK : K + 1 = Fintype.card Rˣ := Nat.sub_add_cancel hcard_pos
    dsimp only [c]
    rw [hK, ← hu, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  have hv_res := hpow_mem K
  rw [hunit_pow, one_smul] at hv_res
  exact hv_res

private lemma iterate_expandWord_append {k : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism k α)
    (t : ℕ) (u v : List α) :
    φ.expandWord^[t] (u ++ v) = φ.expandWord^[t] u ++ φ.expandWord^[t] v := by
  induction t with
  | zero => simp
  | succ t ih => simp only [Function.iterate_succ_apply', ih, φ.expandWord_append]

private lemma length_iterate_expandWord {k : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism k α)
    (t : ℕ) (w : List α) :
    (φ.expandWord^[t] w).length = k ^ t * w.length := by
  induction t with
  | zero => simp
  | succ t ih => simp only [Function.iterate_succ_apply', φ.length_expandWord, ih, pow_succ]; ring

private lemma infSlice_iterWord_eq {k : ℕ} {α : Type*} [NeZero k] (hk : 2 ≤ k)
    {φ : TauCeti.UniformMorphism k α} {a₀ : α} (hφ : φ.IsProlongable a₀) (T n : ℕ) :
    InfiniteWord.infSlice (φ.fixedPoint a₀) (k ^ T * n) (k ^ T) =
      φ.iterWord (φ.fixedPoint a₀ n) T := by
  refine List.ext_getElem (by simp) fun d hd1 hd2 ↦ ?_
  rw [InfiniteWord.length_infSlice] at hd1
  rw [InfiniteWord.getElem_infSlice]
  have hd_wb : d < ((φ.pow T).wordBlock (φ.fixedPoint a₀ n)).length := by simpa using hd1
  have hget := (φ.pow T).getElem_wordBlock (φ.fixedPoint a₀ n) d hd_wb
  have hmul := hφ.fixedPoint_pow_mul_add hk T n ⟨d, hd1⟩
  rw [← hmul] at hget
  simpa [TauCeti.UniformMorphism.wordBlock_pow] using hget.symm

private lemma exists_slice_in_iterWord_block {k : ℕ} {α : Type*} [NeZero k] (hk : 2 ≤ k)
    {φ : TauCeti.UniformMorphism k α} {a₀ : α} (hφ : φ.IsProlongable a₀)
    {u : List α} {i₀ t₁ t₀ n : ℕ}
    (hi₀ : InfiniteWord.infSlice (φ.fixedPoint a₀) i₀ u.length = u)
    (ht₁ : i₀ + u.length ≤ k ^ t₁) (hmem : a₀ ∈ φ.iterWord (φ.fixedPoint a₀ n) t₀) :
    ∃ off : ℕ, off + u.length ≤ k ^ (t₀ + t₁) ∧
      InfiniteWord.infSlice (φ.fixedPoint a₀) (k ^ (t₀ + t₁) * n + off) u.length = u := by
  obtain ⟨x₀, y₀, heq⟩ := List.mem_iff_append.mp hmem
  have hlen_xy : x₀.length + 1 + y₀.length = k ^ t₀ := by
    have hl := congrArg List.length heq
    simp only [φ.length_iterWord, List.length_append, List.length_cons] at hl
    omega
  have hxp1 : x₀.length + 1 ≤ k ^ t₀ := by omega
  let off : ℕ := k ^ t₁ * x₀.length + i₀
  have hoff_le : off + u.length ≤ k ^ (t₀ + t₁) := by
    calc
      off + u.length = k ^ t₁ * x₀.length + (i₀ + u.length) := by dsimp only [off]; ring
      _ ≤ k ^ t₁ * x₀.length + k ^ t₁ := Nat.add_le_add_left ht₁ _
      _ = k ^ t₁ * (x₀.length + 1) := by ring
      _ ≤ k ^ t₁ * k ^ t₀ := Nat.mul_le_mul_left _ hxp1
      _ = k ^ (t₀ + t₁) := by rw [← pow_add, add_comm]
  refine ⟨off, hoff_le, List.ext_getElem (by simp) fun r hr _ ↦ ?_⟩
  rw [InfiniteWord.length_infSlice] at hr
  have hr_tot : off + r < k ^ (t₀ + t₁) := by omega
  have hexp : φ.iterWord (φ.fixedPoint a₀ n) (t₀ + t₁) =
      φ.expandWord^[t₁] x₀ ++ φ.iterWord a₀ t₁ ++ φ.expandWord^[t₁] y₀ := by
    rw [← List.singleton_append] at heq
    rw [TauCeti.UniformMorphism.iterWord_def, add_comm t₀ t₁, Function.iterate_add_apply,
      ← TauCeti.UniformMorphism.iterWord_def, heq, iterate_expandWord_append,
      iterate_expandWord_append, ← TauCeti.UniformMorphism.iterWord_def, List.append_assoc]
  have hlen_x : (φ.expandWord^[t₁] x₀).length = k ^ t₁ * x₀.length :=
    length_iterate_expandWord φ t₁ x₀
  have hir_pow : i₀ + r < k ^ t₁ := by omega
  have h1 : φ.fixedPoint a₀ (k ^ (t₀ + t₁) * n + off + r) =
      (φ.iterWord (φ.fixedPoint a₀ n) (t₀ + t₁))[off + r]'(by
        rw [φ.length_iterWord]; exact hr_tot) := by
    have hslice := infSlice_iterWord_eq hk hφ (t₀ + t₁) n
    have hget := congrArg (·[off + r]?) hslice
    rw [List.getElem?_eq_getElem (by simp [hr_tot]),
      List.getElem?_eq_getElem (by rw [φ.length_iterWord]; exact hr_tot),
      InfiniteWord.getElem_infSlice] at hget
    rw [add_assoc]
    exact Option.some.inj hget
  have h2 : (φ.iterWord (φ.fixedPoint a₀ n) (t₀ + t₁))[off + r]'(by
        rw [φ.length_iterWord]; exact hr_tot) =
      (φ.iterWord a₀ t₁)[i₀ + r]'(by rw [φ.length_iterWord]; exact hir_pow) := by
    have hlen_mid : (φ.expandWord^[t₁] x₀ ++ φ.iterWord a₀ t₁).length =
        k ^ t₁ * x₀.length + k ^ t₁ := by
      simp [hlen_x, φ.length_iterWord]
    have hlt1 : off + r < (φ.expandWord^[t₁] x₀ ++ φ.iterWord a₀ t₁).length := by
      rw [hlen_mid]; dsimp only [off]; omega
    have hge1 : (φ.expandWord^[t₁] x₀).length ≤ off + r := by
      rw [hlen_x]; dsimp only [off]; omega
    have hg1 : (φ.expandWord^[t₁] x₀ ++ φ.iterWord a₀ t₁ ++ φ.expandWord^[t₁] y₀)[off + r]'(by
          rw [← hexp, φ.length_iterWord]; exact hr_tot) =
        (φ.expandWord^[t₁] x₀ ++ φ.iterWord a₀ t₁)[off + r]'hlt1 :=
      List.getElem_append_left hlt1
    have hg2 : (φ.expandWord^[t₁] x₀ ++ φ.iterWord a₀ t₁)[off + r]'hlt1 =
        (φ.iterWord a₀ t₁)[off + r - (φ.expandWord^[t₁] x₀).length]'(by
          rw [hlen_x, φ.length_iterWord]; dsimp only [off]; omega) :=
      List.getElem_append_right hge1
    simp only [hexp]
    rw [hg1, hg2]
    congr 1
    rw [hlen_x]
    dsimp only [off]
    omega
  have h3 : (φ.iterWord a₀ t₁)[i₀ + r]'(by rw [φ.length_iterWord]; exact hir_pow) = u[r] := by
    rw [hφ.getElem_iterWord hk t₁ (by rw [φ.length_iterWord]; exact hir_pow)]
    have hget : (InfiniteWord.infSlice (φ.fixedPoint a₀) i₀ u.length)[r]'(by simp [hr]) =
        u[r] := by simp [hi₀]
    rw [← hget, InfiniteWord.getElem_infSlice]
  rw [InfiniteWord.getElem_infSlice]
  change φ.fixedPoint a₀ (k ^ (t₀ + t₁) * n + off + r) = u[r]
  rw [h1, h2, h3]

/-- If `rzStateVec P m 0` appears in every `(rzMorphism P p m).iterWord (rzStateVec P m n) t₀`,
then `rzFixedPoint P p m` is uniformly recurrent. -/
theorem isUniformlyRecurrentOneSided_rzFixedPoint_of_forall_v0_mem {R : Type*} [CommSemiring R]
    {r p m : ℕ} [NeZero p] (hp : 2 ≤ p) {P : AddMonoidAlgebra R (Fin r → ℤ)}
    (hFrob : P ^ p = expandVars p P) (hP : laurentDeg P - 1 ≤ m) {t₀ : ℕ}
    (ht₀ : ∀ n : ℕ, rzStateVec P m 0 ∈ (rzMorphism P p m).iterWord (rzStateVec P m n) t₀) :
    InfiniteWord.IsUniformlyRecurrentOneSided (rzFixedPoint P p m) := by
  let φ := rzMorphism P p m
  let v₀ := rzStateVec P m 0
  have hφ : φ.IsProlongable v₀ := isProlongable_rzMorphism P m
  intro u ⟨i₀, hi₀⟩
  let t₁ : ℕ := i₀ + u.length
  have ht₁ : i₀ + u.length ≤ p ^ t₁ := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _)
  refine ⟨2 * p ^ (t₀ + t₁), fun j ↦ ?_⟩
  let n : ℕ := j / p ^ (t₀ + t₁) + 1
  have hpow_pos : 0 < p ^ (t₀ + t₁) := pow_pos (by omega) _
  have hj_lt : j < p ^ (t₀ + t₁) * n := by
    dsimp only [n]; rw [Nat.mul_add_one, mul_comm]; exact Nat.lt_div_mul_add hpow_pos
  have hn_le : p ^ (t₀ + t₁) * n ≤ j + p ^ (t₀ + t₁) := by
    dsimp only [n]; rw [Nat.mul_add_one, mul_comm]
    exact Nat.add_le_add_right (Nat.div_mul_le_self j _) _
  have hmem : v₀ ∈ φ.iterWord (φ.fixedPoint v₀ n) t₀ := by
    change rzStateVec P m 0 ∈ φ.iterWord (rzFixedPoint P p m n) t₀
    rw [rzFixedPoint_eq_rzStateVec hp hFrob hP n]
    exact ht₀ n
  obtain ⟨off, hoff_le, hoff_eq⟩ := exists_slice_in_iterWord_block hp hφ hi₀ ht₁ hmem
  exact ⟨p ^ (t₀ + t₁) * n + off, by omega, by omega, hoff_eq⟩

/-- Over any finite commutative semiring `R`, if `rzStateVec P m 0` appears in every
`(rzMorphism P p m).iterWord (rzStateVec P m n) t₀`, then `rzStateVec P m` is linearly
recurrent. -/
theorem isLinearlyRecurrentOneSided_rzStateVec_of_forall_v0_mem {R : Type*} [CommSemiring R]
    [Finite R] {r p m : ℕ} (hp : 2 ≤ p) {P : AddMonoidAlgebra R (Fin r → ℤ)}
    (hFrob : P ^ p = expandVars p P) (hP : laurentDeg P - 1 ≤ m) {t₀ : ℕ}
    (ht₀ : ∀ n : ℕ, rzStateVec P m 0 ∈ (rzMorphism P p m).iterWord (rzStateVec P m n) t₀) :
    InfiniteWord.IsLinearlyRecurrentOneSided (rzStateVec P m) := by
  have : NeZero p := ⟨by omega⟩
  have hur : InfiniteWord.IsUniformlyRecurrentOneSided (rzStateVec P m) := by
    have heq : rzStateVec P m = rzFixedPoint P p m :=
      funext fun n ↦ (rzFixedPoint_eq_rzStateVec hp hFrob hP n).symm
    rw [heq]
    exact isUniformlyRecurrentOneSided_rzFixedPoint_of_forall_v0_mem hp hFrob hP ht₀
  exact (isAutomatic_rzStateVec hp hFrob hP).isLinearlyRecurrentOneSided hp hur

/-- If `rzStateVec P m 0` appears in `(rzMorphism P p m).iterWord (rzStateVec P m n₀) t₀` for
some `0 < n₀`, then `rzStateVec P m` is recurrent. -/
theorem isRecurrentOneSided_rzStateVec_of_v0_mem_pos {R : Type*} [CommSemiring R]
    {r p m n₀ t₀ : ℕ} (hp : 2 ≤ p) (hn₀ : 0 < n₀) {P : AddMonoidAlgebra R (Fin r → ℤ)}
    (hFrob : P ^ p = expandVars p P) (hP : laurentDeg P - 1 ≤ m)
    (hmem : rzStateVec P m 0 ∈ (rzMorphism P p m).iterWord (rzStateVec P m n₀) t₀) :
    InfiniteWord.IsRecurrentOneSided (rzStateVec P m) := by
  have : NeZero p := ⟨by omega⟩
  let φ := rzMorphism P p m
  let v₀ := rzStateVec P m 0
  have hφ : φ.IsProlongable v₀ := isProlongable_rzMorphism P m
  have heq : rzStateVec P m = rzFixedPoint P p m :=
    funext fun n ↦ (rzFixedPoint_eq_rzStateVec hp hFrob hP n).symm
  rw [heq, InfiniteWord.isRecurrentOneSided_iff_exists_gt]
  intro u ⟨i₀, hi₀⟩
  let t₁ : ℕ := i₀ + u.length
  have ht₁ : i₀ + u.length ≤ p ^ t₁ := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _)
  have hmem' : v₀ ∈ φ.iterWord (φ.fixedPoint v₀ n₀) t₀ := by
    change rzStateVec P m 0 ∈ φ.iterWord (rzFixedPoint P p m n₀) t₀
    rw [rzFixedPoint_eq_rzStateVec hp hFrob hP n₀]
    exact hmem
  obtain ⟨off, _, hoff_eq⟩ := exists_slice_in_iterWord_block hp hφ hi₀ ht₁ hmem'
  have hj_pos : 0 < p ^ (t₀ + t₁) * n₀ + off :=
    Nat.add_pos_left (Nat.mul_pos (pow_pos (by omega) _) hn₀) off
  exact ⟨p ^ (t₀ + t₁) * n₀ + off, hj_pos, hoff_eq⟩

end GenericEngines

/-! ### 3. Section 4 Theorems Modulo a Prime $p$ -/

section CheckBound

/-- Explicit check bound $B_{P,p} = p^{p^{(2(\deg P - 1) + 1)^r}}$ from Proposition
`\ref{check_bound}`, written with `2 * (d - 1) + 1` so it evaluates to `p ^ p` at `d = 0` and
`p ^ (p ^ (2 * d - 1) ^ r)` for `1 ≤ d`. -/
def rzCheckBound (r d p : ℕ) : ℕ :=
  p ^ (p ^ ((2 * (d - 1) + 1) ^ r))

/-- Definitional unfolding of `ConstantTermSeq.rzCheckBound`. -/
theorem rzCheckBound_def (r d p : ℕ) :
    rzCheckBound r d p = p ^ (p ^ ((2 * (d - 1) + 1) ^ r)) := rfl

/-- For `0 < p`, `rzCheckBound r d p` is strictly positive. -/
theorem rzCheckBound_pos {r d p : ℕ} (hp : 0 < p) : 0 < rzCheckBound r d p :=
  pow_pos hp _

private lemma ofDigits_lt_pow_of_forall_lt {p : ℕ} :
    ∀ (l : List ℕ), (∀ d ∈ l, d < p) → Nat.ofDigits p l < p ^ l.length
  | [], _ => by simp
  | d :: l, hl => by
    have hd : d < p := hl d List.mem_cons_self
    have ih := ofDigits_lt_pow_of_forall_lt l fun e he ↦ hl e (List.mem_cons_of_mem d he)
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    calc d + p * Nat.ofDigits p l < p + p * Nat.ofDigits p l := Nat.add_lt_add_right hd _
      _ = p * (Nat.ofDigits p l + 1) := by ring
      _ ≤ p * p ^ l.length := Nat.mul_le_mul_left p ih

/-- **Proposition `\ref{check_bound}` (`ZMod p` form)**: if `constantTerm (P ^ n) = 0` for some
`n : ℕ`, then `constantTerm (P ^ n₀) = 0` for some `n₀ < rzCheckBound r (laurentDeg P) p`. -/
theorem exists_lt_rzCheckBound_zmod {r p : ℕ} (hp : p.Prime)
    {P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)} (h : ∃ n : ℕ, constantTerm (P ^ n) = 0) :
    ∃ n₀ < rzCheckBound r (laurentDeg P) p, constantTerm (P ^ n₀) = 0 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let m : ℕ := laurentDeg P - 1
  let rep := rzLinearRep P (1 : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) p m
  have hP : laurentDeg P - 1 ≤ m := le_rfl
  have hQ : laurentDeg (1 : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) ≤ m := by simp
  obtain ⟨n, hn⟩ := h
  let w_init : List (Fin p) := (Nat.digits p n).map (Fin.ofNat p)
  have hw_init : rep.evalWord w_init = 0 := by
    change rep.eval n = 0
    rw [rzLinearRep_eval_zmod hp hP hQ n, mul_one, hn]
  let len_set : Set ℕ := {k : ℕ | ∃ u : List (Fin p), u.length = k ∧ rep.evalWord u = 0}
  have hne : len_set.Nonempty := ⟨w_init.length, w_init, rfl, hw_init⟩
  let k_min : ℕ := Nat.find hne
  obtain ⟨u₀, hu₀_len, hu₀_eval⟩ := Nat.find_spec hne
  have hmin : ∀ u : List (Fin p), rep.evalWord u = 0 → k_min ≤ u.length := fun u hu ↦
    Nat.find_min' hne ⟨u, rfl, hu⟩
  have hlen_lt : k_min < p ^ ((2 * m + 1) ^ r) := by
    by_contra! hle
    let f : Fin (k_min + 1) → (LaurentBoxIdx r m → ZMod p) :=
      fun idx ↦ rep.init ᵥ* rep.wordProd (u₀.take (idx : ℕ))
    have hcard_lt :
        Fintype.card (LaurentBoxIdx r m → ZMod p) < Fintype.card (Fin (k_min + 1)) := by
      rw [Fintype.card_fun, ZMod.card p, card_laurentBoxIdx, Fintype.card_fin]
      omega
    obtain ⟨i₁, i₂, hi_ne, hfi⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    wlog hlt : i₁ < i₂ generalizing i₁ i₂
    · exact this i₂ i₁ hi_ne.symm hfi.symm ((lt_or_gt_of_ne hi_ne).resolve_left hlt)
    let k₁ : ℕ := i₁; let k₂ : ℕ := i₂
    have hk₂_le : k₂ ≤ u₀.length := by rw [hu₀_len]; exact Nat.lt_succ_iff.mp i₂.isLt
    let u' : List (Fin p) := u₀.take k₁ ++ u₀.drop k₂
    have hu'_len : u'.length < k_min := by
      simp only [u', List.length_append, List.length_take, List.length_drop, hu₀_len]
      have hk₁_lt : k₁ < k₂ := hlt
      omega
    have hu'_eval : rep.evalWord u' = 0 := by
      rw [InfiniteWord.LinearRep.evalWord_eq_vecMul_dotProduct,
        InfiniteWord.LinearRep.wordProd_append, ← Matrix.vecMul_vecMul]
      have hst : rep.init ᵥ* rep.wordProd (u₀.take k₁) =
          rep.init ᵥ* rep.wordProd (u₀.take k₂) := hfi
      rw [hst, Matrix.vecMul_vecMul, ← InfiniteWord.LinearRep.wordProd_append,
        List.take_append_drop, ← InfiniteWord.LinearRep.evalWord_eq_vecMul_dotProduct]
      exact hu₀_eval
    exact absurd (hmin u' hu'_eval) (not_le_of_gt hu'_len)
  have hno_zero_last : ∀ h : u₀ ≠ [], u₀.getLast h ≠ 0 := by
    intro hne_u hlast
    have hdrop : u₀ = u₀.dropLast ++ [u₀.getLast hne_u] :=
      (List.dropLast_append_getLast hne_u).symm
    have hev_drop : rep.evalWord u₀.dropLast = 0 := by
      have h1 : rep.evalWord (u₀.dropLast ++ List.replicate 1 0) = rep.evalWord u₀.dropLast :=
        rzLinearRep_evalWord_append_zeros P 1 m u₀.dropLast 1
      rw [List.replicate_one, ← hlast, ← hdrop] at h1
      exact h1.symm.trans hu₀_eval
    have hlt_drop : u₀.dropLast.length < k_min := by
      rw [List.length_dropLast, hu₀_len]
      exact Nat.sub_lt (List.length_pos_of_ne_nil hne_u |>.trans_eq hu₀_len) Nat.zero_lt_one
    exact absurd (hmin u₀.dropLast hev_drop) (not_le_of_gt hlt_drop)
  let n₀ : ℕ := Nat.ofDigits p (u₀.map Fin.val)
  have hn₀_lt : n₀ < rzCheckBound r (laurentDeg P) p := by
    have h1 : n₀ < p ^ u₀.length := by
      simpa [n₀] using ofDigits_lt_pow_of_forall_lt (u₀.map Fin.val) fun d hd ↦ by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd; exact c.isLt
    have h2 : p ^ u₀.length < p ^ (p ^ ((2 * m + 1) ^ r)) :=
      Nat.pow_lt_pow_right hp.one_lt (hu₀_len.symm ▸ hlen_lt)
    exact h1.trans h2
  have hdig : Nat.digits p n₀ = u₀.map Fin.val := by
    refine Nat.digits_ofDigits p hp.one_lt (u₀.map Fin.val) (fun d hd ↦ ?_) (fun hne_m ↦ ?_)
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd; exact c.isLt
    · have hne_u : u₀ ≠ [] := fun h ↦ by simp [h] at hne_m
      rw [List.getLast_map]
      exact Fin.val_ne_iff.mpr (hno_zero_last hne_u)
  have hn₀_eval : constantTerm (P ^ n₀) = 0 := by
    rw [← mul_one (P ^ n₀), ← rzLinearRep_eval_zmod hp hP hQ n₀,
      InfiniteWord.LinearRep.eval_def, hdig, List.map_map]
    have hid : ((Fin.ofNat p ∘ Fin.val) : Fin p → Fin p) = id := funext fun c ↦ by ext; simp
    rw [hid, List.map_id]
    exact hu₀_eval
  exact ⟨n₀, hn₀_lt, hn₀_eval⟩

/-- **Proposition `\ref{check_bound}` (`ℤ` form)**: for any integer Laurent polynomial `P` and
prime `p`, if `(p : ℤ) ∣ constantTerm (P ^ n)` for some `n`, then `(p : ℤ) ∣ constantTerm (P ^ n₀)`
for some `n₀ < rzCheckBound r (laurentDeg P) p`. -/
theorem exists_lt_rzCheckBound_of_dvd_constantTerm {r p : ℕ} (hp : p.Prime)
    {P : AddMonoidAlgebra ℤ (Fin r → ℤ)} (h : ∃ n : ℕ, (p : ℤ) ∣ constantTerm (P ^ n)) :
    ∃ n₀ < rzCheckBound r (laurentDeg P) p, (p : ℤ) ∣ constantTerm (P ^ n₀) := by
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod p))
  have hcast : ∀ n : ℕ, (p : ℤ) ∣ constantTerm (P ^ n) ↔ constantTerm ((Φ P) ^ n) = 0 := by
    intro n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) (constantTerm (P ^ n)) = 0 ↔ _
    rw [← constantTerm_map_ringHom (Int.castRingHom (ZMod p)), map_pow]
  obtain ⟨n, hn⟩ := h
  obtain ⟨n₀, hn₀_lt, hn₀_eq⟩ := exists_lt_rzCheckBound_zmod hp ⟨n, (hcast n).mp hn⟩
  have hdeg : laurentDeg (Φ P) ≤ laurentDeg P := laurentDeg_map_ringHom_le _ P
  have hbound : rzCheckBound r (laurentDeg (Φ P)) p ≤ rzCheckBound r (laurentDeg P) p := by
    refine Nat.pow_le_pow_right hp.pos (Nat.pow_le_pow_right hp.pos (Nat.pow_le_pow_left ?_ r))
    omega
  exact ⟨n₀, hn₀_lt.trans_le hbound, (hcast n₀).mpr hn₀_eq⟩

/-- **Unlabeled Conjecture (Section 4)**: in one variable (`r = 1`), for any prime `p` and
nonconstant integer Laurent polynomial `P` (`0 < laurentDeg P`), if `(p : ℤ) ∣ constantTerm (P ^ n)`
for some `n`, then `(p : ℤ) ∣ constantTerm (P ^ n₀)` for some `n₀ < p ^ laurentDeg P`. -/
def singleVarCheckBoundConjecture : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (P : AddMonoidAlgebra ℤ (Fin 1 → ℤ)), 0 < laurentDeg P →
    (∃ n : ℕ, (p : ℤ) ∣ constantTerm (P ^ n)) →
      ∃ n₀ < p ^ laurentDeg P, (p : ℤ) ∣ constantTerm (P ^ n₀)

/-- Definitional unfolding of `ConstantTermSeq.singleVarCheckBoundConjecture`. -/
theorem singleVarCheckBoundConjecture_def :
    singleVarCheckBoundConjecture =
      (∀ (p : ℕ), p.Prime → ∀ (P : AddMonoidAlgebra ℤ (Fin 1 → ℤ)), 0 < laurentDeg P →
        (∃ n : ℕ, (p : ℤ) ∣ constantTerm (P ^ n)) →
          ∃ n₀ < p ^ laurentDeg P, (p : ℤ) ∣ constantTerm (P ^ n₀)) := rfl

/-- Necessity of `0 < laurentDeg P` in `singleVarCheckBoundConjecture`: the constant polynomial
`P = p` has `laurentDeg P = 0` and `(p : ℤ) ∣ constantTerm (P ^ 1)`, yet `p ^ laurentDeg P = 1`
only allows `n₀ = 0`, where `constantTerm (P ^ 0) = 1`. -/
theorem not_singleVarCheckBound_deg_zero {p : ℕ} (hp : p.Prime) :
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := (p : AddMonoidAlgebra ℤ (Fin 1 → ℤ))
    laurentDeg P = 0 ∧ (p : ℤ) ∣ constantTerm (P ^ 1) ∧
      ∀ n₀ < p ^ laurentDeg P, ¬ (p : ℤ) ∣ constantTerm (P ^ n₀) := by
  intro P
  have hdeg : laurentDeg P = 0 := by
    have hP_eq : P = AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (p : ℤ) := by
      simp [P, AddMonoidAlgebra.natCast_def]
    rw [hP_eq]
    exact Nat.eq_zero_of_le_zero ((laurentDeg_single_le 0 (p : ℤ)).trans (by simp))
  refine ⟨hdeg, ?_, ?_⟩
  · have hP_eq : P = AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (p : ℤ) := by
      simp [P, AddMonoidAlgebra.natCast_def]
    rw [pow_one, hP_eq, constantTerm_single]
    simp
  · intro n₀ hn₀
    rw [hdeg, pow_zero, Nat.lt_one_iff] at hn₀
    subst hn₀
    rw [pow_zero, constantTerm_one, ← Int.natCast_one, Int.natCast_dvd_natCast]
    exact hp.not_dvd_one

end CheckBound

section MainPrimeDichotomy

private lemma dvd_constantTerm_iff_zmod_eq_zero {r p : ℕ}
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (n : ℕ) :
    (p : ℤ) ∣ constantTerm (P ^ n) ↔
      constantTerm ((AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod p)) P) ^ n) =
        0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod p) (constantTerm (P ^ n)) = 0 ↔ _
  rw [← constantTerm_map_ringHom, map_pow]

private lemma constantTerm_mod_prime_eq_dotProduct {r p m : ℕ}
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) (hQ_le : laurentDeg Q ≤ m) (n : ℕ) :
    let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod p))
    ((constantTerm (P ^ n * Q) : ℤ) : ZMod p) =
      dotProduct (laurentVec m (Φ Q)) (rzStateVec (Φ P) m n) := by
  intro Φ
  have hQ : laurentDeg (Φ Q) ≤ m := (laurentDeg_map_ringHom_le _ Q).trans hQ_le
  change Int.castRingHom (ZMod p) (constantTerm (P ^ n * Q)) = _
  rw [← constantTerm_map_ringHom, map_mul, map_pow]
  exact (dotProduct_laurentVec_rzStateVec (Φ P) hQ n).symm

/-- **Theorem `\ref{zero_density}`**: if `p` is prime and `(p : ℤ) ∣ constantTerm (P ^ n₀)` for
some `n₀`, then for every `Q`, `{n | ((constantTerm (P ^ n * Q) : ℤ) : ZMod p) = 0}` has
asymptotic natural density `1`. -/
theorem hasAsymptoticDensity_one_constantTerm_mod_prime {r p : ℕ} (hp : p.Prime)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) (h : ∃ n₀ : ℕ, (p : ℤ) ∣ constantTerm (P ^ n₀)) :
    HasAsymptoticDensity {n | ((constantTerm (P ^ n * Q) : ℤ) : ZMod p) = 0} 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod p))
  let m : ℕ := max (laurentDeg P - 1) (laurentDeg Q)
  have hdegP : laurentDeg (Φ P) ≤ laurentDeg P := laurentDeg_map_ringHom_le _ P
  have hP : laurentDeg (Φ P) - 1 ≤ m := by omega
  obtain ⟨n₀, hn₀⟩ := h
  have hct0 : (constantTerm ((Φ P) ^ n₀)) ^ 1 = 0 := by
    rw [pow_one]
    exact (dvd_constantTerm_iff_zmod_eq_zero P n₀).mp hn₀
  have hdens_state : HasAsymptoticDensity {n | rzStateVec (Φ P) m n = 0} 1 :=
    hasAsymptoticDensity_one_rzStateVec_of_nilpotent hp (pow_prime_eq_expandVars_zmod hp (Φ P)) hP
      ⟨n₀, 1, Nat.zero_lt_one, hct0⟩
  refine hasAsymptoticDensity_one_of_subset (fun n hn ↦ ?_) hdens_state
  rw [Set.mem_ofPred_eq] at hn ⊢
  rw [constantTerm_mod_prime_eq_dotProduct P Q (le_max_right _ _) n, hn, dotProduct_zero]

/-- Arbitrarily long runs of zeros in `n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)` when
`p ∣ constantTerm (P ^ n₀)`. -/
theorem exists_forall_lt_constantTerm_mod_prime_eq_zero {r p : ℕ} (hp : p.Prime)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) (h : ∃ n₀ : ℕ, (p : ℤ) ∣ constantTerm (P ^ n₀))
    (L : ℕ) :
    ∃ i : ℕ, ∀ j < L, ((constantTerm (P ^ (i + j) * Q) : ℤ) : ZMod p) = 0 :=
  InfiniteWord.exists_forall_lt_eq_of_hasAsymptoticDensity_one
    (hasAsymptoticDensity_one_constantTerm_mod_prime hp P Q h) L

/-- **Repaired non-uniform-recurrence half of Theorem `\ref{zero_density}`**: if
`p ∣ constantTerm (P ^ n₀)` and `((constantTerm (P ^ n₁ * Q) : ℤ) : ZMod p) ≠ 0` for some
`n₁`, then `n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)` is not uniformly recurrent. -/
theorem not_isUniformlyRecurrentOneSided_constantTerm_mod_prime {r p : ℕ} (hp : p.Prime)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) (h : ∃ n₀ : ℕ, (p : ℤ) ∣ constantTerm (P ^ n₀))
    (hne : ∃ n₁ : ℕ, ((constantTerm (P ^ n₁ * Q) : ℤ) : ZMod p) ≠ 0) :
    ¬ InfiniteWord.IsUniformlyRecurrentOneSided
      fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p) :=
  InfiniteWord.not_isUniformlyRecurrentOneSided_of_hasAsymptoticDensity_one
    (hasAsymptoticDensity_one_constantTerm_mod_prime hp P Q h) hne

/-- **Proposition `\ref{v0_appears}`**: over `ZMod p` for prime `p`, there exists a uniform
`t₀ = (s' + (m + 1)) * (p - 2) + (m + 1)` such that whenever `constantTerm (P ^ n) ≠ 0`,
`rzStateVec P m 0` appears in `(rzMorphism P p m).iterWord (rzStateVec P m n) t₀`. -/
theorem exists_v0_mem_iterate_rzMorphism_zmod {r p m : ℕ} (hp : p.Prime)
    {P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)} (hP : laurentDeg P - 1 ≤ m) :
    ∃ t₀ : ℕ, ∀ n : ℕ, constantTerm (P ^ n) ≠ 0 →
      rzStateVec P m 0 ∈ (rzMorphism P p m).iterWord (rzStateVec P m n) t₀ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t₀, ht₀⟩ :=
    exists_v0_mem_iterate_rzMorphism_of_isUnit hp (pow_prime_eq_expandVars_zmod hp P) hP
  exact ⟨t₀, fun n hn ↦ ht₀ n (Ne.isUnit hn)⟩

/-- **Forward direction of Theorem `\ref{main}`**: if `¬ (p : ℤ) ∣ constantTerm (P ^ n)` for all
`n : ℕ`, then `n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)` is linearly recurrent for every
`Q`. -/
theorem isLinearlyRecurrentOneSided_constantTerm_mod_prime_of_forall_not_dvd {r p : ℕ}
    (hp : p.Prime) (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (h : ∀ n : ℕ, ¬ (p : ℤ) ∣ constantTerm (P ^ n)) :
    InfiniteWord.IsLinearlyRecurrentOneSided
      fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod p))
  let m : ℕ := max (laurentDeg P - 1) (laurentDeg Q)
  have hdegP : laurentDeg (Φ P) ≤ laurentDeg P := laurentDeg_map_ringHom_le _ P
  have hP : laurentDeg (Φ P) - 1 ≤ m := by omega
  obtain ⟨t₀, ht₀⟩ := exists_v0_mem_iterate_rzMorphism_zmod hp hP
  have ht₀_all : ∀ n : ℕ,
      rzStateVec (Φ P) m 0 ∈ (rzMorphism (Φ P) p m).iterWord (rzStateVec (Φ P) m n) t₀ :=
    fun n ↦ ht₀ n fun h0 ↦ h n ((dvd_constantTerm_iff_zmod_eq_zero P n).mpr h0)
  have hlr_vec : InfiniteWord.IsLinearlyRecurrentOneSided (rzStateVec (Φ P) m) :=
    isLinearlyRecurrentOneSided_rzStateVec_of_forall_v0_mem hp.two_le
      (pow_prime_eq_expandVars_zmod hp (Φ P)) hP ht₀_all
  have heq : (fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)) =
      fun n ↦ dotProduct (laurentVec m (Φ Q)) (rzStateVec (Φ P) m n) :=
    funext fun n ↦ constantTerm_mod_prime_eq_dotProduct P Q (le_max_right _ _) n
  rw [heq]
  exact hlr_vec.comp (dotProduct (laurentVec m (Φ Q)))

/-- **Unconditional prime-modulus dichotomy (Theorem `\ref{main}`)**: for any `P, Q` and prime
`p`, either `¬ (p : ℤ) ∣ constantTerm (P ^ n)` for all `n < rzCheckBound r (laurentDeg P) p`
and `n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)` is linearly recurrent, or there exists
`n < rzCheckBound r (laurentDeg P) p` with `(p : ℤ) ∣ constantTerm (P ^ n)` and the sequence
vanishes with asymptotic natural density `1`. -/
theorem constantTerm_mod_prime_dichotomy {r p : ℕ} (hp : p.Prime)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    ((∀ n < rzCheckBound r (laurentDeg P) p, ¬ (p : ℤ) ∣ constantTerm (P ^ n)) ∧
      InfiniteWord.IsLinearlyRecurrentOneSided
        fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)) ∨
    ((∃ n < rzCheckBound r (laurentDeg P) p, (p : ℤ) ∣ constantTerm (P ^ n)) ∧
      HasAsymptoticDensity {n | ((constantTerm (P ^ n * Q) : ℤ) : ZMod p) = 0} 1) := by
  by_cases h : ∃ n < rzCheckBound r (laurentDeg P) p, (p : ℤ) ∣ constantTerm (P ^ n)
  · right
    have ⟨n₀, _, hn₀⟩ := h
    exact ⟨h, hasAsymptoticDensity_one_constantTerm_mod_prime hp P Q ⟨n₀, hn₀⟩⟩
  · left
    push Not at h
    refine ⟨h, isLinearlyRecurrentOneSided_constantTerm_mod_prime_of_forall_not_dvd hp P Q ?_⟩
    intro n hdiv
    obtain ⟨n₀, hn₀_lt, hn₀_div⟩ := exists_lt_rzCheckBound_of_dvd_constantTerm hp ⟨n, hdiv⟩
    exact h n₀ hn₀_lt hn₀_div

/-- **Repaired biconditional of Theorem `\ref{main}`**: assuming `n ↦ ((constantTerm (P ^ n * Q)
: ℤ) : ZMod p)` is not identically `0`, it is linearly recurrent if and only if
`∀ n < rzCheckBound r (laurentDeg P) p, ¬ (p : ℤ) ∣ constantTerm (P ^ n)`. -/
theorem isLinearlyRecurrentOneSided_constantTerm_mod_prime_iff {r p : ℕ} (hp : p.Prime)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hne : ∃ n₁ : ℕ, ((constantTerm (P ^ n₁ * Q) : ℤ) : ZMod p) ≠ 0) :
    InfiniteWord.IsLinearlyRecurrentOneSided
        (fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)) ↔
      ∀ n < rzCheckBound r (laurentDeg P) p, ¬ (p : ℤ) ∣ constantTerm (P ^ n) := by
  rcases constantTerm_mod_prime_dichotomy hp P Q with ⟨hno, hlr⟩ | ⟨⟨n₀, hn₀_lt, hn₀⟩, hdens⟩
  · exact ⟨fun _ ↦ hno, fun _ ↦ hlr⟩
  · refine ⟨fun hlr ↦ ?_, fun hall ↦ absurd hn₀ (hall n₀ hn₀_lt)⟩
    exact absurd hlr (InfiniteWord.not_isLinearlyRecurrentOneSided_of_hasAsymptoticDensity_one
      hdens hne)

end MainPrimeDichotomy

section Combinations

/-- **Forward direction of Corollary `\ref{combinations}`**: if `¬ (p : ℤ) ∣ constantTerm (P ^ n)`
for all `n`, then any deterministic sliding-window map
`n ↦ F (fun i ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod p))` is linearly recurrent. -/
theorem isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_of_forall_not_dvd
    {α : Type*} {r p l : ℕ} (hp : p.Prime) (P : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (k : Fin l → ℕ) (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ))
    (F : (Fin l → ZMod p) → α) (h : ∀ n : ℕ, ¬ (p : ℤ) ∣ constantTerm (P ^ n)) :
    InfiniteWord.IsLinearlyRecurrentOneSided
      fun n ↦ F (fun i ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod p))
  let m : ℕ := max (laurentDeg P - 1) (Finset.univ.sup fun i ↦ laurentDeg (Q i))
  have hdegP : laurentDeg (Φ P) ≤ laurentDeg P := laurentDeg_map_ringHom_le _ P
  have hP : laurentDeg (Φ P) - 1 ≤ m := by omega
  have hQ_le : ∀ i : Fin l, laurentDeg (Q i) ≤ m := fun i ↦
    (Finset.le_sup (f := fun i ↦ laurentDeg (Q i)) (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨t₀, ht₀⟩ := exists_v0_mem_iterate_rzMorphism_zmod hp hP
  have ht₀_all : ∀ n : ℕ,
      rzStateVec (Φ P) m 0 ∈ (rzMorphism (Φ P) p m).iterWord (rzStateVec (Φ P) m n) t₀ :=
    fun n ↦ ht₀ n fun h0 ↦ h n ((dvd_constantTerm_iff_zmod_eq_zero P n).mpr h0)
  have hlr_vec : InfiniteWord.IsLinearlyRecurrentOneSided (rzStateVec (Φ P) m) :=
    isLinearlyRecurrentOneSided_rzStateVec_of_forall_v0_mem hp.two_le
      (pow_prime_eq_expandVars_zmod hp (Φ P)) hP ht₀_all
  let F' : (Fin l → (LaurentBoxIdx r m → ZMod p)) → α :=
    fun v ↦ F (fun i ↦ dotProduct (laurentVec m (Φ (Q i))) (v i))
  have heq : (fun n ↦ F (fun i ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod p))) =
      fun n ↦ F' (fun i ↦ rzStateVec (Φ P) m (n + k i)) := by
    funext n
    refine congrArg F (funext fun i ↦ ?_)
    exact constantTerm_mod_prime_eq_dotProduct P (Q i) (hQ_le i) (n + k i)
  rw [heq]
  exact hlr_vec.comp_window k F'

/-- **Density-$1$ half of Corollary `\ref{combinations}`**: if `p ∣ constantTerm (P ^ n₀)` for
some `n₀`, then `n ↦ F (fun i ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod p))` equals
`F 0` with asymptotic natural density `1`. -/
theorem hasAsymptoticDensity_one_window_constantTerm_mod_prime {α : Type*} {r p l : ℕ}
    (hp : p.Prime) (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (k : Fin l → ℕ)
    (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ)) (F : (Fin l → ZMod p) → α)
    (h : ∃ n₀ : ℕ, (p : ℤ) ∣ constantTerm (P ^ n₀)) :
    HasAsymptoticDensity
      {n | F (fun i ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod p)) = F 0} 1 := by
  have hshift : ∀ i : Fin l, HasAsymptoticDensity
      {n | n + k i ∈ {m | ((constantTerm (P ^ m * Q i) : ℤ) : ZMod p) = 0}} 1 :=
    fun i ↦ hasAsymptoticDensity_one_shift
      (hasAsymptoticDensity_one_constantTerm_mod_prime hp P (Q i) h) (k i)
  have hinter := hasAsymptoticDensity_one_iInter_fin hshift
  refine hasAsymptoticDensity_one_of_subset (fun n hn ↦ ?_) hinter
  change F (fun i ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod p)) = F 0
  exact congrArg F (funext hn)

/-- **Repaired biconditional of Corollary `\ref{combinations}`**: assuming the sliding-window
sequence `b` is not identically `F 0`, `b` is linearly recurrent if and only if
`∀ n < rzCheckBound r (laurentDeg P) p, ¬ (p : ℤ) ∣ constantTerm (P ^ n)`. -/
theorem isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_iff {α : Type*} {r p l : ℕ}
    (hp : p.Prime) (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (k : Fin l → ℕ)
    (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ)) (F : (Fin l → ZMod p) → α)
    (hne : ∃ n₁ : ℕ, F (fun i ↦ ((constantTerm (P ^ (n₁ + k i) * Q i) : ℤ) : ZMod p)) ≠ F 0) :
    InfiniteWord.IsLinearlyRecurrentOneSided
        (fun n ↦ F (fun i ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod p))) ↔
      ∀ n < rzCheckBound r (laurentDeg P) p, ¬ (p : ℤ) ∣ constantTerm (P ^ n) := by
  by_cases h : ∃ n₀ < rzCheckBound r (laurentDeg P) p, (p : ℤ) ∣ constantTerm (P ^ n₀)
  · obtain ⟨n₀, hn₀_lt, hn₀⟩ := h
    have hdens := hasAsymptoticDensity_one_window_constantTerm_mod_prime hp P k Q F ⟨n₀, hn₀⟩
    refine ⟨fun hlr ↦ absurd hlr
      (InfiniteWord.not_isLinearlyRecurrentOneSided_of_hasAsymptoticDensity_one hdens hne),
      fun hall ↦ absurd hn₀ (hall n₀ hn₀_lt)⟩
  · push Not at h
    refine ⟨fun _ ↦ h, fun _ ↦
      isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_of_forall_not_dvd hp P k Q F ?_⟩
    intro n hdiv
    obtain ⟨n₀, hn₀_lt, hn₀_div⟩ := exists_lt_rzCheckBound_of_dvd_constantTerm hp ⟨n, hdiv⟩
    exact h n₀ hn₀_lt hn₀_div

/-- Linear-combination specialization of Corollary `\ref{combinations}` (forward direction). -/
theorem isLinearlyRecurrentOneSided_linearCombination_constantTerm_mod_prime_of_forall_not_dvd
    {r p l : ℕ} (hp : p.Prime) (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (k : Fin l → ℕ)
    (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ)) (β : Fin l → ZMod p)
    (h : ∀ n : ℕ, ¬ (p : ℤ) ∣ constantTerm (P ^ n)) :
    InfiniteWord.IsLinearlyRecurrentOneSided
      fun n ↦ ∑ i : Fin l, β i * ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod p) :=
  isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_of_forall_not_dvd hp P k Q
    (fun v ↦ ∑ i : Fin l, β i * v i) h

/-- Linear-combination specialization of Corollary `\ref{combinations}` (density-`1` zero case). -/
theorem hasAsymptoticDensity_one_linearCombination_constantTerm_mod_prime {r p l : ℕ}
    (hp : p.Prime) (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (k : Fin l → ℕ)
    (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ)) (β : Fin l → ZMod p)
    (h : ∃ n₀ : ℕ, (p : ℤ) ∣ constantTerm (P ^ n₀)) :
    HasAsymptoticDensity
      {n | (∑ i : Fin l, β i * ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod p)) = 0} 1 := by
  simpa using hasAsymptoticDensity_one_window_constantTerm_mod_prime hp P k Q
    (fun v ↦ ∑ i : Fin l, β i * v i) h

/-- Linear-combination specialization of Corollary `\ref{combinations}` (repaired biconditional). -/
theorem isLinearlyRecurrentOneSided_linearCombination_constantTerm_mod_prime_iff {r p l : ℕ}
    (hp : p.Prime) (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (k : Fin l → ℕ)
    (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ)) (β : Fin l → ZMod p)
    (hne : ∃ n₁ : ℕ,
      (∑ i : Fin l, β i * ((constantTerm (P ^ (n₁ + k i) * Q i) : ℤ) : ZMod p)) ≠ 0) :
    InfiniteWord.IsLinearlyRecurrentOneSided
        (fun n ↦ ∑ i : Fin l, β i * ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod p)) ↔
      ∀ n < rzCheckBound r (laurentDeg P) p, ¬ (p : ℤ) ∣ constantTerm (P ^ n) := by
  simpa using isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_iff hp P k Q
    (fun v ↦ ∑ i : Fin l, β i * v i) (by simpa using hne)

end Combinations

/-! ### 4. Proposition `\ref{recurrent}`, the Question Witness, and Compiling Erratum Witness -/

section RecurrenceAndWitnesses

/-- **Proposition `\ref{recurrent}`**: if `p` is prime and `¬ (p : ℤ) ∣ constantTerm (P ^ n₀)`
for some `n₀ > 0`, then `n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)` is recurrent. -/
theorem isRecurrentOneSided_constantTerm_mod_prime {r p : ℕ} (hp : p.Prime)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (h : ∃ n₀ : ℕ, 0 < n₀ ∧ ¬ (p : ℤ) ∣ constantTerm (P ^ n₀)) :
    InfiniteWord.IsRecurrentOneSided fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p) := by
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod p))
  let m : ℕ := max (laurentDeg P - 1) (laurentDeg Q)
  have hdegP : laurentDeg (Φ P) ≤ laurentDeg P := laurentDeg_map_ringHom_le _ P
  have hP : laurentDeg (Φ P) - 1 ≤ m := by omega
  obtain ⟨n₀, hn₀_pos, hn₀_ndvd⟩ := h
  obtain ⟨t₀, ht₀⟩ := exists_v0_mem_iterate_rzMorphism_zmod hp hP
  have hct_ne : constantTerm ((Φ P) ^ n₀) ≠ 0 :=
    fun h0 ↦ hn₀_ndvd ((dvd_constantTerm_iff_zmod_eq_zero P n₀).mpr h0)
  have hrec_vec : InfiniteWord.IsRecurrentOneSided (rzStateVec (Φ P) m) :=
    isRecurrentOneSided_rzStateVec_of_v0_mem_pos hp.two_le hn₀_pos
      (pow_prime_eq_expandVars_zmod hp (Φ P)) hP (ht₀ n₀ hct_ne)
  have heq : (fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)) =
      fun n ↦ dotProduct (laurentVec m (Φ Q)) (rzStateVec (Φ P) m n) :=
    funext fun n ↦ constantTerm_mod_prime_eq_dotProduct P Q (le_max_right _ _) n
  rw [heq]
  exact hrec_vec.comp (dotProduct (laurentVec m (Φ Q)))

private lemma support_pow_sub_one_add_neg_one_dvd {p : ℕ} :
    let e₁ : Fin 1 → ℤ := fun _ ↦ (p : ℤ) - 1
    let e₂ : Fin 1 → ℤ := fun _ ↦ -1
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) :=
      AddMonoidAlgebra.single e₁ 1 + AddMonoidAlgebra.single e₂ 1
    ∀ (m : ℕ) (e : Fin 1 → ℤ), (P ^ m).coeff e ≠ 0 → (p : ℤ) ∣ e 0 + (m : ℤ) := by
  intro e₁ e₂ P m
  induction m with
  | zero =>
    intro e he
    rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      at he
    have he0 : e = 0 := by by_contra hne; simp [Ne.symm hne] at he
    simp [he0]
  | succ m ih =>
    intro e he
    rw [pow_succ, AddMonoidAlgebra.coeff_mul, Finsupp.sum] at he
    obtain ⟨a, ha, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finsupp.sum] at ha_ne
    obtain ⟨b, hb, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha_ne
    have hab : a + b = e := by by_contra hne; simp [hne] at hab_ne
    have ha_dvd := ih a (Finsupp.mem_support_iff.mp ha)
    have hb_case : b = e₁ ∨ b = e₂ := by
      rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h2
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h1))
      · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h2))
    have hb_dvd : (p : ℤ) ∣ b 0 + 1 := by
      rcases hb_case with rfl | rfl
      · simp [e₁]
      · simp [e₂]
    rw [← hab, Pi.add_apply, Nat.cast_succ]
    rw [show a 0 + b 0 + ((m : ℤ) + 1) = (a 0 + (m : ℤ)) + (b 0 + 1) by ring]
    exact dvd_add ha_dvd hb_dvd

/-- **Question witness (Section 4)**: for any prime `p` and `P(x) = x ^ (p - 1) + x⁻¹`,
`(p : ℤ) ∣ constantTerm (P ^ n)` for every `n > 0`. -/
theorem question_pow_sub_one_add_neg_one_dvd {p : ℕ} (hp : p.Prime) :
    let e₁ : Fin 1 → ℤ := fun _ ↦ (p : ℤ) - 1
    let e₂ : Fin 1 → ℤ := fun _ ↦ -1
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) :=
      AddMonoidAlgebra.single e₁ 1 + AddMonoidAlgebra.single e₂ 1
    ∀ n : ℕ, 0 < n → (p : ℤ) ∣ constantTerm (P ^ n) := by
  intro e₁ e₂ P n hn
  let Φ := AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (Int.castRingHom (ZMod p))
  have hmod : ∀ m : ℕ, 0 < m → constantTerm ((Φ P) ^ m) = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hdvd : p ∣ m
      · obtain ⟨q, rfl⟩ := hdvd
        have hq_pos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · simp at hm
          · exact hq
        have hq_lt : q < p * q := lt_mul_of_one_lt_left hq_pos hp.one_lt
        have hstep : constantTerm ((Φ P) ^ (p * q)) = constantTerm ((Φ P) ^ q) := by
          have hrz := constantTerm_pow_mul_add_zmod hp (Φ P) (1 : AddMonoidAlgebra (ZMod p) _) q 0
          have hl1 : laurentLambda p (1 : AddMonoidAlgebra (ZMod p) (Fin 1 → ℤ)) = 1 := by
            ext e
            by_cases he : e = 0
            · subst he
              rw [coeff_laurentLambda_of_pos hp.pos]
              have hzero : (fun j : Fin 1 ↦ (p : ℤ) * (0 : Fin 1 → ℤ) j) = 0 := by ext; simp
              rw [hzero]
            · simp only [coeff_laurentLambda, hp.ne_zero, ↓reduceIte, AddMonoidAlgebra.one_def,
                AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
              have hmul_ne : (0 : Fin 1 → ℤ) ≠ fun j ↦ (p : ℤ) * e j := fun h ↦ he (by
                ext j
                have hj := congrFun h j
                simp only [Pi.zero_apply] at hj
                exact (mul_eq_zero.mp hj.symm).resolve_left (Int.natCast_ne_zero.mpr hp.ne_zero))
              simp [hmul_ne, Ne.symm he]
          simp only [add_zero, mul_one, pow_zero, hl1] at hrz
          exact hrz
        rw [hstep]
        exact ih q hq_lt hq_pos
      · have hzero : constantTerm (P ^ m) = 0 := by
          by_contra hne
          have hdvd_m := support_pow_sub_one_add_neg_one_dvd m 0 hne
          rw [Pi.zero_apply, zero_add, Int.natCast_dvd_natCast] at hdvd_m
          exact hdvd hdvd_m
        rw [← map_pow, show Φ = AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ)
          (Int.castRingHom (ZMod p)) from rfl, constantTerm_map_ringHom, hzero, map_zero]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod p) (constantTerm (P ^ n)) = 0
  rw [← constantTerm_map_ringHom, map_pow]
  exact hmod n hn

/-- For any prime `p` and `P(x) = x ^ (p - 1) + x⁻¹`, the sequence
`n ↦ ((constantTerm (P ^ n) : ℤ) : ZMod p)` is `1` at `0` and `0` for `n > 0`, so it is not
recurrent. -/
theorem question_pow_sub_one_add_neg_one_not_recurrent {p : ℕ} (hp : p.Prime) :
    let e₁ : Fin 1 → ℤ := fun _ ↦ (p : ℤ) - 1
    let e₂ : Fin 1 → ℤ := fun _ ↦ -1
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) :=
      AddMonoidAlgebra.single e₁ 1 + AddMonoidAlgebra.single e₂ 1
    ¬ InfiniteWord.IsRecurrentOneSided fun n ↦ ((constantTerm (P ^ n) : ℤ) : ZMod p) := by
  intro e₁ e₂ P hrec
  have : NeZero p := ⟨hp.ne_zero⟩
  let w : ℕ → ZMod p := fun n ↦ ((constantTerm (P ^ n) : ℤ) : ZMod p)
  have hw0 : w 0 = 1 := by simp [w]
  have hw_pos : ∀ n : ℕ, 0 < n → w n = 0 := fun n hn ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (question_pow_sub_one_add_neg_one_dvd hp n hn)
  obtain ⟨j, hj_pos, hj_eq⟩ :=
    InfiniteWord.isRecurrentOneSided_iff_exists_gt.mp hrec [1] ⟨0, by simp⟩
  have h1 : w j = 1 := by
    have hg := congrArg (·[0]?) hj_eq
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
      InfiniteWord.getElem_infSlice, add_zero] at hg
    simp only [List.getElem_singleton, Option.some.injEq] at hg
    exact hg
  have h0 : w j = 0 := hw_pos j hj_pos
  have h10 : (1 : ZMod p) = 0 := h1.symm.trans h0
  exact absurd (ZMod.one_eq_zero_iff.mp h10) hp.ne_one

/-- **Compiling Erratum Witness for §4–§5**: for `P(x) = x + x⁻¹` and `Q(x) = x - x⁻¹`, every
prime `p` divides `constantTerm (P ^ 1) = 0`, yet `constantTerm (P ^ n * Q) = 0` identically for
all `n : ℕ`. Consequently `fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)` is identically `0`
and therefore both uniformly recurrent and linearly recurrent. -/
theorem erratum_symm_antisymm_constTerm_zero (p : ℕ) :
    let e₁ : Fin 1 → ℤ := fun _ ↦ 1
    let e₂ : Fin 1 → ℤ := fun _ ↦ -1
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) :=
      AddMonoidAlgebra.single e₁ 1 + AddMonoidAlgebra.single e₂ 1
    let Q : AddMonoidAlgebra ℤ (Fin 1 → ℤ) :=
      AddMonoidAlgebra.single e₁ 1 - AddMonoidAlgebra.single e₂ 1
    (p : ℤ) ∣ constantTerm (P ^ 1) ∧
    (∀ n : ℕ, constantTerm (P ^ n * Q) = 0) ∧
    InfiniteWord.IsUniformlyRecurrentOneSided
      (fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)) ∧
    InfiniteWord.IsLinearlyRecurrentOneSided
      (fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)) := by
  intro e₁ e₂ P Q
  have hct1 : constantTerm (P ^ 1) = 0 := by
    have hne1 : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h 0
    have hne2 : e₂ ≠ 0 := fun h ↦ by simpa [e₂] using congrFun h 0
    simp [P, hne1, hne2]
  have hct_all : ∀ n : ℕ, constantTerm (P ^ n * Q) = 0 := by
    intro n
    let inv : (Fin 1 → ℤ) →+ (Fin 1 → ℤ) := -AddMonoidHom.id (Fin 1 → ℤ)
    have hinv_inj : Function.Injective inv := neg_injective
    let Φ := AddMonoidAlgebra.mapDomainRingHom ℤ inv
    have he12 : inv e₁ = e₂ := by ext; simp [inv, e₁, e₂]
    have he21 : inv e₂ = e₁ := by ext; simp [inv, e₁, e₂]
    have hΦP : Φ P = P := by
      simp only [Φ, P, map_add, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, he12, he21, add_comm]
    have hΦQ : Φ Q = -Q := by
      simp only [Φ, Q, map_sub, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, he12, he21]
      abel
    have hneg : constantTerm (Φ (P ^ n * Q)) = -constantTerm (P ^ n * Q) := by
      rw [map_mul, map_pow, hΦP, hΦQ, mul_neg, constantTerm_neg]
    have heq : constantTerm (Φ (P ^ n * Q)) = constantTerm (P ^ n * Q) :=
      constantTerm_mapDomain_ringHom hinv_inj (P ^ n * Q)
    linarith
  have hzero_seq : (fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)) = fun _ ↦ 0 := by
    funext n; simp [hct_all n]
  have hlr : InfiniteWord.IsLinearlyRecurrentOneSided
      (fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)) := by
    rw [hzero_seq]
    exact InfiniteWord.isLinearlyRecurrentOneSided_const 0
  exact ⟨by rw [hct1]; exact dvd_zero _, hct_all, hlr.isUniformlyRecurrentOneSided, hlr⟩

end RecurrenceAndWitnesses

end ConstantTermSeq

end Papers.arxiv_2503_21988
