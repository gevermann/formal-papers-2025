module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sekang Kwon, Jeong San Kim, "An
   Initialization-free Quantum Algorithm for General Abelian Hidden Subgroup Problem",
   arXiv:2507.18088, https://arxiv.org/abs/2507.18088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18088.Defs
public import Papers.arxiv_2507_18088.QuantumFourier
public import Papers.arxiv_2507_18088.StandardAHSP
public import Papers.arxiv_2507_18088.InitFreeAHSP
public import Papers.arxiv_2507_18088.QubitCircuits
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Standard and Initialization-Free Quantum Algorithms for Abelian HSP

This module establishes the random subgroup-generation bound, asymptotic query and gate
complexity bounds, the headline results of `arXiv:2507.18088` (Proposition 1 `\label{prop:stan}`
and Theorem 1 `\label{thm:ifqa}`), their generalizations to arbitrary subgroups `H ≤ G`, their
concrete 1- and 2-qubit circuit specializations over finite abelian 2-groups, and non-degenerate
joint non-vacuity witnesses.

## Main definitions

* `ahspRounds`: explicit round count `T(|G|, m) = 3 * Nat.log 2 |G| + 3 * m + 3` guaranteeing
  subgroup-generation failure probability at most `2^{-(m + 1)}`.
* `standardQubitGateBound`, `ifqaQubitGateBound`: explicit `O(log^3 |G|)` gate-count envelopes
  for the standard and initialization-free AHSP qubit circuits.

## Main results

* `prob_not_closure_eq_top_le`, `prob_generate_orthogonalSubgroup_ge`: unconditional
  `O(log |G|)` uniform random generation of any finite abelian group `K` (and of `H⊥`) with
  failure probability at most `2^{-(m + 1)}`.
* `ahspRounds_isBigO_log`, `ifqaQueries_isBigO_log`, `standardQubitGateBound_isBigO_log_cubed`,
  `ifqaQubitGateBound_isBigO_log_cubed`: formal `Asymptotics.IsBigO Filter.atTop` bounds.
* `prop_stan`, `prop_stan_general`, `prop_stan_qubit_circuit`: Proposition 1.
* `thm_ifqa`, `thm_ifqa_general`, `thm_ifqa_qubit_circuit`: Theorem 1.
* `witness_nondegenerate_ahsp`, `witness_nondegenerate_qubit_ahsp`: non-degenerate joint
  non-vacuity witnesses on `ℤ_4 × ℤ_6` and `ℤ_4 × ℤ_4`.

## References

* Sekang Kwon and Jeong San Kim, *An Initialization-free Quantum Algorithm for General Abelian
  Hidden Subgroup Problem*, `arXiv:2507.18088`.
-/

open scoped BigOperators ComplexOrder Kronecker Matrix Finset
open Cslib.Quantum

public section

namespace Papers.arxiv_2507_18088

/-! ### Part 1: Unconditional `O(log |K|)` Random Subgroup Generation -/

/-- Potential `W(L) = 0` if `L = ⊤`, else `|L|⁻¹`, used to prove that `O(log |K|)` independent
uniform samples generate any finite additive group `K` with exponentially small failure error. -/
private noncomputable def subgpPotential {K : Type*} [AddGroup K] [DecidableEq (AddSubgroup K)]
    (L : AddSubgroup K) : ℝ :=
  if L = ⊤ then 0 else (Nat.card L : ℝ)⁻¹

private theorem card_mul_two_le_of_lt {K : Type*} [AddGroup K] [Fintype K]
    {L M : AddSubgroup K} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ M)] (hLM : L < M) :
    2 * Fintype.card L ≤ Fintype.card M := by
  have hdvd : Fintype.card L ∣ Fintype.card M := by
    have h := AddSubgroup.card_dvd_of_le hLM.le
    simpa only [Nat.card_eq_fintype_card] using h
  have hlt : Fintype.card L < Fintype.card M := by
    have hss : (Finset.univ.filter (· ∈ L)) ⊂ (Finset.univ.filter (· ∈ M)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun heq ↦ hLM.ne (by
        ext x
        have := Finset.ext_iff.mp heq x
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hLM.le hx
    simpa only [Fintype.card_subtype] using Finset.card_lt_card hss
  obtain ⟨q, hq⟩ := hdvd
  have hLpos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨⟨0, L.zero_mem⟩⟩
  have hq2 : 2 ≤ q := by
    by_contra hlt2
    have hq1 : q ≤ 1 := by omega
    have : Fintype.card M ≤ Fintype.card L := by
      calc Fintype.card M = Fintype.card L * q := hq
        _ ≤ Fintype.card L * 1 := Nat.mul_le_mul_left _ hq1
        _ = Fintype.card L := mul_one _
    omega
  calc 2 * Fintype.card L = Fintype.card L * 2 := mul_comm _ _
    _ ≤ Fintype.card L * q := Nat.mul_le_mul_left _ hq2
    _ = Fintype.card M := hq.symm

private theorem card_mul_two_le_card_of_ne_top {K : Type*} [AddGroup K] [Fintype K]
    {L : AddSubgroup K} [DecidablePred (· ∈ L)] (hL : L ≠ ⊤) :
    2 * Fintype.card L ≤ Fintype.card K := by
  classical
  have hlt : L < ⊤ := lt_top_iff_ne_top.mpr hL
  have h := card_mul_two_le_of_lt hlt
  have htop : Fintype.card (⊤ : AddSubgroup K) = Fintype.card K := by
    rw [Fintype.card_subtype]
    simp
  rwa [htop] at h

private theorem subgpPotential_step_sum_le {K : Type*} [AddGroup K] [Fintype K]
    [DecidableEq (AddSubgroup K)] (L : AddSubgroup K) :
    ∑ x : K, subgpPotential (L ⊔ AddSubgroup.zmultiples x) ≤
      (3 / 4 : ℝ) * (Fintype.card K : ℝ) * subgpPotential L := by
  classical
  by_cases htop : L = ⊤
  · subst htop
    have h0 : ∀ x : K, subgpPotential (⊤ ⊔ AddSubgroup.zmultiples x) = 0 := fun x ↦ by
      rw [top_sup_eq, subgpPotential, ite_eq_left rfl]
    rw [Finset.sum_congr rfl fun x _ ↦ h0 x, Finset.sum_const_zero, subgpPotential,
      ite_eq_left rfl, mul_zero]
  · have hLpos : (0 : ℝ) < Fintype.card L :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, L.zero_mem⟩⟩)
    have hstep : ∀ x : K,
        subgpPotential (L ⊔ AddSubgroup.zmultiples x) ≤
          if x ∈ L then (Fintype.card L : ℝ)⁻¹ else (1 / 2 : ℝ) * (Fintype.card L : ℝ)⁻¹ := by
      intro x
      by_cases hx : x ∈ L
      · rw [ite_eq_left hx]
        have hsup : L ⊔ AddSubgroup.zmultiples x = L :=
          sup_eq_left.mpr (AddSubgroup.zmultiples_le.mpr hx)
        rw [hsup, subgpPotential, ite_eq_right htop, Nat.card_eq_fintype_card]
      · rw [ite_eq_right hx]
        set M := L ⊔ AddSubgroup.zmultiples x
        have hLM : L < M := lt_of_le_of_ne le_sup_left fun heq ↦
          hx (heq ▸ (le_sup_right : AddSubgroup.zmultiples x ≤ M) (AddSubgroup.mem_zmultiples x))
        have h2L : (2 : ℝ) * (Fintype.card L : ℝ) ≤ (Fintype.card M : ℝ) := by
          exact_mod_cast card_mul_two_le_of_lt hLM
        rw [subgpPotential, Nat.card_eq_fintype_card]
        split_ifs with hMtop
        · positivity
        · have hinv : (Fintype.card M : ℝ)⁻¹ ≤ ((2 : ℝ) * Fintype.card L)⁻¹ :=
            inv_anti₀ (by positivity) h2L
          calc (Fintype.card M : ℝ)⁻¹ ≤ ((2 : ℝ) * Fintype.card L)⁻¹ := hinv
            _ = (1 / 2 : ℝ) * (Fintype.card L : ℝ)⁻¹ := by ring
    have hsum_le :
        (∑ x : K, subgpPotential (L ⊔ AddSubgroup.zmultiples x)) ≤
          ∑ x : K, if x ∈ L then (Fintype.card L : ℝ)⁻¹
            else (1 / 2 : ℝ) * (Fintype.card L : ℝ)⁻¹ :=
      Finset.sum_le_sum fun x _ ↦ hstep x
    have hsum_eval :
        (∑ x : K, if x ∈ L then (Fintype.card L : ℝ)⁻¹
            else (1 / 2 : ℝ) * (Fintype.card L : ℝ)⁻¹) =
          (Fintype.card L : ℝ) * (Fintype.card L : ℝ)⁻¹ +
            ((Fintype.card K : ℝ) - (Fintype.card L : ℝ)) *
              ((1 / 2 : ℝ) * (Fintype.card L : ℝ)⁻¹) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcardL : #(Finset.univ.filter (· ∈ L)) = Fintype.card L := by
        rw [← Fintype.card_subtype]
      have hcard_not : #(Finset.univ.filter (· ∉ L)) = Fintype.card K - Fintype.card L := by
        have hdisj : Disjoint (Finset.univ.filter (· ∈ L)) (Finset.univ.filter (· ∉ L)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion : Finset.univ.filter (· ∈ L) ∪ Finset.univ.filter (· ∉ L) = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro (em (x ∈ L))
        have hadd : #(Finset.univ.filter (· ∈ L)) + #(Finset.univ.filter (· ∉ L)) =
            Fintype.card K := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        rw [hcardL] at hadd
        omega
      have hle : Fintype.card L ≤ Fintype.card K := by
        have := card_mul_two_le_card_of_ne_top htop
        omega
      rw [hcardL, hcard_not, Nat.cast_sub hle]
    have h2K : (2 : ℝ) * (Fintype.card L : ℝ) ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast card_mul_two_le_card_of_ne_top htop
    have hbound :
        (Fintype.card L : ℝ) * (Fintype.card L : ℝ)⁻¹ +
          ((Fintype.card K : ℝ) - (Fintype.card L : ℝ)) *
            ((1 / 2 : ℝ) * (Fintype.card L : ℝ)⁻¹) ≤
        (3 / 4 : ℝ) * (Fintype.card K : ℝ) * (Fintype.card L : ℝ)⁻¹ := by
      have h1 : (Fintype.card L : ℝ) * (Fintype.card L : ℝ)⁻¹ = 1 :=
        mul_inv_cancel₀ hLpos.ne'
      have hdiff :
          (3 / 4 : ℝ) * (Fintype.card K : ℝ) * (Fintype.card L : ℝ)⁻¹ -
            ((Fintype.card L : ℝ) * (Fintype.card L : ℝ)⁻¹ +
              ((Fintype.card K : ℝ) - (Fintype.card L : ℝ)) *
                ((1 / 2 : ℝ) * (Fintype.card L : ℝ)⁻¹)) =
          (1 / 4 : ℝ) * ((Fintype.card K : ℝ) - 2 * (Fintype.card L : ℝ)) *
            (Fintype.card L : ℝ)⁻¹ := by
        field_simp
        ring
      have hnn : 0 ≤ (1 / 4 : ℝ) * ((Fintype.card K : ℝ) - 2 * (Fintype.card L : ℝ)) *
          (Fintype.card L : ℝ)⁻¹ := by
        have : 0 ≤ (Fintype.card K : ℝ) - 2 * (Fintype.card L : ℝ) := by linarith
        positivity
      linarith
    rw [subgpPotential, ite_eq_right htop, Nat.card_eq_fintype_card]
    exact le_trans hsum_le (hsum_eval ▸ hbound)

private theorem sum_subgpPotential_closure_le {K : Type*} [AddGroup K] [Fintype K]
    [DecidableEq (AddSubgroup K)] (T : ℕ) (L₀ : AddSubgroup K) :
    ∑ g : Fin T → K, subgpPotential (L₀ ⊔ AddSubgroup.closure (Set.range g)) ≤
      ((3 / 4 : ℝ) * Fintype.card K) ^ T * subgpPotential L₀ := by
  induction T generalizing L₀ with
  | zero =>
    have huniq : Unique (Fin 0 → K) := inferInstance
    rw [Fintype.sum_unique, pow_zero, one_mul]
    have hempty : Set.range (default : Fin 0 → K) = ∅ := by
      ext x; simp
    rw [hempty, AddSubgroup.closure_empty, sup_bot_eq]
  | succ T ih =>
    let eqv : (K × (Fin T → K)) ≃ (Fin (T + 1) → K) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun g ↦ (g 0, Fin.tail g)
        left_inv := fun ⟨x, g⟩ ↦ by ext <;> simp
        right_inv := fun g ↦ by
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · rfl
          · rfl }
    rw [← Fintype.sum_equiv eqv
      (fun p ↦ subgpPotential (L₀ ⊔ AddSubgroup.closure (Set.range (Fin.cons p.1 p.2))))
      (fun g ↦ subgpPotential (L₀ ⊔ AddSubgroup.closure (Set.range g))) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hrange : ∀ (x : K) (g : Fin T → K),
        L₀ ⊔ AddSubgroup.closure (Set.range (Fin.cons x g)) =
          (L₀ ⊔ AddSubgroup.zmultiples x) ⊔ AddSubgroup.closure (Set.range g) := fun x g ↦ by
      have hset : Set.range (Fin.cons x g) = insert x (Set.range g) := by
        ext y
        simp only [Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨j.succ, rfl⟩
      have hcl : AddSubgroup.closure (insert x (Set.range g)) =
          AddSubgroup.zmultiples x ⊔ AddSubgroup.closure (Set.range g) := by
        refine le_antisymm ?_ ?_
        · rw [AddSubgroup.closure_le]
          rintro y (rfl | hy)
          · exact (le_sup_left : AddSubgroup.zmultiples y ≤ _) (AddSubgroup.mem_zmultiples y)
          · exact (le_sup_right : AddSubgroup.closure (Set.range g) ≤ _)
              (AddSubgroup.subset_closure hy)
        · refine sup_le ?_ ?_
          · rw [AddSubgroup.zmultiples_le]
            exact AddSubgroup.subset_closure (Set.mem_insert x _)
          · exact AddSubgroup.closure_mono (Set.subset_insert x _)
      rw [hset, hcl, sup_assoc]
    have hinner : ∀ x : K,
        (∑ g : Fin T → K,
          subgpPotential (L₀ ⊔ AddSubgroup.closure (Set.range (Fin.cons x g)))) ≤
        ((3 / 4 : ℝ) * Fintype.card K) ^ T * subgpPotential (L₀ ⊔ AddSubgroup.zmultiples x) := by
      intro x
      rw [Finset.sum_congr rfl fun g _ ↦ congrArg subgpPotential (hrange x g)]
      exact ih (L₀ ⊔ AddSubgroup.zmultiples x)
    calc ∑ x : K, ∑ g : Fin T → K,
            subgpPotential (L₀ ⊔ AddSubgroup.closure (Set.range (Fin.cons x g)))
        ≤ ∑ x : K, (((3 / 4 : ℝ) * Fintype.card K) ^ T *
            subgpPotential (L₀ ⊔ AddSubgroup.zmultiples x)) :=
          Finset.sum_le_sum fun x _ ↦ hinner x
      _ = ((3 / 4 : ℝ) * Fintype.card K) ^ T *
            ∑ x : K, subgpPotential (L₀ ⊔ AddSubgroup.zmultiples x) := by
          rw [← Finset.mul_sum]
      _ ≤ ((3 / 4 : ℝ) * Fintype.card K) ^ T *
            ((3 / 4 : ℝ) * (Fintype.card K : ℝ) * subgpPotential L₀) :=
          mul_le_mul_of_nonneg_left (subgpPotential_step_sum_le L₀) (by positivity)
      _ = ((3 / 4 : ℝ) * Fintype.card K) ^ (T + 1) * subgpPotential L₀ := by
          rw [pow_succ]; ring

/-- **Unconditional failure-probability bound for random generation of any finite group `K`**:
choosing `T` elements of `K` uniformly and independently at random, the probability that they fail
to generate `K` is at most `(|K| / 2) * (3 / 4)^T`. -/
theorem prob_not_closure_eq_top_le {K : Type*} [AddGroup K] [Fintype K] (T : ℕ) :
    (Nat.card {g : Fin T → K // AddSubgroup.closure (Set.range g) ≠ ⊤} : ℝ) /
        (Fintype.card K : ℝ) ^ T ≤
      (Fintype.card K : ℝ) / 2 * (3 / 4 : ℝ) ^ T := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hKpos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  by_cases hbot : (⊥ : AddSubgroup K) = ⊤
  · have hzero : #(Finset.univ.filter fun g : Fin T → K ↦
        AddSubgroup.closure (Set.range g) ≠ ⊤) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _
      push Not
      exact eq_top_iff.mpr (hbot ▸ bot_le)
    rw [hzero, Nat.cast_zero, zero_div]
    positivity
  · have hbot_pot : subgpPotential (⊥ : AddSubgroup K) = 1 := by
      rw [subgpPotential, ite_eq_right hbot, Nat.card_eq_fintype_card]
      have hcard1 : Fintype.card (⊥ : AddSubgroup K) = 1 :=
        Fintype.card_eq_one_iff.mpr
          ⟨⟨0, AddSubgroup.zero_mem _⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (AddSubgroup.mem_bot.mp hx)⟩
      rw [hcard1, Nat.cast_one, inv_one]
    have hupper := sum_subgpPotential_closure_le (K := K) T ⊥
    simp only [bot_sup_eq, hbot_pot, mul_one] at hupper
    have hlower :
        (2 / (Fintype.card K : ℝ)) *
          (#(Finset.univ.filter fun g : Fin T → K ↦
              AddSubgroup.closure (Set.range g) ≠ ⊤) : ℝ) ≤
        ∑ g : Fin T → K, subgpPotential (AddSubgroup.closure (Set.range g)) := by
      have hconst :
          (2 / (Fintype.card K : ℝ)) *
            (#(Finset.univ.filter fun g : Fin T → K ↦
                AddSubgroup.closure (Set.range g) ≠ ⊤) : ℝ) =
          ∑ _ ∈ Finset.univ.filter (fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) ≠ ⊤),
            (2 / (Fintype.card K : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hconst]
      have hsub :
          (∑ g ∈ Finset.univ.filter (fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) ≠ ⊤),
            (2 / (Fintype.card K : ℝ))) ≤
          ∑ g ∈ Finset.univ.filter (fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) ≠ ⊤),
            subgpPotential (AddSubgroup.closure (Set.range g)) := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hne : AddSubgroup.closure (Set.range g) ≠ ⊤ := (Finset.mem_filter.mp hg).2
        have h2le : (2 : ℝ) * Fintype.card (AddSubgroup.closure (Set.range g)) ≤
            Fintype.card K := by
          exact_mod_cast card_mul_two_le_card_of_ne_top hne
        have hCpos : (0 : ℝ) < Fintype.card (AddSubgroup.closure (Set.range g)) :=
          Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, (AddSubgroup.closure _).zero_mem⟩⟩)
        rw [subgpPotential, ite_eq_right hne, Nat.card_eq_fintype_card, div_le_iff₀ hKpos]
        calc (2 : ℝ) = (2 * Fintype.card (AddSubgroup.closure (Set.range g))) *
              (Fintype.card (AddSubgroup.closure (Set.range g)) : ℝ)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hCpos.ne', mul_one]
          _ ≤ (Fintype.card K : ℝ) *
              (Fintype.card (AddSubgroup.closure (Set.range g)) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right h2le (by positivity)
          _ = (Fintype.card (AddSubgroup.closure (Set.range g)) : ℝ)⁻¹ * (Fintype.card K : ℝ) :=
              mul_comm _ _
      have hmono :
          (∑ g ∈ Finset.univ.filter (fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) ≠ ⊤),
            subgpPotential (AddSubgroup.closure (Set.range g))) ≤
          ∑ g : Fin T → K, subgpPotential (AddSubgroup.closure (Set.range g)) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun g ↦ ?_
        rw [subgpPotential]
        split_ifs <;> positivity
      exact le_trans hsub hmono
    have hcomb :
        (2 / (Fintype.card K : ℝ)) *
          (#(Finset.univ.filter fun g : Fin T → K ↦
              AddSubgroup.closure (Set.range g) ≠ ⊤) : ℝ) ≤
        ((3 / 4 : ℝ) * Fintype.card K) ^ T :=
      le_trans hlower hupper
    have hpow_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ T := pow_pos hKpos T
    rw [div_le_iff₀ hpow_pos]
    have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ (Fintype.card K : ℝ) / 2 by
      positivity)
    have hsimp_lhs :
        ((Fintype.card K : ℝ) / 2) * ((2 / (Fintype.card K : ℝ)) *
          (#(Finset.univ.filter fun g : Fin T → K ↦
              AddSubgroup.closure (Set.range g) ≠ ⊤) : ℝ)) =
        (#(Finset.univ.filter fun g : Fin T → K ↦
            AddSubgroup.closure (Set.range g) ≠ ⊤) : ℝ) := by
      field_simp
    rw [hsimp_lhs, mul_pow] at hmul
    linarith

/-- Explicit round count `T(|G|, m) = 3 * Nat.log 2 |G| + 3 * m + 3` guaranteeing `O(log |G|)`
query complexity and subgroup-generation failure probability at most `2^{-(m + 1)}`. -/
def ahspRounds (cardG m : ℕ) : ℕ :=
  3 * Nat.log 2 cardG + 3 * m + 3

/-- **High-probability generation of any finite group `K` of order `|K| ≤ cardG`** using
`T = ahspRounds cardG m` independent uniform samples: success probability is at least
`1 - 2^{-(m + 1)}`. -/
theorem prob_closure_eq_top_ge {K : Type*} [AddGroup K] [Fintype K]
    {cardG : ℕ} (hcard : Fintype.card K ≤ cardG) (m : ℕ) :
    1 - (2 : ℝ)⁻¹ ^ (m + 1) ≤
      (Nat.card {g : Fin (ahspRounds cardG m) → K // AddSubgroup.closure (Set.range g) = ⊤} : ℝ) /
        (Fintype.card K : ℝ) ^ (ahspRounds cardG m) := by
  classical
  set T := ahspRounds cardG m
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hKpos_nat : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_pos : 0 < cardG := lt_of_lt_of_le hKpos_nat hcard
  have hKpos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr hKpos_nat
  have hpow_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ T := pow_pos hKpos T
  have hcomp :
      (#(Finset.univ.filter fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) = ⊤) : ℝ) +
        (#(Finset.univ.filter fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) ≠ ⊤) : ℝ) =
      (Fintype.card K : ℝ) ^ T := by
    have hdisj :
        Disjoint
          (Finset.univ.filter fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) = ⊤)
          (Finset.univ.filter fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) ≠ ⊤) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion :
        (Finset.univ.filter fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) = ⊤) ∪
          (Finset.univ.filter fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) ≠ ⊤) =
        Finset.univ := by
      ext g
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    have hnat :
        #(Finset.univ.filter fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) = ⊤) +
          #(Finset.univ.filter fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) ≠ ⊤) =
        Fintype.card K ^ T := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
    exact_mod_cast hnat
  have hprob_sum :
      (#(Finset.univ.filter fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) = ⊤) : ℝ) /
          (Fintype.card K : ℝ) ^ T +
        (#(Finset.univ.filter fun g : Fin T → K ↦ AddSubgroup.closure (Set.range g) ≠ ⊤) : ℝ) /
          (Fintype.card K : ℝ) ^ T = 1 := by
    rw [← add_div, hcomp, div_self hpow_pos.ne']
  have hlt_pow : cardG < 2 ^ (Nat.log 2 cardG + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) cardG
  have hK_le : (Fintype.card K : ℝ) / 2 ≤ (2 : ℝ) ^ (Nat.log 2 cardG) := by
    have h1 : (Fintype.card K : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 cardG + 1) := by
      exact_mod_cast le_trans hcard hlt_pow.le
    rw [pow_succ] at h1
    linarith
  have h34_le : (3 / 4 : ℝ) ^ T ≤ (2 : ℝ)⁻¹ ^ (Nat.log 2 cardG + m + 1) := by
    have hT : T = 3 * (Nat.log 2 cardG + m + 1) := by
      simp only [T, ahspRounds]; omega
    rw [hT, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num : (3 / 4 : ℝ) ^ 3 ≤ (2 : ℝ)⁻¹) _
  have hfail :
      (Fintype.card K : ℝ) / 2 * (3 / 4 : ℝ) ^ T ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
    calc (Fintype.card K : ℝ) / 2 * (3 / 4 : ℝ) ^ T
        ≤ (2 : ℝ) ^ (Nat.log 2 cardG) * (2 : ℝ)⁻¹ ^ (Nat.log 2 cardG + m + 1) :=
          mul_le_mul hK_le h34_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (Nat.log 2 cardG) *
            ((2 : ℝ)⁻¹ ^ (Nat.log 2 cardG) * (2 : ℝ)⁻¹ ^ (m + 1)) := by
          rw [add_assoc, pow_add]
      _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ (Nat.log 2 cardG) * (2 : ℝ)⁻¹ ^ (m + 1) := by
          rw [← mul_assoc, ← mul_pow]
      _ = (2 : ℝ)⁻¹ ^ (m + 1) := by norm_num
  have hbad := prob_not_closure_eq_top_le (K := K) T
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hbad
  linarith

/-- **High-probability generation of `H⊥`** from `T = ahspRounds |G| m` independent uniform
samples in `H⊥`: the fraction of sample tuples generating `H⊥` is at least `1 - 2^{-(m + 1)}`. -/
theorem prob_generate_orthogonalSubgroup_ge {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] (m : ℕ) :
    1 - (2 : ℝ)⁻¹ ^ (m + 1) ≤
      (Nat.card {g : Fin (ahspRounds (Fintype.card (CyclicProd k N)) m) → orthogonalSubgroup N H //
          AddSubgroup.closure (Set.range (Subtype.val ∘ g)) = orthogonalSubgroup N H} : ℝ) /
        (Fintype.card (orthogonalSubgroup N H) : ℝ) ^
          (ahspRounds (Fintype.card (CyclicProd k N)) m) := by
  classical
  have hcard_le : Fintype.card (orthogonalSubgroup N H) ≤ Fintype.card (CyclicProd k N) := by
    have hmul := card_mul_card_orthogonalSubgroup N H
    have hHpos : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩
    calc Fintype.card (orthogonalSubgroup N H)
        = 1 * Fintype.card (orthogonalSubgroup N H) := (one_mul _).symm
      _ ≤ Fintype.card H * Fintype.card (orthogonalSubgroup N H) :=
          Nat.mul_le_mul_right _ hHpos
      _ = Fintype.card (CyclicProd k N) := hmul
  have htop := prob_closure_eq_top_ge (K := orthogonalSubgroup N H) hcard_le m
  have hiff : ∀ g : Fin (ahspRounds (Fintype.card (CyclicProd k N)) m) → orthogonalSubgroup N H,
      AddSubgroup.closure (Set.range (Subtype.val ∘ g)) = orthogonalSubgroup N H ↔
        AddSubgroup.closure (Set.range g) = ⊤ := fun g ↦ by
    constructor
    · intro h
      ext x
      simp only [AddSubgroup.mem_top, iff_true]
      have hx : x.1 ∈ AddSubgroup.closure (Set.range (Subtype.val ∘ g)) := h.symm ▸ x.2
      refine AddSubgroup.closure_induction
        (p := fun y _ ↦ ∀ hy : y ∈ orthogonalSubgroup N H,
          (⟨y, hy⟩ : orthogonalSubgroup N H) ∈ AddSubgroup.closure (Set.range g))
        (fun y hy _ ↦ by
          obtain ⟨i, rfl⟩ := hy
          exact AddSubgroup.subset_closure ⟨i, rfl⟩)
        (fun _ ↦ AddSubgroup.zero_mem _)
        (fun a b ha hb iha ihb _ ↦
          AddSubgroup.add_mem _ (iha (h ▸ ha)) (ihb (h ▸ hb)))
        (fun a ha iha _ ↦
          AddSubgroup.neg_mem _ (iha (h ▸ ha)))
        hx x.2
    · intro h
      refine le_antisymm ?_ ?_
      · rw [AddSubgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact (g i).2
      · intro x hx
        have hmem : (⟨x, hx⟩ : orthogonalSubgroup N H) ∈ AddSubgroup.closure (Set.range g) := by
          rw [h]; trivial
        exact AddSubgroup.closure_induction
          (p := fun y _ ↦ y.1 ∈ AddSubgroup.closure (Set.range (Subtype.val ∘ g)))
          (fun y hy ↦ by
            obtain ⟨i, rfl⟩ := hy
            exact AddSubgroup.subset_closure ⟨i, rfl⟩)
          (AddSubgroup.zero_mem _)
          (fun _ _ _ _ ha hb ↦ AddSubgroup.add_mem _ ha hb)
          (fun _ _ ha ↦ AddSubgroup.neg_mem _ ha)
          hmem
  have hcard_eq :
      Nat.card {g : Fin (ahspRounds (Fintype.card (CyclicProd k N)) m) → orthogonalSubgroup N H //
          AddSubgroup.closure (Set.range (Subtype.val ∘ g)) = orthogonalSubgroup N H} =
      Nat.card {g : Fin (ahspRounds (Fintype.card (CyclicProd k N)) m) → orthogonalSubgroup N H //
          AddSubgroup.closure (Set.range g) = ⊤} :=
    Nat.card_congr (Equiv.subtypeEquivRight hiff)
  rwa [hcard_eq]

/-! ### Part 2: Formal Asymptotic `O(log |G|)` and `O(log^3 |G|)` Complexity Bounds -/

/-- Explicit gate-count envelope `2 * T * (⌊log₂ |G|⌋^2 + ⌊log₂ |G|⌋)` for the standard AHSP
qubit circuit over `T = ahspRounds |G| m` rounds. -/
def standardQubitGateBound (cardG m : ℕ) : ℕ :=
  2 * ahspRounds cardG m * (Nat.log 2 cardG ^ 2 + Nat.log 2 cardG)

/-- Explicit gate-count envelope `T * (6 * ⌊log₂ |G|⌋^2 + 8 * ⌊log₂ |G|⌋)` for the
initialization-free AHSP qubit circuit over `T = ahspRounds |G| m` rounds. -/
def ifqaQubitGateBound (cardG m : ℕ) : ℕ :=
  ahspRounds cardG m * (6 * Nat.log 2 cardG ^ 2 + 8 * Nat.log 2 cardG)

private theorem nat_log2_le_real_log_div {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  rw [inv_mul_eq_div, le_div_iff₀ hlog2_pos]
  exact hlog

/-- For fixed confidence parameter `m`, `ahspRounds |G| m = O(log |G|)`. -/
theorem ahspRounds_isBigO_log (m : ℕ) :
    (fun n : ℕ ↦ (ahspRounds n m : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(3 * (m : ℝ) + 6) * (Real.log 2)⁻¹, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_pos : 0 ≤ Real.log (n : ℝ) := le_trans hlog2_pos.le hlog_ge
  have h1_le : (1 : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (n : ℝ) := by
    rw [inv_mul_eq_div, one_le_div hlog2_pos]
    exact hlog_ge
  have hnat_le : (Nat.log 2 n : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (n : ℝ) :=
    nat_log2_le_real_log_div (by omega)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_pos]
  unfold ahspRounds
  push_cast
  have hmul : (3 * (m : ℝ) + 3) * 1 ≤ (3 * (m : ℝ) + 3) * ((Real.log 2)⁻¹ * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left h1_le (by positivity)
  linarith

/-- For fixed confidence parameter `m`, the initialization-free AHSP query count
`2 * ahspRounds |G| m` is `O(log |G|)`. -/
theorem ifqaQueries_isBigO_log (m : ℕ) :
    (fun n : ℕ ↦ ((2 * ahspRounds n m : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have h := (ahspRounds_isBigO_log m).const_mul_left (2 : ℝ)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-- For fixed confidence parameter `m`, `standardQubitGateBound |G| m = O(log^3 |G|)`. -/
theorem standardQubitGateBound_isBigO_log_cubed (m : ℕ) :
    (fun n : ℕ ↦ (standardQubitGateBound n m : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * (3 * (m : ℝ) + 6) * (Real.log 2)⁻¹ ^ 3,
    Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_pos : 0 ≤ Real.log (n : ℝ) := le_trans hlog2_pos.le hlog_ge
  set L : ℝ := (Real.log 2)⁻¹ * Real.log (n : ℝ)
  have h1_le : (1 : ℝ) ≤ L := by
    dsimp [L]; rw [inv_mul_eq_div, one_le_div hlog2_pos]; exact hlog_ge
  have hL_nn : 0 ≤ L := by linarith
  have hnat_le : (Nat.log 2 n : ℝ) ≤ L := nat_log2_le_real_log_div (by omega)
  have hT_le : (ahspRounds n m : ℝ) ≤ (3 * (m : ℝ) + 6) * L := by
    unfold ahspRounds; push_cast
    have hmul : (3 * (m : ℝ) + 3) * 1 ≤ (3 * (m : ℝ) + 3) * L :=
      mul_le_mul_of_nonneg_left h1_le (by positivity)
    linarith
  have hq_le : ((Nat.log 2 n : ℝ) ^ 2 + (Nat.log 2 n : ℝ)) ≤ 2 * L ^ 2 := by
    have hsq : (Nat.log 2 n : ℝ) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hnat_le 2
    have hlin : (Nat.log 2 n : ℝ) ≤ L ^ 2 := by nlinarith
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hlog_pos 3)]
  unfold standardQubitGateBound
  push_cast
  have hL3 : L ^ 3 = (Real.log 2)⁻¹ ^ 3 * (Real.log (n : ℝ)) ^ 3 := mul_pow _ _ 3
  calc 2 * (ahspRounds n m : ℝ) * ((Nat.log 2 n : ℝ) ^ 2 + (Nat.log 2 n : ℝ))
      ≤ 2 * ((3 * (m : ℝ) + 6) * L) * (2 * L ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hT_le (by norm_num)) hq_le
          (by positivity) (by positivity)
    _ = 4 * (3 * (m : ℝ) + 6) * L ^ 3 := by ring
    _ = 4 * (3 * (m : ℝ) + 6) * (Real.log 2)⁻¹ ^ 3 * (Real.log (n : ℝ)) ^ 3 := by
        rw [hL3]; ring

/-- For fixed confidence parameter `m`, `ifqaQubitGateBound |G| m = O(log^3 |G|)`. -/
theorem ifqaQubitGateBound_isBigO_log_cubed (m : ℕ) :
    (fun n : ℕ ↦ (ifqaQubitGateBound n m : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Asymptotics.isBigO_iff]
  refine ⟨14 * (3 * (m : ℝ) + 6) * (Real.log 2)⁻¹ ^ 3,
    Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_pos : 0 ≤ Real.log (n : ℝ) := le_trans hlog2_pos.le hlog_ge
  set L : ℝ := (Real.log 2)⁻¹ * Real.log (n : ℝ)
  have h1_le : (1 : ℝ) ≤ L := by
    dsimp [L]; rw [inv_mul_eq_div, one_le_div hlog2_pos]; exact hlog_ge
  have hL_nn : 0 ≤ L := by linarith
  have hnat_le : (Nat.log 2 n : ℝ) ≤ L := nat_log2_le_real_log_div (by omega)
  have hT_le : (ahspRounds n m : ℝ) ≤ (3 * (m : ℝ) + 6) * L := by
    unfold ahspRounds; push_cast
    have hmul : (3 * (m : ℝ) + 3) * 1 ≤ (3 * (m : ℝ) + 3) * L :=
      mul_le_mul_of_nonneg_left h1_le (by positivity)
    linarith
  have hq_le : (6 * (Nat.log 2 n : ℝ) ^ 2 + 8 * (Nat.log 2 n : ℝ)) ≤ 14 * L ^ 2 := by
    have hsq : (Nat.log 2 n : ℝ) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hnat_le 2
    have hlin : (Nat.log 2 n : ℝ) ≤ L ^ 2 := by nlinarith
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hlog_pos 3)]
  unfold ifqaQubitGateBound
  push_cast
  have hL3 : L ^ 3 = (Real.log 2)⁻¹ ^ 3 * (Real.log (n : ℝ)) ^ 3 := mul_pow _ _ 3
  calc (ahspRounds n m : ℝ) * (6 * (Nat.log 2 n : ℝ) ^ 2 + 8 * (Nat.log 2 n : ℝ))
      ≤ ((3 * (m : ℝ) + 6) * L) * (14 * L ^ 2) :=
        mul_le_mul hT_le hq_le (by positivity) (by positivity)
    _ = 14 * (3 * (m : ℝ) + 6) * L ^ 3 := by ring
    _ = 14 * (3 * (m : ℝ) + 6) * (Real.log 2)⁻¹ ^ 3 * (Real.log (n : ℝ)) ^ 3 := by
        rw [hL3]; ring

/-! ### Part 3: Proposition 1 (`prop:stan`) — Standard Quantum Algorithm for AHSP -/

/-- **Generalization of Proposition 1 to arbitrary subgroups `H ≤ G`**
without requiring coordinate splitting Eq. `\eqref{decompsH}`:
1. Each round (1 oracle query `abelianAddOracle f`, 2 abelian QFTs `abelianQFT N`) produces an
   exact uniform sample over `H⊥`.
2. Iterating `T = ahspRounds |G| m` rounds (`O(log |G|)` queries) generates `H⊥` with probability
   at least `1 - 2^{-(m + 1)}`.
3. Any generating sample tuple `g` of `H⊥` uniquely determines `H` by the linear system
   `x ∈ H ↔ ∀ i, x · g(i) = 0`.
4. Whenever `H ≠ ⊤`, every post-measurement auxiliary state differs from `|0⟩_B` (up to global
   phase), necessitating auxiliary re-initialization between rounds. -/
theorem prop_stan_general {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (H : AddSubgroup (CyclicProd k N))
    [DecidablePred (· ∈ H)] {f : CyclicProd k N → Y} (hf : HidesAddSubgroup H f) (m : ℕ) :
    let T := ahspRounds (Fintype.card (CyclicProd k N)) m
    ((measure (standardState3 f) (norm_standardState3 f)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFinset
          (Finset.univ.filter (· ∈ orthogonalSubgroup N H))
          (Finset.filter_nonempty_iff.mpr
            ⟨0, Finset.mem_univ _, (orthogonalSubgroup N H).zero_mem⟩)) ∧
    (1 - (2 : ℝ)⁻¹ ^ (m + 1) ≤
        (Nat.card {g : Fin T → orthogonalSubgroup N H //
            AddSubgroup.closure (Set.range (Subtype.val ∘ g)) = orthogonalSubgroup N H} : ℝ) /
          (Fintype.card (orthogonalSubgroup N H) : ℝ) ^ T) ∧
    (∀ g : Fin T → orthogonalSubgroup N H,
        AddSubgroup.closure (Set.range (Subtype.val ∘ g)) = orthogonalSubgroup N H →
          ∀ x : CyclicProd k N, x ∈ H ↔ ∀ i : Fin T, genInnerProd N x (g i).1 = 0) ∧
    (H ≠ ⊤ → ∀ t ∈ orthogonalSubgroup N H, ∀ c : ℂ,
        postMeasure t (standardState3 f) ≠ c • ket (0 : Y)) := by
  refine ⟨standardMeasure_eq_uniform H hf, prob_generate_orthogonalSubgroup_ge N H m,
    fun g hgen x ↦ ?_, fun hproper t ht c ↦
      standardPostMeasure_ne_smul_ket_zero H hf hproper ht c⟩
  rw [mem_iff_forall_genInnerProd_eq_zero_of_closure_eq N H _ hgen x]
  constructor
  · intro hx i
    exact hx (g i).1 ⟨i, rfl⟩
  · rintro hx _ ⟨i, rfl⟩
    exact hx i

/-- **Proposition 1 (`\label{prop:stan}` of `arXiv:2507.18088`)**:
for `G = ⨁_{j=1}^k ℤ_{N_j}` (Eq. `\eqref{decompsG}`) and `H = ⨁_{j=1}^k ⟨h_j⟩` with
`h_j ∣ N_j` (Eq. `\eqref{decompsH}`), adopting the quantum oracle `U_f`, the standard AHSP
algorithm yields exact uniform samples from `H⊥`, generates `H⊥` in `T = ahspRounds |G| m`
queries (`O(log |G|)`) with probability at least `1 - 2^{-(m + 1)}`, and classically recovers
both `H` and its exact coordinate generators `h`. -/
theorem prop_stan {k : ℕ} {N h : Fin k → ℕ} [∀ j, NeZero (N j)] (hh : ∀ j, h j ∣ N j)
    {Y : Type*} [AddGroup Y] [Fintype Y] [DecidableEq Y]
    {f : CyclicProd k N → Y} (hf : HidesAddSubgroup (coordSubgroup N h) f) (m : ℕ) :
    let T := ahspRounds (Fintype.card (CyclicProd k N)) m
    ((measure (standardState3 f) (norm_standardState3 f)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFinset
          (Finset.univ.filter (· ∈ orthogonalSubgroup N (coordSubgroup N h)))
          (Finset.filter_nonempty_iff.mpr
            ⟨0, Finset.mem_univ _, (orthogonalSubgroup N (coordSubgroup N h)).zero_mem⟩)) ∧
    (1 - (2 : ℝ)⁻¹ ^ (m + 1) ≤
        (Nat.card {g : Fin T → orthogonalSubgroup N (coordSubgroup N h) //
            AddSubgroup.closure (Set.range (Subtype.val ∘ g)) =
              orthogonalSubgroup N (coordSubgroup N h)} : ℝ) /
          (Fintype.card (orthogonalSubgroup N (coordSubgroup N h)) : ℝ) ^ T) ∧
    (∀ g : Fin T → orthogonalSubgroup N (coordSubgroup N h),
        AddSubgroup.closure (Set.range (Subtype.val ∘ g)) =
          orthogonalSubgroup N (coordSubgroup N h) →
          (∀ x : CyclicProd k N, x ∈ coordSubgroup N h ↔
              ∀ i : Fin T, genInnerProd N x (g i).1 = 0) ∧
          recoverCoordGenerators N (List.ofFn (Subtype.val ∘ g)) = h) := by
  have hgen := prop_stan_general (coordSubgroup N h) hf m
  refine ⟨hgen.1, hgen.2.1, fun g hg ↦ ⟨hgen.2.2.1 g hg, ?_⟩⟩
  funext j
  apply recoverCoordGenerators_eq N h hh (List.ofFn (Subtype.val ∘ g))
  have hset : {s | s ∈ List.ofFn (Subtype.val ∘ g)} = Set.range (Subtype.val ∘ g) := by
    ext s
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]
  rw [hset]
  exact hg

/-- **Concrete 1- and 2-qubit gate-complexity theorem for Proposition 1** over any finite abelian
2-group `G = ⨁_{j=1}^k ℤ_{2^{ns j}}`: the QFT circuit `abelianQftCircuit ns` uses only 1- and
2-qubit gates, implements `abelianQFT` with zero error, and executing 2 QFTs per round across
`T = ahspRounds |G| m` rounds uses at most `standardQubitGateBound |G| m` (`O(log^3 |G|)`)
elementary gates. -/
theorem prop_stan_qubit_circuit {k : ℕ} (ns : Fin k → ℕ)
    {Y : Type*} [AddGroup Y] [Fintype Y] [DecidableEq Y]
    (H : AddSubgroup (CyclicProd k (fun j ↦ 2 ^ ns j))) [DecidablePred (· ∈ H)]
    {f : CyclicProd k (fun j ↦ 2 ^ ns j) → Y} (hf : HidesAddSubgroup H f) (m : ℕ) :
    let N : Fin k → ℕ := fun j ↦ 2 ^ ns j
    let T := ahspRounds (Fintype.card (CyclicProd k N)) m
    (∀ y x, ((abelianQftCircuit ns).matrix : Matrix _ _ ℂ) y x =
        (abelianQFT N : Matrix _ _ ℂ) (multiBitEquiv ns y) (multiBitEquiv ns x)) ∧
    (∀ g ∈ abelianQftCircuit ns, g.arity ≤ 2) ∧
    (2 * T * (abelianQftCircuit ns).length ≤
        standardQubitGateBound (Fintype.card (CyclicProd k N)) m) ∧
    ((measure (standardState3 f) (norm_standardState3 f)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFinset
          (Finset.univ.filter (· ∈ orthogonalSubgroup N H))
          (Finset.filter_nonempty_iff.mpr
            ⟨0, Finset.mem_univ _, (orthogonalSubgroup N H).zero_mem⟩)) ∧
    (1 - (2 : ℝ)⁻¹ ^ (m + 1) ≤
        (Nat.card {g : Fin T → orthogonalSubgroup N H //
            AddSubgroup.closure (Set.range (Subtype.val ∘ g)) = orthogonalSubgroup N H} : ℝ) /
          (Fintype.card (orthogonalSubgroup N H) : ℝ) ^ T) := by
  have hgen := prop_stan_general H hf m
  refine ⟨abelianQftCircuit_matrix_eq ns, abelianQftCircuit_arity_le_two ns, ?_, hgen.1, hgen.2.1⟩
  unfold standardQubitGateBound
  exact Nat.mul_le_mul_left _ (abelianQftCircuit_length_le ns)

/-! ### Part 4: Theorem 1 (`thm:ifqa`) — Initialization-Free Quantum Algorithm for AHSP -/

/-- **Generalization of Theorem 1 to arbitrary subgroups `H ≤ G`**
without requiring coordinate splitting Eq. `\eqref{decompsH}`:
for any surjective separating function `f : G → Y` hiding `H ≤ G` and ANY unknown mixed state
`ρ_B` on auxiliary register `B`:
1. `|Y| ≤ |G|` and `|H| * |Y| = |G|`.
2. `Λ(|0⟩⟨0|_A ⊗ ρ_B) = ρ_{H⊥} ⊗ ρ_B` (exact decoupling and restoration of `ρ_B`).
3. Measuring register `A` yields the exact same probability distribution (`|H|/|G|` on `H⊥`, `0`
   outside) as the standard AHSP algorithm (Eq. `\eqref{ifqa:mixed_prob}`).
4. Across all `T = ahspRounds |G| m₀` rounds (using `2 * T = O(log |G|)` oracle queries), the
   auxiliary register `B` remains identically `ρ_B` without re-initialization.
5. Every `S_z` factors as `F_Y^2 D_z` (using 2 QFTs and 1 diagonal phase layer on `Y`).
6. The `T` independent uniform samples from `H⊥` generate `H⊥` with probability at least
   `1 - 2^{-(m₀ + 1)}`, uniquely recovering `H`. -/
theorem thm_ifqa_general {k m_Y : ℕ} {N : Fin k → ℕ} {M_Y : Fin m_Y → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)]
    {f : CyclicProd k N → CyclicProd m_Y M_Y} (hf : HidesAddSubgroup H f)
    (hsurj : Function.Surjective f)
    {ρ_B : Matrix (CyclicProd m_Y M_Y) (CyclicProd m_Y M_Y) ℂ} (hρ : IsDensityMatrix ρ_B)
    (m₀ : ℕ) :
    let T := ahspRounds (Fintype.card (CyclicProd k N)) m₀
    (Fintype.card (CyclicProd m_Y M_Y) ≤ Fintype.card (CyclicProd k N) ∧
      Fintype.card H * Fintype.card (CyclicProd m_Y M_Y) = Fintype.card (CyclicProd k N)) ∧
    (ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B) =
        uniformOrthogonalDensity N H ⊗ₖ ρ_B ∧
      partialTraceLeft (ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B)) = ρ_B) ∧
    (∀ τ : CyclicProd k N,
      ((pureState (ket τ) ⊗ₖ (1 : Matrix (CyclicProd m_Y M_Y) (CyclicProd m_Y M_Y) ℂ)) *
          ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B)).trace =
        ((‖condState τ (standardState3 f)‖ ^ 2 : ℝ) : ℂ)) ∧
    (ifqaIterAuxState f T ρ_B = ρ_B) ∧
    (∀ z : CyclicProd m_Y M_Y,
      unitaryS M_Y z = abelianQFT M_Y * abelianQFT M_Y * phaseDiag M_Y z) ∧
    (1 - (2 : ℝ)⁻¹ ^ (m₀ + 1) ≤
      (Nat.card {g : Fin T → orthogonalSubgroup N H //
          AddSubgroup.closure (Set.range (Subtype.val ∘ g)) = orthogonalSubgroup N H} : ℝ) /
        (Fintype.card (orthogonalSubgroup N H) : ℝ) ^ T) ∧
    (∀ g : Fin T → orthogonalSubgroup N H,
      AddSubgroup.closure (Set.range (Subtype.val ∘ g)) = orthogonalSubgroup N H →
        ∀ x : CyclicProd k N, x ∈ H ↔ ∀ i : Fin T, genInnerProd N x (g i).1 = 0) := by
  refine ⟨⟨hf.card_le hsurj, hf.card_mul_card_eq hsurj⟩,
    ⟨ifqaChannel_init_eq_uniform_kron H hf ρ_B, partialTraceLeft_ifqaChannel_init H hf ρ_B⟩,
    fun τ ↦ ?_, ifqaChannel_iter_restores_aux H hf _ ρ_B,
    fun z ↦ unitaryS_eq_qft_sq_mul_phaseDiag M_Y z,
    prob_generate_orthogonalSubgroup_ge N H m₀, fun g hgen x ↦ ?_⟩
  · rw [ifqaChannel_mixed_prob H hf hρ τ, standardMeasureProb_eq H hf τ]
    split_ifs <;> push_cast <;> rfl
  · rw [mem_iff_forall_genInnerProd_eq_zero_of_closure_eq N H _ hgen x]
    constructor
    · intro hx i
      exact hx (g i).1 ⟨i, rfl⟩
    · rintro hx _ ⟨i, rfl⟩
      exact hx i

/-- **Theorem 1 (`\label{thm:ifqa}` of `arXiv:2507.18088`)**:
for `G = ⨁_{j=1}^k ℤ_{N_j}` (Eq. `\eqref{decompsG}`), `H = ⨁_{j=1}^k ⟨h_j⟩` with
`h_j ∣ N_j` (Eq. `\eqref{decompsH}`), any surjective separating function `f : G → Y` onto a
finite abelian group `Y = ⨁ ℤ_{M_{Y,j}}`, and ANY unknown mixed state `ρ_B` on register `B`:
the initialization-free AHSP algorithm decouples and restores `ρ_B` identically across all
`T = ahspRounds |G| m₀` rounds (`2 * T = O(log |G|)` oracle queries), reproduces the exact
standard AHSP measurement distribution `|H|/|G|` on `H⊥`, factors `S_z = F_Y^2 D_z` with
`|Y| ≤ |G|`, generates `H⊥` with probability at least `1 - 2^{-(m₀ + 1)}`, and recovers both
`H` and its exact coordinate generators `h`. -/
theorem thm_ifqa {k m_Y : ℕ} {N h : Fin k → ℕ} {M_Y : Fin m_Y → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)] (hh : ∀ j, h j ∣ N j)
    {f : CyclicProd k N → CyclicProd m_Y M_Y} (hf : HidesAddSubgroup (coordSubgroup N h) f)
    (hsurj : Function.Surjective f)
    {ρ_B : Matrix (CyclicProd m_Y M_Y) (CyclicProd m_Y M_Y) ℂ} (hρ : IsDensityMatrix ρ_B)
    (m₀ : ℕ) :
    let T := ahspRounds (Fintype.card (CyclicProd k N)) m₀
    (Fintype.card (CyclicProd m_Y M_Y) ≤ Fintype.card (CyclicProd k N) ∧
      Fintype.card (coordSubgroup N h) * Fintype.card (CyclicProd m_Y M_Y) =
        Fintype.card (CyclicProd k N)) ∧
    (ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B) =
        uniformOrthogonalDensity N (coordSubgroup N h) ⊗ₖ ρ_B ∧
      partialTraceLeft (ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B)) = ρ_B) ∧
    (∀ τ : CyclicProd k N,
      ((pureState (ket τ) ⊗ₖ (1 : Matrix (CyclicProd m_Y M_Y) (CyclicProd m_Y M_Y) ℂ)) *
          ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B)).trace =
        ((‖condState τ (standardState3 f)‖ ^ 2 : ℝ) : ℂ)) ∧
    (ifqaIterAuxState f T ρ_B = ρ_B) ∧
    (∀ z : CyclicProd m_Y M_Y,
      unitaryS M_Y z = abelianQFT M_Y * abelianQFT M_Y * phaseDiag M_Y z) ∧
    (1 - (2 : ℝ)⁻¹ ^ (m₀ + 1) ≤
      (Nat.card {g : Fin T → orthogonalSubgroup N (coordSubgroup N h) //
          AddSubgroup.closure (Set.range (Subtype.val ∘ g)) =
            orthogonalSubgroup N (coordSubgroup N h)} : ℝ) /
        (Fintype.card (orthogonalSubgroup N (coordSubgroup N h)) : ℝ) ^ T) ∧
    (∀ g : Fin T → orthogonalSubgroup N (coordSubgroup N h),
      AddSubgroup.closure (Set.range (Subtype.val ∘ g)) =
        orthogonalSubgroup N (coordSubgroup N h) →
        (∀ x : CyclicProd k N, x ∈ coordSubgroup N h ↔
            ∀ i : Fin T, genInnerProd N x (g i).1 = 0) ∧
        recoverCoordGenerators N (List.ofFn (Subtype.val ∘ g)) = h) := by
  have hgen := thm_ifqa_general (coordSubgroup N h) hf hsurj hρ m₀
  refine ⟨hgen.1, hgen.2.1, hgen.2.2.1, hgen.2.2.2.1, hgen.2.2.2.2.1, hgen.2.2.2.2.2.1,
    fun g hg ↦ ⟨hgen.2.2.2.2.2.2 g hg, ?_⟩⟩
  funext j
  apply recoverCoordGenerators_eq N h hh (List.ofFn (Subtype.val ∘ g))
  have hset : {s | s ∈ List.ofFn (Subtype.val ∘ g)} = Set.range (Subtype.val ∘ g) := by
    ext s
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]
  rw [hset]
  exact hg

/-- **Concrete 1- and 2-qubit gate-complexity theorem for Theorem 1**
over finite abelian 2-groups `G = ⨁ ℤ_{2^{ns j}}` and `Y = ⨁ ℤ_{2^{ms j}}`:
both `abelianQftCircuit ns` and `abelianUnitarySCircuit ms z` consist solely of 1- and 2-qubit
gates, implement `abelianQFT` and `unitaryS` with zero error, and executing 2 QFTs on `A` plus
2 applications of `S_z` on `B` per round across `T = ahspRounds |G| m₀` rounds uses at most
`ifqaQubitGateBound |G| m₀` (`O(log^3 |G|)`) elementary gates alongside `2 * T` (`O(log |G|)`)
oracle queries while keeping any unknown mixed auxiliary state `ρ_B` identically restored. -/
theorem thm_ifqa_qubit_circuit {k m_Y : ℕ} (ns : Fin k → ℕ) (ms : Fin m_Y → ℕ)
    (H : AddSubgroup (CyclicProd k (fun j ↦ 2 ^ ns j))) [DecidablePred (· ∈ H)]
    {f : CyclicProd k (fun j ↦ 2 ^ ns j) → CyclicProd m_Y (fun j ↦ 2 ^ ms j)}
    (hf : HidesAddSubgroup H f) (hsurj : Function.Surjective f)
    {ρ_B : Matrix (CyclicProd m_Y (fun j ↦ 2 ^ ms j)) (CyclicProd m_Y (fun j ↦ 2 ^ ms j)) ℂ}
    (hρ : IsDensityMatrix ρ_B) (m₀ : ℕ) :
    let N : Fin k → ℕ := fun j ↦ 2 ^ ns j
    let M_Y : Fin m_Y → ℕ := fun j ↦ 2 ^ ms j
    let T := ahspRounds (Fintype.card (CyclicProd k N)) m₀
    (∀ y x, ((abelianQftCircuit ns).matrix : Matrix _ _ ℂ) y x =
        (abelianQFT N : Matrix _ _ ℂ) (multiBitEquiv ns y) (multiBitEquiv ns x)) ∧
    (∀ g ∈ abelianQftCircuit ns, g.arity ≤ 2) ∧
    (∀ z y' y, ((abelianUnitarySCircuit ms z).matrix : Matrix _ _ ℂ) y' y =
        (unitaryS M_Y z : Matrix _ _ ℂ) (multiBitEquiv ms y') (multiBitEquiv ms y)) ∧
    (∀ z, ∀ g ∈ abelianUnitarySCircuit ms z, g.arity ≤ 2) ∧
    (∀ z : CyclicProd m_Y M_Y,
        T * (2 * (abelianQftCircuit ns).length + 2 * (abelianUnitarySCircuit ms z).length) ≤
          ifqaQubitGateBound (Fintype.card (CyclicProd k N)) m₀) ∧
    (ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B) =
        uniformOrthogonalDensity N H ⊗ₖ ρ_B ∧
      ifqaIterAuxState f T ρ_B = ρ_B) ∧
    (∀ τ : CyclicProd k N,
      ((pureState (ket τ) ⊗ₖ (1 : Matrix (CyclicProd m_Y M_Y) (CyclicProd m_Y M_Y) ℂ)) *
          ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B)).trace =
        ((‖condState τ (standardState3 f)‖ ^ 2 : ℝ) : ℂ)) ∧
    (1 - (2 : ℝ)⁻¹ ^ (m₀ + 1) ≤
      (Nat.card {g : Fin T → orthogonalSubgroup N H //
          AddSubgroup.closure (Set.range (Subtype.val ∘ g)) = orthogonalSubgroup N H} : ℝ) /
        (Fintype.card (orthogonalSubgroup N H) : ℝ) ^ T) := by
  have hgen := thm_ifqa_general H hf hsurj hρ m₀
  refine ⟨abelianQftCircuit_matrix_eq ns, abelianQftCircuit_arity_le_two ns,
    abelianUnitarySCircuit_matrix_eq ms, abelianUnitarySCircuit_arity_le_two ms,
    fun z ↦ ?_, ⟨hgen.2.1.1, hgen.2.2.2.1⟩, hgen.2.2.1, hgen.2.2.2.2.2.1⟩
  unfold ifqaQubitGateBound
  refine Nat.mul_le_mul_left _ ?_
  have hlog_le :
      Nat.log 2 (Fintype.card (CyclicProd m_Y (fun j ↦ 2 ^ ms j))) ≤
        Nat.log 2 (Fintype.card (CyclicProd k (fun j ↦ 2 ^ ns j))) :=
    Nat.log_mono_right hgen.1.1
  have hq := abelianQftCircuit_length_le ns
  have hs := abelianUnitarySCircuit_length_le ms z
  have hsq_le :
      Nat.log 2 (Fintype.card (CyclicProd m_Y (fun j ↦ 2 ^ ms j))) ^ 2 ≤
        Nat.log 2 (Fintype.card (CyclicProd k (fun j ↦ 2 ^ ns j))) ^ 2 :=
    Nat.pow_le_pow_left hlog_le 2
  omega

/-! ### Part 5: Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Helper constructor for a genuinely mixed (non-pure, non-maximally-mixed) diagonal density
matrix `diag(1/3, 2/3, 0, ...)` on any finite type with two distinct elements `a ≠ b`. -/
private noncomputable def twoPointMixedDensity {α : Type*} [DecidableEq α]
    (a b : α) : Matrix α α ℂ :=
  Matrix.diagonal fun y ↦ if y = a then (1 / 3 : ℂ) else if y = b then (2 / 3 : ℂ) else 0

private theorem isDensityMatrix_twoPointMixedDensity {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) :
    IsDensityMatrix (twoPointMixedDensity a b) := by
  refine ⟨?_, ?_⟩
  · rw [twoPointMixedDensity, Matrix.posSemidef_diagonal_iff]
    intro y
    split_ifs
    · rw [Complex.le_def]; constructor <;> norm_num
    · rw [Complex.le_def]; constructor <;> norm_num
    · exact le_refl 0
  · rw [twoPointMixedDensity, Matrix.trace_diagonal]
    have hsum :
        (∑ y : α, (if y = a then (1 / 3 : ℂ) else if y = b then (2 / 3 : ℂ) else 0)) =
          (1 / 3 : ℂ) + (2 / 3 : ℂ) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset α))]
      · rw [Finset.sum_pair hab, ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_left rfl]
      · intro y _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        rw [ite_eq_right hy.1, ite_eq_right hy.2]
    rw [hsum]
    norm_num

private theorem twoPointMixedDensity_not_pure {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (_ : a ≠ b) :
    twoPointMixedDensity a b * twoPointMixedDensity a b ≠ twoPointMixedDensity a b := by
  intro heq
  have h0 := congrArg (fun M : Matrix α α ℂ ↦ M a a) heq
  simp only [twoPointMixedDensity, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    ite_true] at h0
  norm_num at h0

/-- **Joint non-vacuity witness for `thm_ifqa` and `prop_stan`** on the non-2-group instance
`G = ℤ_4 × ℤ_6` (order `24`), proper nontrivial hidden subgroup `H = ⟨2⟩ × ⟨3⟩` (order `4`),
target `Y = ℤ_2 × ℤ_3` (order `6`), surjective separating projection `f : G → Y`, and a genuinely
mixed (non-pure) density matrix `ρ_B = diag(1/3, 2/3, 0, ...)` on `Y`. -/
theorem witness_nondegenerate_ahsp :
    ∃ (N h M_Y : Fin 2 → ℕ) (_ : ∀ j, NeZero (N j)) (_ : ∀ j, NeZero (M_Y j))
      (f : CyclicProd 2 N → CyclicProd 2 M_Y)
      (ρ_B : Matrix (CyclicProd 2 M_Y) (CyclicProd 2 M_Y) ℂ),
      Fintype.card (CyclicProd 2 N) = 24 ∧
      (∀ j, h j ∣ N j) ∧
      coordSubgroup N h ≠ ⊥ ∧
      coordSubgroup N h ≠ ⊤ ∧
      HidesAddSubgroup (coordSubgroup N h) f ∧
      Function.Surjective f ∧
      IsDensityMatrix ρ_B ∧
      ρ_B * ρ_B ≠ ρ_B := by
  let N : Fin 2 → ℕ := ![4, 6]
  let h : Fin 2 → ℕ := ![2, 3]
  have hN : ∀ j : Fin 2, NeZero (N j) := fun j ↦ by fin_cases j <;> exact ⟨by decide⟩
  have hh_nz : ∀ j : Fin 2, NeZero (h j) := fun j ↦ by fin_cases j <;> exact ⟨by decide⟩
  have hh_dvd : ∀ j : Fin 2, h j ∣ N j := fun j ↦ by fin_cases j <;> decide
  let f : CyclicProd 2 N → CyclicProd 2 h := fun x j ↦ ((x j).val : ZMod (h j))
  have hab : (0 : CyclicProd 2 h) ≠ (fun _ ↦ (1 : ZMod _)) := by
    intro heq
    have h0 : (0 : ZMod 2) = 1 := congrFun heq 0
    exact (by decide : (0 : ZMod 2) ≠ 1) h0
  refine ⟨N, h, h, hN, hh_nz, f, twoPointMixedDensity 0 (fun _ ↦ 1), ?_, hh_dvd, ?_, ?_, ?_, ?_,
    isDensityMatrix_twoPointMixedDensity hab, twoPointMixedDensity_not_pure hab⟩
  · rw [card_cyclicProd, Fin.prod_univ_two]
    rfl
  · intro hbot
    have hmem : (fun j : Fin 2 ↦ (h j : ZMod (N j))) ∈ coordSubgroup N h := by
      rw [mem_coordSubgroup_iff_dvd_val N h hh_dvd]
      intro j
      fin_cases j <;> decide
    rw [hbot, AddSubgroup.mem_bot] at hmem
    have h0 : (2 : ZMod 4) = 0 := congrFun hmem 0
    exact (by decide : (2 : ZMod 4) ≠ 0) h0
  · intro htop
    have hmem : (fun j : Fin 2 ↦ (1 : ZMod (N j))) ∈ coordSubgroup N h := htop ▸ trivial
    have h0 := (mem_coordSubgroup_iff_dvd_val N h hh_dvd _).mp hmem 0
    exact (by decide : ¬ (2 ∣ (1 : ZMod 4).val)) h0
  · rw [hidesAddSubgroup_iff_sub_mem]
    intro x y
    rw [mem_coordSubgroup_iff_dvd_val N h hh_dvd]
    constructor
    · intro hfx j
      have hfj : ((x j).val : ZMod (h j)) = ((y j).val : ZMod (h j)) := congrFun hfx j
      have hhom := ZMod.castHom (hh_dvd j) (ZMod (h j))
      have hzero : hhom (x j - y j) = 0 := by
        rw [map_sub, ← ZMod.natCast_zmod_val (x j), ← ZMod.natCast_zmod_val (y j),
          map_natCast, map_natCast, sub_eq_zero]
        exact hfj
      rw [← ZMod.natCast_zmod_val (x j - y j), map_natCast, ZMod.natCast_eq_zero_iff] at hzero
      exact hzero
    · intro hxy
      funext j
      have hcast : (((x j - y j).val : ℕ) : ZMod (h j)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (hxy j)
      have hval_sub : (((x j).val : ZMod (h j)) - ((y j).val : ZMod (h j))) =
          (((x j - y j).val : ℕ) : ZMod (h j)) := by
        have hhom := ZMod.castHom (hh_dvd j) (ZMod (h j))
        have hx' : hhom (x j) = ((x j).val : ZMod (h j)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (x j)]
          rw [map_natCast]
        have hy' : hhom (y j) = ((y j).val : ZMod (h j)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (y j)]
          rw [map_natCast]
        have hxy' : hhom (x j - y j) = (((x j - y j).val : ℕ) : ZMod (h j)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (x j - y j)]
          rw [map_natCast]
        rw [← hx', ← hy', ← map_sub, hxy']
      exact sub_eq_zero.mp (hval_sub.trans hcast)
  · intro y
    refine ⟨fun j ↦ ((y j).val : ZMod (N j)), ?_⟩
    funext j
    have hlt : (y j).val < N j :=
      lt_of_lt_of_le (ZMod.val_lt (y j)) (Nat.le_of_dvd (NeZero.pos (N j)) (hh_dvd j))
    dsimp [f]
    rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]

/-- **Joint non-vacuity witness for `thm_ifqa_qubit_circuit` and `prop_stan_qubit_circuit`**
on the 4-qubit abelian 2-group `G = ℤ_4 × ℤ_4` (`ns = ![2, 2]`, order `16`), proper nontrivial
subgroup `H = ⟨2⟩ × ⟨2⟩` (order `4`), 2-qubit target `Y = ℤ_2 × ℤ_2` (`ms = ![1, 1]`, order `4`),
surjective separating projection `f : G → Y`, and a genuinely mixed density matrix `ρ_B`. -/
theorem witness_nondegenerate_qubit_ahsp :
    ∃ (ns ms : Fin 2 → ℕ)
      (H : AddSubgroup (CyclicProd 2 (fun j ↦ 2 ^ ns j)))
      (_ : DecidablePred (· ∈ H))
      (f : CyclicProd 2 (fun j ↦ 2 ^ ns j) → CyclicProd 2 (fun j ↦ 2 ^ ms j))
      (ρ_B : Matrix (CyclicProd 2 (fun j ↦ 2 ^ ms j)) (CyclicProd 2 (fun j ↦ 2 ^ ms j)) ℂ),
      Fintype.card (CyclicProd 2 (fun j ↦ 2 ^ ns j)) = 16 ∧
      H ≠ ⊥ ∧
      H ≠ ⊤ ∧
      HidesAddSubgroup H f ∧
      Function.Surjective f ∧
      IsDensityMatrix ρ_B ∧
      ρ_B * ρ_B ≠ ρ_B := by
  let ns : Fin 2 → ℕ := ![2, 2]
  let ms : Fin 2 → ℕ := ![1, 1]
  let N : Fin 2 → ℕ := fun j ↦ 2 ^ ns j
  let h : Fin 2 → ℕ := fun j ↦ 2 ^ ms j
  have hh_dvd : ∀ j : Fin 2, h j ∣ N j := fun j ↦ by fin_cases j <;> decide
  let f : CyclicProd 2 N → CyclicProd 2 h := fun x j ↦ ((x j).val : ZMod (h j))
  have hab : (0 : CyclicProd 2 h) ≠ (fun _ ↦ (1 : ZMod _)) := by
    intro heq
    have h0 : (0 : ZMod 2) = 1 := congrFun heq 0
    exact (by decide : (0 : ZMod 2) ≠ 1) h0
  refine ⟨ns, ms, coordSubgroup N h, inferInstance, f, twoPointMixedDensity 0 (fun _ ↦ 1),
    ?_, ?_, ?_, ?_, ?_, isDensityMatrix_twoPointMixedDensity hab,
    twoPointMixedDensity_not_pure hab⟩
  · rw [card_cyclicProd, Fin.prod_univ_two]
    rfl
  · intro hbot
    have hmem : (fun j : Fin 2 ↦ (h j : ZMod (N j))) ∈ coordSubgroup N h := by
      rw [mem_coordSubgroup_iff_dvd_val N h hh_dvd]
      intro j
      fin_cases j <;> decide
    rw [hbot, AddSubgroup.mem_bot] at hmem
    have h0 : (2 : ZMod 4) = 0 := congrFun hmem 0
    exact (by decide : (2 : ZMod 4) ≠ 0) h0
  · intro htop
    have hmem : (fun j : Fin 2 ↦ (1 : ZMod (N j))) ∈ coordSubgroup N h := htop ▸ trivial
    have h0 := (mem_coordSubgroup_iff_dvd_val N h hh_dvd _).mp hmem 0
    exact (by decide : ¬ (2 ∣ (1 : ZMod 4).val)) h0
  · rw [hidesAddSubgroup_iff_sub_mem]
    intro x y
    rw [mem_coordSubgroup_iff_dvd_val N h hh_dvd]
    constructor
    · intro hfx j
      have hfj : ((x j).val : ZMod (h j)) = ((y j).val : ZMod (h j)) := congrFun hfx j
      have hhom := ZMod.castHom (hh_dvd j) (ZMod (h j))
      have hzero : hhom (x j - y j) = 0 := by
        rw [map_sub, ← ZMod.natCast_zmod_val (x j), ← ZMod.natCast_zmod_val (y j),
          map_natCast, map_natCast, sub_eq_zero]
        exact hfj
      rw [← ZMod.natCast_zmod_val (x j - y j), map_natCast, ZMod.natCast_eq_zero_iff] at hzero
      exact hzero
    · intro hxy
      funext j
      have hcast : (((x j - y j).val : ℕ) : ZMod (h j)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (hxy j)
      have hval_sub : (((x j).val : ZMod (h j)) - ((y j).val : ZMod (h j))) =
          (((x j - y j).val : ℕ) : ZMod (h j)) := by
        have hhom := ZMod.castHom (hh_dvd j) (ZMod (h j))
        have hx' : hhom (x j) = ((x j).val : ZMod (h j)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (x j)]
          rw [map_natCast]
        have hy' : hhom (y j) = ((y j).val : ZMod (h j)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (y j)]
          rw [map_natCast]
        have hxy' : hhom (x j - y j) = (((x j - y j).val : ℕ) : ZMod (h j)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (x j - y j)]
          rw [map_natCast]
        rw [← hx', ← hy', ← map_sub, hxy']
      exact sub_eq_zero.mp (hval_sub.trans hcast)
  · intro y
    refine ⟨fun j ↦ ((y j).val : ZMod (N j)), ?_⟩
    funext j
    have hlt : (y j).val < N j :=
      lt_of_lt_of_le (ZMod.val_lt (y j)) (Nat.le_of_dvd (NeZero.pos (N j)) (hh_dvd j))
    dsimp [f]
    rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]

end Papers.arxiv_2507_18088
