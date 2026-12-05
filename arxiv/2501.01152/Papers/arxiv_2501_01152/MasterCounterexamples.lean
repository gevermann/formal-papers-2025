module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01152.MasterFormula

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Hypotheses of the Master Functional Equation

This module establishes by explicit counterexamples that all four regularity hypotheses in
`master_functional_equation_ring` and `master_functional_equation` — injectivity of the step
parametrizations on `I`, `J`, and `K`, together with disjointness of `stepSetU` and `stepSetV` —
are necessary for the master functional equation of Jun Yan's *Lattice paths enumerations weighted
by ascent lengths* (`arXiv:2501.01152`).

## Main declarations

- `Papers.arxiv_2501_01152.master_formula_false_without_step_injectivity`: failure when
  `fun i ↦ (rU i, sU i)` is not injective on `I` while all remaining hypotheses hold.
- `Papers.arxiv_2501_01152.master_formula_false_without_stepV_injectivity`: failure when
  `fun j ↦ (rV j, sV j)` is not injective on `J` while all remaining hypotheses hold.
- `Papers.arxiv_2501_01152.master_formula_false_without_stepW_injectivity`: failure when
  `rW` is not injective on `K` while all remaining hypotheses hold.
- `Papers.arxiv_2501_01152.master_formula_false_without_disjoint_UV`: failure when
  `stepSetU rU sU` and `stepSetV rV sV` overlap while all remaining hypotheses hold.

## Source correspondence

- `main.tex`, Section 1 (line 60) and Section 2, `\label{thm:master}`
  (lines 76–79): necessity witnesses for `master_functional_equation_ring` and
  `master_functional_equation`.

## Formalization Notes

- In `main.tex` (lines 60 and 76–79), $\mathcal{U}, \mathcal{V},
  \mathcal{W}$ are defined as sets while $U(x, y), V(x, y), W(x)$ sum over index sets $I, J, K$.
  This module verifies that dropping any of the three step-parametrization injectivity conditions or
  $\mathcal{U} \cap \mathcal{V} = \emptyset$ falsifies the master functional equation.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

section MasterCounterexamples

private lemma evalOuter_bivariate_empty {I : Type*} [IsEmpty I]
    (r : I → ℕ+) (s : I → ℕ) (y₀ : ℂ⟦X⟧) :
    evalOuter y₀ (bivariateStepSeries (R := ℂ) r s) = 0 := by
  have h0 : bivariateStepSeries (R := ℂ) r s = 0 := by
    ext k d; rw [map_zero, map_zero]
    exact coeff_coeff_bivariateStepSeries_eq_zero r s (fun i _ ↦ IsEmpty.false i)
  ext m; rw [coeff_evalOuter, map_zero]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [h0]

private lemma weightSeries_subst_zero (f : ℕ+ → ℂ) :
    (weightSeries f).subst (0 : ℂ⟦X⟧) = 1 := by
  ext n
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' rfl),
    finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_one]
  · intro d hd; rw [zero_pow hd, map_zero, smul_zero]

private lemma lhs_coeff_dyck2_eq_one {I J K : Type*}
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hstep : ∀ s ∈ allowedStepSet rU sU rV sV rW, s = (1, 1) ∨ s = (1, -1))
    (h11 : (1, 1) ∈ allowedStepSet rU sU rV sV rW)
    (h1m1 : (1, -1) ∈ allowedStepSet rU sU rV sV rW) :
    PowerSeries.coeff 2 (pathSeries rU sU rV sV rW (fun _ : ℕ+ ↦ (1 : ℂ))) = 1 := by
  have hP2 : allowedPathFinset rU sU rV sV rW 2 = {[(1, 1), (1, -1)]} := by
    ext Q; rw [Finset.mem_singleton, mem_allowedPathFinset_iff, isNonnegLatticePath_iff]
    constructor
    · intro ⟨hmem, hend, hpref⟩
      have hsum1 : (Q.map Prod.fst).sum = (Q.length : ℤ) := by
        clear hend hpref; induction Q with
        | nil => simp
        | cons s ss ih =>
          have hs1 : s.1 = 1 := by rcases hstep s (hmem s (by simp)) with rfl | rfl <;> rfl
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [hs1, ih (fun t ht ↦ hmem t (by simp [ht])), add_comm]
      have hlen : Q.length = 2 := by
        have h1 := congrArg Prod.fst hend; rw [pathEnd_eq_sum, zero_add, hsum1] at h1; omega
      rcases Q with _ | ⟨a, _ | ⟨b, _ | ⟨c, Q'⟩⟩⟩ <;> simp at hlen
      have ha : a = (1, 1) := by
        rcases hstep a (hmem a (by simp)) with rfl | ha'
        · rfl
        · have hp := hpref [a] ⟨[b], rfl⟩; simp [ha'] at hp
      have hb : b = (1, -1) := by
        rcases hstep b (hmem b (by simp)) with hb' | rfl
        · simp [ha, hb', pathEnd_cons] at hend
        · rfl
      simp [ha, hb]
    · rintro rfl
      refine ⟨fun s hs ↦ ?_, by simp [pathEnd_cons], fun R ⟨T, hT⟩ ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> assumption
      · have hlen : R.length ≤ 2 := by have := congrArg List.length hT; simp at this; omega
        have htake : R = [(1, 1), (1, -1)].take R.length := by
          rw [← hT, List.take_append_of_le_length le_rfl, List.take_length]
        rcases (by omega : R.length = 0 ∨ R.length = 1 ∨ R.length = 2) with h | h | h <;>
          rw [htake, h] <;> simp [pathEnd_cons]
  rw [coeff_pathSeries, weightedPathSum_def, hP2, Finset.sum_singleton]
  exact List.prod_eq_one fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl

private lemma lhs_coeff_horiz_one_eq_one {I J K : Type*}
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hstep : ∀ s ∈ allowedStepSet rU sU rV sV rW, s = (1, 0))
    (h10 : (1, 0) ∈ allowedStepSet rU sU rV sV rW) :
    PowerSeries.coeff 1 (pathSeries rU sU rV sV rW (fun _ : ℕ+ ↦ (1 : ℂ))) = 1 := by
  have hP1 : allowedPathFinset rU sU rV sV rW 1 = {[(1, 0)]} := by
    ext Q; rw [Finset.mem_singleton, mem_allowedPathFinset_iff, isNonnegLatticePath_iff]
    constructor
    · intro ⟨hmem, hend, _⟩
      rcases Q with _ | ⟨a, _ | ⟨b, Q'⟩⟩
      · simp at hend
      · exact List.singleton_inj.mpr (hstep a (hmem a (by simp)))
      · exfalso
        have hlen := length_le_weight_of_forall_pos 1 0
          (fun t ht ↦ by rw [hstep t ht]; simp) hmem (start := (0, 0))
        rw [hend] at hlen; simp at hlen; omega
    · rintro rfl
      refine ⟨fun s hs ↦ by rwa [List.mem_singleton.mp hs], by simp, fun R ⟨T, hT⟩ ↦ ?_⟩
      rcases R with _ | ⟨a, _ | ⟨b, R'⟩⟩
      · simp
      · simp [show a = (1, 0) by simpa using congrArg List.head? hT]
      · exfalso; have := congrArg List.length hT; simp at this
  rw [coeff_pathSeries, weightedPathSum_def, hP1, Finset.sum_singleton]
  exact List.prod_eq_one fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl

private lemma coeff_ne_of_master_eq {I J K : Type*} (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (f : ℕ+ → ℂ) (k : ℕ)
    (h : PowerSeries.coeff k (pathSeries rU sU rV sV rW f) ≠
      PowerSeries.coeff k ((weightSeries f).subst
        (evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
          (bivariateStepSeries rU sU)) *
        (1 + pathSeries rU sU rV sV rW f *
          evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
            (bivariateStepSeries rV sV)))) :
    pathSeries rU sU rV sV rW f ≠
      (weightSeries f).subst
        (evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
          (bivariateStepSeries rU sU)) *
      (1 + pathSeries rU sU rV sV rW f *
        evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
          (bivariateStepSeries rV sV)) :=
  fun hEq ↦ h (congrArg (PowerSeries.coeff k) hEq)

/-- Counterexample showing that the master functional equation fails when the step parametrization
`(rU, sU)` is not injective on `I`: taking `U = {(1, 1), (1, 1)}` indexed by `Fin 2`, `V = ∅`,
`W = {(1, -1)}`, and `f ≡ 1` satisfies all remaining hypotheses while `coeff 2 LHS = 1 ≠ 2 =
coeff 2 RHS`. -/
theorem master_formula_false_without_step_injectivity :
    Function.Injective (fun j : Empty ↦ (Empty.elim j : ℕ+ × ℕ)) ∧
      Function.Injective (fun _ : Fin 1 ↦ (1 : ℕ+)) ∧
      Disjoint (stepSetU (fun _ : Fin 2 ↦ (1 : ℕ+)) (fun _ ↦ 1))
        (stepSetV Empty.elim Empty.elim) ∧
      pathSeries (fun _ : Fin 2 ↦ (1 : ℕ+)) (fun _ ↦ 1) Empty.elim Empty.elim
          (fun _ : Fin 1 ↦ 1) (fun _ : ℕ+ ↦ (1 : ℂ)) ≠
        (weightSeries (fun _ : ℕ+ ↦ (1 : ℂ))).subst
          (evalOuter (univarStepSeries (fun _ : Fin 1 ↦ 1) *
            pathSeries (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1) Empty.elim Empty.elim
              (fun _ : Fin 1 ↦ 1) (fun _ : ℕ+ ↦ (1 : ℂ)))
            (bivariateStepSeries (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1))) *
        (1 + pathSeries (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1) Empty.elim Empty.elim
            (fun _ : Fin 1 ↦ 1) (fun _ : ℕ+ ↦ (1 : ℂ)) *
          evalOuter (univarStepSeries (fun _ : Fin 1 ↦ 1) *
            pathSeries (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1) Empty.elim Empty.elim
              (fun _ : Fin 1 ↦ 1) (fun _ : ℕ+ ↦ (1 : ℂ)))
            (bivariateStepSeries Empty.elim Empty.elim)) := by
  let rU : Fin 2 → ℕ+ := fun _ ↦ 1; let sU : Fin 2 → ℕ := fun _ ↦ 1
  let rV : Empty → ℕ+ := Empty.elim; let sV : Empty → ℕ := Empty.elim
  let rW : Fin 1 → ℕ+ := fun _ ↦ 1; let f : ℕ+ → ℂ := fun _ ↦ 1
  refine ⟨fun j ↦ j.elim, fun _ _ _ ↦ Subsingleton.elim _ _,
    Set.disjoint_right.mpr (fun _ hs ↦ by obtain ⟨j, _⟩ := mem_stepSetV_iff.mp hs; exact j.elim),
    coeff_ne_of_master_eq rU sU rV sV rW f 2 fun hcoeff ↦ ?_⟩
  have hL : PowerSeries.coeff 2 (pathSeries rU sU rV sV rW f) = 1 :=
    lhs_coeff_dyck2_eq_one rU sU rV sV rW
      (fun s hs ↦ by
        simp only [mem_allowedStepSet_iff, mem_stepSetU_iff, mem_stepSetV_iff, mem_stepSetW_iff,
          IsEmpty.exists_iff, rU, sU, rW, PNat.val_ofNat, Nat.cast_one, exists_const, eq_comm,
          false_or] at hs; exact hs)
      (mem_allowedStepSet_iff.mpr (Or.inl (mem_stepSetU_iff.mpr ⟨0, rfl⟩)))
      (mem_allowedStepSet_iff.mpr (Or.inr (Or.inr (mem_stepSetW_iff.mpr ⟨0, rfl⟩))))
  have heV := evalOuter_bivariate_empty rV sV (univarStepSeries rW * pathSeries rU sU rV sV rW f)
  have hW : univarStepSeries (R := ℂ) rW = PowerSeries.X := by
    rw [univarStepSeries_eq_sum_of_fintype]; simp [rW]
  have hy0 : PowerSeries.constantCoeff
      (univarStepSeries (R := ℂ) rW * pathSeries rU sU rV sV rW f) = 0 := by
    simp [map_mul, constantCoeff_univarStepSeries]
  have heU : evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
        (bivariateStepSeries rU sU) = 2 * (PowerSeries.X ^ 2 * pathSeries rU sU rV sV rW f) := by
    have hU : bivariateStepSeries (R := ℂ) rU sU =
        2 * (PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) * PowerSeries.X) := by
      rw [bivariateStepSeries_eq_sum_of_fintype]; simp [rU, sU, two_mul]
    rw [hU, ← evalOuterHom_apply _ hy0, map_mul, map_mul, map_ofNat, evalOuterHom_apply,
      evalOuter_C, evalOuterHom_apply, evalOuter_X _ hy0, hW]; ring
  set u := 2 * ((PowerSeries.X : ℂ⟦X⟧) ^ 2 * pathSeries rU sU rV sV rW f)
  have hR : PowerSeries.coeff 2 ((weightSeries f).subst u) = 2 := by
    have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u, map_mul, map_pow]
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hu0),
      finsum_eq_single _ 1]
    · simp [f, u, PowerSeries.coeff_X_pow_mul']
    · intro d hd; rcases d with _ | _ | d
      · simp
      · contradiction
      · rw [show u ^ (d + 2) = (PowerSeries.X : ℂ⟦X⟧) ^ (2 * (d + 2)) *
            (2 * pathSeries rU sU rV sV rW f) ^ (d + 2) by
          simp only [u]; rw [mul_pow, mul_pow, ← pow_mul]; ring,
          PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega), smul_zero]
  rw [hL, heV, mul_zero, add_zero, mul_one, heU, hR] at hcoeff; norm_num at hcoeff

/-- Counterexample showing that the master functional equation fails when the step parametrization
`(rV, sV)` is not injective on `J`: taking `U = ∅`, `V = {(1, 0), (1, 0)}` indexed by `Fin 2`,
`W = ∅`, and `f ≡ 1` satisfies all remaining hypotheses while `coeff 1 LHS = 1 ≠ 2 = coeff 1
RHS`. -/
theorem master_formula_false_without_stepV_injectivity :
    Function.Injective (fun i : Empty ↦ (Empty.elim i : ℕ+ × ℕ)) ∧
      Function.Injective (Empty.elim : Empty → ℕ+) ∧
      Disjoint (stepSetU Empty.elim Empty.elim)
        (stepSetV (fun _ : Fin 2 ↦ (1 : ℕ+)) (fun _ ↦ 0)) ∧
      pathSeries Empty.elim Empty.elim (fun _ : Fin 2 ↦ (1 : ℕ+)) (fun _ ↦ 0)
          Empty.elim (fun _ : ℕ+ ↦ (1 : ℂ)) ≠
        (weightSeries (fun _ : ℕ+ ↦ (1 : ℂ))).subst
          (evalOuter (univarStepSeries Empty.elim *
            pathSeries Empty.elim Empty.elim (fun _ : Fin 2 ↦ 1) (fun _ ↦ 0)
              Empty.elim (fun _ : ℕ+ ↦ (1 : ℂ)))
            (bivariateStepSeries Empty.elim Empty.elim)) *
        (1 + pathSeries Empty.elim Empty.elim (fun _ : Fin 2 ↦ 1) (fun _ ↦ 0)
            Empty.elim (fun _ : ℕ+ ↦ (1 : ℂ)) *
          evalOuter (univarStepSeries Empty.elim *
            pathSeries Empty.elim Empty.elim (fun _ : Fin 2 ↦ 1) (fun _ ↦ 0)
              Empty.elim (fun _ : ℕ+ ↦ (1 : ℂ)))
            (bivariateStepSeries (fun _ : Fin 2 ↦ 1) (fun _ ↦ 0))) := by
  let rU : Empty → ℕ+ := Empty.elim; let sU : Empty → ℕ := Empty.elim
  let rV : Fin 2 → ℕ+ := fun _ ↦ 1; let sV : Fin 2 → ℕ := fun _ ↦ 0
  let rW : Empty → ℕ+ := Empty.elim; let f : ℕ+ → ℂ := fun _ ↦ 1
  refine ⟨fun i ↦ i.elim, fun k ↦ k.elim,
    Set.disjoint_left.mpr (fun _ hs ↦ by obtain ⟨i, _⟩ := mem_stepSetU_iff.mp hs; exact i.elim),
    coeff_ne_of_master_eq rU sU rV sV rW f 1 fun hcoeff ↦ ?_⟩
  have hL : PowerSeries.coeff 1 (pathSeries rU sU rV sV rW f) = 1 :=
    lhs_coeff_horiz_one_eq_one rU sU rV sV rW
      (fun s hs ↦ by
        simp only [mem_allowedStepSet_iff, mem_stepSetU_iff, mem_stepSetV_iff, mem_stepSetW_iff,
          IsEmpty.exists_iff, rV, sV, PNat.val_ofNat, Nat.cast_zero, exists_const, eq_comm,
          or_false, false_or] at hs; exact hs)
      (mem_allowedStepSet_iff.mpr (Or.inr (Or.inl (mem_stepSetV_iff.mpr ⟨0, rfl⟩))))
  have heU := evalOuter_bivariate_empty rU sU (univarStepSeries rW * pathSeries rU sU rV sV rW f)
  have heV : evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
        (bivariateStepSeries (R := ℂ) rV sV) = (PowerSeries.X : ℂ⟦X⟧) + PowerSeries.X := by
    have hV : bivariateStepSeries (R := ℂ) rV sV = 2 * PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) := by
      rw [bivariateStepSeries_eq_sum_of_fintype]; simp [rV, sV]
    rw [hV, two_mul, ← map_add, evalOuter_C]
  have hR : PowerSeries.coeff 1
      (1 + pathSeries rU sU rV sV rW f * ((PowerSeries.X : ℂ⟦X⟧) + PowerSeries.X)) = 2 := by
    rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
      show pathSeries rU sU rV sV rW f * ((PowerSeries.X : ℂ⟦X⟧) + PowerSeries.X) =
        (PowerSeries.X : ℂ⟦X⟧) ^ 1 * (pathSeries rU sU rV sV rW f + pathSeries rU sU rV sV rW f)
        by ring,
      PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), Nat.sub_self, map_add,
      coeff_pathSeries, weightedPathSum_zero]; norm_num
  rw [hL, heU, weightSeries_subst_zero, one_mul, heV, hR] at hcoeff; norm_num at hcoeff

/-- Counterexample showing that the master functional equation fails when `rW` is not injective
on `K`: taking `U = ∅`, `V = {(1, 1)}`, `W = {(1, -1), (1, -1)}` indexed by `Fin 2`, and `f ≡ 1`
satisfies all remaining hypotheses while `coeff 2 LHS = 1 ≠ 2 = coeff 2 RHS`. -/
theorem master_formula_false_without_stepW_injectivity :
    Function.Injective (fun i : Empty ↦ (Empty.elim i : ℕ+ × ℕ)) ∧
      Function.Injective (fun _ : Fin 1 ↦ ((1 : ℕ+), (1 : ℕ))) ∧
      Disjoint (stepSetU Empty.elim Empty.elim)
        (stepSetV (fun _ : Fin 1 ↦ (1 : ℕ+)) (fun _ ↦ 1)) ∧
      pathSeries Empty.elim Empty.elim (fun _ : Fin 1 ↦ (1 : ℕ+)) (fun _ ↦ 1)
          (fun _ : Fin 2 ↦ 1) (fun _ : ℕ+ ↦ (1 : ℂ)) ≠
        (weightSeries (fun _ : ℕ+ ↦ (1 : ℂ))).subst
          (evalOuter (univarStepSeries (fun _ : Fin 2 ↦ 1) *
            pathSeries Empty.elim Empty.elim (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
              (fun _ : Fin 2 ↦ 1) (fun _ : ℕ+ ↦ (1 : ℂ)))
            (bivariateStepSeries Empty.elim Empty.elim)) *
        (1 + pathSeries Empty.elim Empty.elim (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
            (fun _ : Fin 2 ↦ 1) (fun _ : ℕ+ ↦ (1 : ℂ)) *
          evalOuter (univarStepSeries (fun _ : Fin 2 ↦ 1) *
            pathSeries Empty.elim Empty.elim (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
              (fun _ : Fin 2 ↦ 1) (fun _ : ℕ+ ↦ (1 : ℂ)))
            (bivariateStepSeries (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1))) := by
  let rU : Empty → ℕ+ := Empty.elim; let sU : Empty → ℕ := Empty.elim
  let rV : Fin 1 → ℕ+ := fun _ ↦ 1; let sV : Fin 1 → ℕ := fun _ ↦ 1
  let rW : Fin 2 → ℕ+ := fun _ ↦ 1; let f : ℕ+ → ℂ := fun _ ↦ 1
  refine ⟨fun i ↦ i.elim, fun _ _ _ ↦ Subsingleton.elim _ _,
    Set.disjoint_left.mpr (fun _ hs ↦ by obtain ⟨i, _⟩ := mem_stepSetU_iff.mp hs; exact i.elim),
    coeff_ne_of_master_eq rU sU rV sV rW f 2 fun hcoeff ↦ ?_⟩
  have hL : PowerSeries.coeff 2 (pathSeries rU sU rV sV rW f) = 1 :=
    lhs_coeff_dyck2_eq_one rU sU rV sV rW
      (fun s hs ↦ by
        simp only [mem_allowedStepSet_iff, mem_stepSetU_iff, mem_stepSetV_iff, mem_stepSetW_iff,
          IsEmpty.exists_iff, rV, sV, rW, PNat.val_ofNat, Nat.cast_one, exists_const, eq_comm,
          false_or] at hs; exact hs)
      (mem_allowedStepSet_iff.mpr (Or.inr (Or.inl (mem_stepSetV_iff.mpr ⟨0, rfl⟩))))
      (mem_allowedStepSet_iff.mpr (Or.inr (Or.inr (mem_stepSetW_iff.mpr ⟨0, rfl⟩))))
  have heU := evalOuter_bivariate_empty rU sU (univarStepSeries rW * pathSeries rU sU rV sV rW f)
  have hW : (univarStepSeries (R := ℂ) rW) = 2 * PowerSeries.X := by
    rw [univarStepSeries_eq_sum_of_fintype]; simp [rW, two_mul]
  have hy0 : PowerSeries.constantCoeff
      (univarStepSeries (R := ℂ) rW * pathSeries rU sU rV sV rW f) = 0 := by
    simp [map_mul, constantCoeff_univarStepSeries]
  have heV : evalOuter (univarStepSeries rW * pathSeries rU sU rV sV rW f)
        (bivariateStepSeries rV sV) = (PowerSeries.X : ℂ⟦X⟧) ^ 2 *
        (pathSeries rU sU rV sV rW f + pathSeries rU sU rV sV rW f) := by
    have hV : bivariateStepSeries (R := ℂ) rV sV =
        PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) * PowerSeries.X := by
      rw [bivariateStepSeries_eq_sum_of_fintype]; simp [rV, sV]
    rw [hV, ← evalOuterHom_apply _ hy0, map_mul, evalOuterHom_apply, evalOuter_C,
      evalOuterHom_apply, evalOuter_X _ hy0, hW]; ring
  have hR : PowerSeries.coeff 2
      (1 + pathSeries rU sU rV sV rW f * ((PowerSeries.X : ℂ⟦X⟧) ^ 2 *
        (pathSeries rU sU rV sV rW f + pathSeries rU sU rV sV rW f))) = 2 := by
    rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
      show pathSeries rU sU rV sV rW f * ((PowerSeries.X : ℂ⟦X⟧) ^ 2 *
          (pathSeries rU sU rV sV rW f + pathSeries rU sU rV sV rW f)) =
        (PowerSeries.X : ℂ⟦X⟧) ^ 2 * (pathSeries rU sU rV sV rW f * pathSeries rU sU rV sV rW f +
          pathSeries rU sU rV sV rW f * pathSeries rU sU rV sV rW f) by ring,
      PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), Nat.sub_self, map_add,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_pathSeries]
    norm_num
  rw [hL, heU, weightSeries_subst_zero, one_mul, heV, hR] at hcoeff; norm_num at hcoeff

/-- Counterexample showing that the master functional equation fails when `stepSetU` and `stepSetV`
are not disjoint: taking `U = {(1, 0)}`, `V = {(1, 0)}`, `W = ∅`, and `f ≡ 1` satisfies all three
step-injectivity hypotheses while `coeff 1 LHS = 1 ≠ 2 = coeff 1 RHS`. -/
theorem master_formula_false_without_disjoint_UV :
    Function.Injective (fun _ : Fin 1 ↦ ((1 : ℕ+), (0 : ℕ))) ∧
      Function.Injective (fun _ : Fin 1 ↦ ((1 : ℕ+), (0 : ℕ))) ∧
      Function.Injective (Empty.elim : Empty → ℕ+) ∧
      pathSeries (fun _ : Fin 1 ↦ (1 : ℕ+)) (fun _ ↦ 0) (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0)
          Empty.elim (fun _ : ℕ+ ↦ (1 : ℂ)) ≠
        (weightSeries (fun _ : ℕ+ ↦ (1 : ℂ))).subst
          (evalOuter (univarStepSeries Empty.elim *
            pathSeries (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0)
              Empty.elim (fun _ : ℕ+ ↦ (1 : ℂ)))
            (bivariateStepSeries (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0))) *
        (1 + pathSeries (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0)
            Empty.elim (fun _ : ℕ+ ↦ (1 : ℂ)) *
          evalOuter (univarStepSeries Empty.elim *
            pathSeries (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0)
              Empty.elim (fun _ : ℕ+ ↦ (1 : ℂ)))
            (bivariateStepSeries (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0))) := by
  let rU : Fin 1 → ℕ+ := fun _ ↦ 1; let sU : Fin 1 → ℕ := fun _ ↦ 0
  let rV : Fin 1 → ℕ+ := fun _ ↦ 1; let sV : Fin 1 → ℕ := fun _ ↦ 0
  let rW : Empty → ℕ+ := Empty.elim; let f : ℕ+ → ℂ := fun _ ↦ 1
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _, fun k ↦ k.elim,
    coeff_ne_of_master_eq rU sU rV sV rW f 1 fun hcoeff ↦ ?_⟩
  have hL : PowerSeries.coeff 1 (pathSeries rU sU rV sV rW f) = 1 :=
    lhs_coeff_horiz_one_eq_one rU sU rV sV rW
      (fun s hs ↦ by
        simp only [mem_allowedStepSet_iff, mem_stepSetU_iff, mem_stepSetV_iff, mem_stepSetW_iff,
          IsEmpty.exists_iff, rU, sU, rV, sV, PNat.val_ofNat, Nat.cast_zero, exists_const, eq_comm,
          or_false, or_self] at hs; exact hs)
      (mem_allowedStepSet_iff.mpr (Or.inl (mem_stepSetU_iff.mpr ⟨0, rfl⟩)))
  have hW : univarStepSeries (R := ℂ) rW = 0 := by rw [univarStepSeries_eq_sum_of_fintype]; simp
  have hU : bivariateStepSeries (R := ℂ) rU sU = PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) := by
    rw [bivariateStepSeries_eq_sum_of_fintype]; simp [rU, sU]
  have hV : bivariateStepSeries (R := ℂ) rV sV = PowerSeries.C (PowerSeries.X : ℂ⟦X⟧) := by
    rw [bivariateStepSeries_eq_sum_of_fintype]; simp [rV, sV]
  have hR : PowerSeries.coeff 1
      (weightSeries f * (1 + pathSeries rU sU rV sV rW f * (PowerSeries.X : ℂ⟦X⟧))) = 2 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (weightSeries f) *
        PowerSeries.coeff b (1 + pathSeries rU sU rV sV rW f * (PowerSeries.X : ℂ⟦X⟧)))]
    simp [Finset.sum_range_succ, f]; norm_num
  rw [hL, hW, zero_mul, hU, evalOuter_C, PowerSeries.X_subst, hR] at hcoeff; norm_num at hcoeff

end MasterCounterexamples

end Papers.arxiv_2501_01152
