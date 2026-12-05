module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Nagahara, Takuya Ikeda, and Ritsuki
   Hoshimoto, "Switched Systems Control via Discreteness-Promoting Regularization",
   arXiv:2505.01803 (v1), https://arxiv.org/abs/2505.01803. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2505_01803.Formulation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Switched Systems Control and Discreteness-Promoting Regularization: Relaxation Validity

Exact continuous-time equivalence between the regularized simplex relaxation and the one-hot /
switched optimal control problem under standard Lean axioms, via pointwise Hamiltonian
maximization, a free-endpoint Bolza Pontryagin Maximum Principle proved from scratch using needle
variations and Carathéodory $L^1$ adjoint duality, and a planar unstable switching witness.

## Main declarations

* Pointwise mode maximization: `modeMaxObjective`, `modeMaxObjective_def`,
  `modeMaxObjective_apply`, `modeMaxObjective_eq_sum_sub`, `modeMaxObjective_single_eq`,
  `modeMaxObjective_eq_of_sorted`, `modeMaxObjective_single_zero_eq`, `max_cond_of_sorted`,
  `max_cond_of_sorted_isMaxOn`, `max_cond_argMax_oneHot`,
  `isOneHotVec_of_max_modeMaxObjective`, `isOneHotVec_of_isMaxOn_modeMaxObjective`,
  `not_forall_max_cond_at_lam_zero`.
* Free-endpoint Bolza Pontryagin Maximum Principle: `exists_costate_ae_maximizes_modeMaxObjective`.
* Relaxation validity theorems: `ae_isOneHotVec_of_isOptimalRelaxedControl`,
  `isOneHotControl_of_isOptimalRelaxedControl`,
  `regularizationTerm_eq_zero_of_isOptimalRelaxedControl`,
  `relaxedCost_eq_controlTerminalCost_of_isOptimalRelaxedControl`,
  `isOptimalOneHotControl_of_isOptimalRelaxedControl`,
  `isOptimalSwitchingSignal_of_isOptimalRelaxedControl`,
  `controlTerminalCost_eq_of_isOptimalRelaxedControl_of_isOptimalOneHotControl`.
* Planar unstable switching witness (`n = 2, N = 2`): `witnessSwitchA`,
  `witnessSwitchInit`, `witnessBangBangControl`, `witnessSwitchA_det`,
  `switchedTrajectory_witness_const_zero`, `switchedTrajectory_witness_const_one`,
  `controlTrajectory_witnessSwitchA_end`, `controlTerminalCost_witnessSwitchA_eq`,
  `two_mul_exp_neg_one_le_controlTerminalCost_witnessSwitchA`,
  `isOneHotControl_witnessBangBangControl`, `isRelaxedAdmissible_witnessBangBangControl`,
  `controlTerminalCost_witnessBangBangControl`, `isOptimalRelaxedControl_witnessBangBangControl`,
  `witness_joint_nonvacuity`, `not_ae_isOneHotVec_at_lam_zero_witness`.

## Source correspondence

* `main.tex`, Section III.C:
  `modeMaxObjective`, `modeMaxObjective_eq_of_sorted`, `max_cond_of_sorted`,
  `max_cond_argMax_oneHot`, `not_forall_max_cond_at_lam_zero`.
* `main.tex`, Section III.C (Bolza PMP, Eq. (23)):
  `exists_costate_ae_maximizes_modeMaxObjective`.
* `main.tex`, Section III.C (`\label{lemma:discreteness}`,
  Theorem 1, Eq. (25)): `ae_isOneHotVec_of_isOptimalRelaxedControl`,
  `isOneHotControl_of_isOptimalRelaxedControl`,
  `isOptimalOneHotControl_of_isOptimalRelaxedControl`,
  `isOptimalSwitchingSignal_of_isOptimalRelaxedControl`,
  `controlTerminalCost_eq_of_isOptimalRelaxedControl_of_isOptimalOneHotControl`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_01803

/-! ### Pointwise Mode Maximization on the Standard Simplex -/

/-- Pointwise Hamiltonian-regularized objective `∑ i, (ρ i * u i - λ * ψComp i (u i))`. -/
@[expose] def modeMaxObjective {N : ℕ} (ρ : Fin N → ℝ) (lam : ℝ)
    (ψComp : Fin N → ℝ → ℝ) (u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (ρ i * u i - lam * ψComp i (u i))

/-- Definitional unfolding of `modeMaxObjective`. -/
theorem modeMaxObjective_def {N : ℕ} (ρ : Fin N → ℝ) (lam : ℝ)
    (ψComp : Fin N → ℝ → ℝ) (u : Fin N → ℝ) :
    modeMaxObjective ρ lam ψComp u = ∑ i : Fin N, (ρ i * u i - lam * ψComp i (u i)) := rfl

@[simp, grind =]
theorem modeMaxObjective_apply {N : ℕ} (ρ : Fin N → ℝ) (lam : ℝ)
    (ψComp : Fin N → ℝ → ℝ) (u : Fin N → ℝ) :
    modeMaxObjective ρ lam ψComp u = ∑ i : Fin N, (ρ i * u i - lam * ψComp i (u i)) := rfl

/-- Separable identity `modeMaxObjective ρ lam ψComp u = (∑ i, ρ i * u i) - lam * ψ u` under
`IsDiscretenessPromotingWith ψ ψComp`. -/
theorem modeMaxObjective_eq_sum_sub {N : ℕ} {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ}
    (hψ : IsDiscretenessPromotingWith ψ ψComp) (ρ : Fin N → ℝ) (lam : ℝ) (u : Fin N → ℝ) :
    modeMaxObjective ρ lam ψComp u = (∑ i : Fin N, ρ i * u i) - lam * ψ u := by
  rw [modeMaxObjective_def, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ((isDiscretenessPromotingWith_iff ψ ψComp).mp hψ).2.1 u]

/-- Evaluating `modeMaxObjective` at a canonical basis vector `Pi.single k 1` returns `ρ k`. -/
theorem modeMaxObjective_single_eq {N : ℕ} {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ}
    (hψ : IsDiscretenessPromotingWith ψ ψComp) (ρ : Fin N → ℝ) (lam : ℝ) (k : Fin N) :
    modeMaxObjective ρ lam ψComp (Pi.single k 1) = ρ k := by
  rw [modeMaxObjective_eq_sum_sub hψ, hψ.apply_eq_zero_of_isOneHotVec (isOneHotVec_single k),
    mul_zero, sub_zero, Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Sorted-cost decomposition for `modeMaxObjective` on `relaxedControlSet N` when the first `m`
entries of `ρ` are equal to `ρ ⟨0, _⟩`. -/
theorem modeMaxObjective_eq_of_sorted {N m : ℕ} {ρ : Fin N → ℝ} {lam : ℝ}
    {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ} {u : Fin N → ℝ}
    (hψ : IsDiscretenessPromotingWith ψ ψComp) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (heq : ∀ i : Fin N, (i : ℕ) < m → ρ i = ρ ⟨0, by omega⟩)
    (hu : u ∈ relaxedControlSet N) :
    modeMaxObjective ρ lam ψComp u =
      ρ ⟨0, by omega⟩ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m ≤ (i : ℕ)),
          (ρ i - ρ ⟨0, by omega⟩) * u i) - lam * ψ u := by
  have hsum_u : ∑ i : Fin N, u i = 1 := (mem_relaxedControlSet_iff.mp hu).2
  let r₀ : ℝ := ρ ⟨0, by omega⟩
  have hlin : (∑ i : Fin N, ρ i * u i) = r₀ + ∑ i : Fin N, (ρ i - r₀) * u i := by
    calc ∑ i : Fin N, ρ i * u i
      _ = ∑ i : Fin N, (r₀ * u i + (ρ i - r₀) * u i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin N, r₀ * u i) + ∑ i : Fin N, (ρ i - r₀) * u i := Finset.sum_add_distrib
      _ = r₀ * (∑ i : Fin N, u i) + ∑ i : Fin N, (ρ i - r₀) * u i := by rw [← Finset.mul_sum]
      _ = r₀ + ∑ i : Fin N, (ρ i - r₀) * u i := by rw [hsum_u, mul_one]
  have hsplit : (∑ i : Fin N, (ρ i - r₀) * u i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m ≤ (i : ℕ)), (ρ i - r₀) * u i := by
    have hp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun i : Fin N ↦ m ≤ (i : ℕ)) (fun i ↦ (ρ i - r₀) * u i)).symm
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ m ≤ (i : ℕ)),
        (ρ i - r₀) * u i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [heq i (Nat.lt_of_not_le (Finset.mem_filter.mp hi).2), sub_self, zero_mul]
    linarith
  rw [modeMaxObjective_eq_sum_sub hψ, hlin, hsplit]

/-- Evaluating `modeMaxObjective` at the first canonical vector `e₀` gives `ρ ⟨0, _⟩`. -/
theorem modeMaxObjective_single_zero_eq {N m : ℕ} {ρ : Fin N → ℝ} {lam : ℝ}
    {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ}
    (hψ : IsDiscretenessPromotingWith ψ ψComp) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    modeMaxObjective ρ lam ψComp (Pi.single ⟨0, by omega⟩ 1) = ρ ⟨0, by omega⟩ :=
  modeMaxObjective_single_eq hψ ρ lam ⟨0, by omega⟩

/-- Pointwise mode-maximization lemma for descending ordered weights `ρ`: when `0 < λ` and
`ρ₀ = ⋯ = ρ_{m-1} > ρ_m ≥ ⋯ ≥ ρ_{N-1}`, every maximizer `u* ∈ 𝒰` is a canonical basis vector
`e_k` with `k < m`. -/
theorem max_cond_of_sorted {N m : ℕ} {ρ : Fin N → ℝ} {lam : ℝ}
    {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ} {uStar : Fin N → ℝ}
    (hψ : IsDiscretenessPromotingWith ψ ψComp) (hlam : 0 < lam)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (_hanti : Antitone ρ)
    (heq : ∀ i : Fin N, (i : ℕ) < m → ρ i = ρ ⟨0, by omega⟩)
    (hlt : ∀ i : Fin N, m ≤ (i : ℕ) → ρ i < ρ ⟨0, by omega⟩)
    (huStar : uStar ∈ relaxedControlSet N)
    (hmax : ∀ u ∈ relaxedControlSet N,
      modeMaxObjective ρ lam ψComp u ≤ modeMaxObjective ρ lam ψComp uStar) :
    ∃ k : Fin N, (k : ℕ) < m ∧ uStar = Pi.single k 1 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let tail : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ m ≤ (i : ℕ))
  have hle_opt : modeMaxObjective ρ lam ψComp (Pi.single i₀ 1) ≤
      modeMaxObjective ρ lam ψComp uStar :=
    hmax (Pi.single i₀ 1) (single_mem_relaxedControlSet i₀)
  rw [modeMaxObjective_single_zero_eq hψ hm1 hmN,
    modeMaxObjective_eq_of_sorted hψ hm1 hmN heq huStar] at hle_opt
  have htail_nonpos : ∑ i ∈ tail, (ρ i - ρ i₀) * uStar i ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hlt i (Finset.mem_filter.mp hi).2).le)
      ((mem_relaxedControlSet_iff.mp huStar).1 i).1
  have hpsi_nonneg : 0 ≤ lam * ψ uStar :=
    mul_nonneg hlam.le (hψ.nonneg_of_mem_relaxedControlSet huStar)
  have hpsi_zero : lam * ψ uStar = 0 := by linarith
  have htail_zero : ∑ i ∈ tail, (ρ i - ρ i₀) * uStar i = 0 := by linarith
  have hoh : IsOneHotVec uStar :=
    (hψ.eq_zero_iff_isOneHotVec_of_mem_relaxedControlSet huStar).mp
      ((mul_eq_zero.mp hpsi_zero).resolve_left hlam.ne')
  obtain ⟨k, hk_eq⟩ := isOneHotVec_iff_exists_single.mp hoh
  refine ⟨k, ?_, hk_eq⟩
  by_contra hk_ge
  have hk_mem : k ∈ tail := Finset.mem_filter.mpr ⟨Finset.mem_univ k, Nat.le_of_not_lt hk_ge⟩
  have hterm_nonneg : ∀ i ∈ tail, 0 ≤ -((ρ i - ρ i₀) * uStar i) := fun i hi ↦
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hlt i (Finset.mem_filter.mp hi).2).le)
      ((mem_relaxedControlSet_iff.mp huStar).1 i).1)
  have hneg_sum : ∑ i ∈ tail, -((ρ i - ρ i₀) * uStar i) = 0 := by
    rw [Finset.sum_neg_distrib, htail_zero, neg_zero]
  have hk_term := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hneg_sum k hk_mem
  have huStar_k : uStar k = 1 := by simp [hk_eq]
  rw [huStar_k, mul_one, neg_eq_zero] at hk_term
  linarith [hlt k (Nat.le_of_not_lt hk_ge)]

/-- `IsMaxOn` formulation of the sorted mode-maximization lemma. -/
theorem max_cond_of_sorted_isMaxOn {N m : ℕ} {ρ : Fin N → ℝ} {lam : ℝ}
    {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ} {uStar : Fin N → ℝ}
    (hψ : IsDiscretenessPromotingWith ψ ψComp) (hlam : 0 < lam)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hanti : Antitone ρ)
    (heq : ∀ i : Fin N, (i : ℕ) < m → ρ i = ρ ⟨0, by omega⟩)
    (hlt : ∀ i : Fin N, m ≤ (i : ℕ) → ρ i < ρ ⟨0, by omega⟩)
    (huStar : uStar ∈ relaxedControlSet N)
    (hmax : IsMaxOn (modeMaxObjective ρ lam ψComp) (relaxedControlSet N) uStar) :
    ∃ k : Fin N, (k : ℕ) < m ∧ uStar = Pi.single k 1 :=
  max_cond_of_sorted hψ hlam hm1 hmN hanti heq hlt huStar fun _ hu ↦ hmax hu

/-- Unsorted mode-maximization corollary via descending permutation sorting: for any `0 < λ`,
`IsDiscretenessPromotingWith ψ ψComp`, and any `ρ : Fin N → ℝ`, every maximizer `u* ∈ 𝒰` of
`modeMaxObjective ρ lam ψComp` on `𝒰` is a canonical basis vector `e_i` achieving `max_j ρ j`. -/
theorem max_cond_argMax_oneHot {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {lam : ℝ}
    {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ} {uStar : Fin N → ℝ}
    (hψ : IsDiscretenessPromotingWith ψ ψComp) (hlam : 0 < lam)
    (huStar : uStar ∈ relaxedControlSet N)
    (hmax : ∀ u ∈ relaxedControlSet N,
      modeMaxObjective ρ lam ψComp u ≤ modeMaxObjective ρ lam ψComp uStar) :
    ∃ i : Fin N, (∀ j : Fin N, ρ j ≤ ρ i) ∧ uStar = Pi.single i 1 := by
  let σ : Equiv.Perm (Fin N) := Tuple.sortDesc ρ
  let ρ' : Fin N → ℝ := ρ ∘ σ
  have hanti : Antitone ρ' := Tuple.antitone_sortDesc ρ
  let ψ' : (Fin N → ℝ) → ℝ := fun v ↦ ψ (v ∘ σ.symm)
  let ψComp' : Fin N → ℝ → ℝ := fun k ↦ ψComp (σ k)
  have hψ_w := (isDiscretenessPromotingWith_iff ψ ψComp).mp hψ
  have hψ' : IsDiscretenessPromotingWith ψ' ψComp' := by
    refine (isDiscretenessPromotingWith_iff ψ' ψComp').mpr
      ⟨fun k ↦ hψ_w.1 (σ k), fun v ↦ ?_, fun k ↦ hψ_w.2.2.1 (σ k),
        fun k s hs ↦ hψ_w.2.2.2 (σ k) s hs⟩
    dsimp only [ψ', ψComp']
    rw [hψ_w.2.1 (v ∘ σ.symm)]
    exact (Equiv.sum_comp σ fun i ↦ ψComp i (v (σ.symm i))).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by simp)
  have hmem_iff : ∀ v : Fin N → ℝ, v ∈ relaxedControlSet N ↔ v ∘ σ.symm ∈ relaxedControlSet N := by
    intro v
    simp only [mem_relaxedControlSet_iff, Function.comp_apply]
    refine ⟨fun ⟨hIcc, hsum⟩ ↦ ⟨fun i ↦ hIcc (σ.symm i), (Equiv.sum_comp σ.symm v).trans hsum⟩,
      fun ⟨hIcc, hsum⟩ ↦ ⟨fun k ↦ by simpa using hIcc (σ k),
        (Equiv.sum_comp σ.symm v).symm.trans hsum⟩⟩
  have hobj_eq : ∀ v : Fin N → ℝ,
      modeMaxObjective ρ' lam ψComp' v = modeMaxObjective ρ lam ψComp (v ∘ σ.symm) := by
    intro v
    rw [modeMaxObjective_def, modeMaxObjective_def]
    calc ∑ k : Fin N, (ρ' k * v k - lam * ψComp' k (v k))
      _ = ∑ k : Fin N, (ρ (σ k) * (v ∘ σ.symm) (σ k) -
            lam * ψComp (σ k) ((v ∘ σ.symm) (σ k))) :=
          Finset.sum_congr rfl fun k _ ↦ by simp [ρ', ψComp']
      _ = ∑ i : Fin N, (ρ i * (v ∘ σ.symm) i - lam * ψComp i ((v ∘ σ.symm) i)) :=
          Equiv.sum_comp σ fun i ↦ ρ i * (v ∘ σ.symm) i - lam * ψComp i ((v ∘ σ.symm) i)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ ρ' k < ρ' ⟨0, hN_pos⟩)
  obtain ⟨m, hm1, hmN, heq, hlt⟩ :
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ (∀ k : Fin N, (k : ℕ) < m → ρ' k = ρ' ⟨0, hN_pos⟩) ∧
        (∀ k : Fin N, m ≤ (k : ℕ) → ρ' k < ρ' ⟨0, hN_pos⟩) := by
    by_cases hS : S.Nonempty
    · let k₀ : Fin N := S.min' hS
      have hk₀_lt : ρ' k₀ < ρ' ⟨0, hN_pos⟩ := (Finset.mem_filter.mp (S.min'_mem hS)).2
      have hk₀_ne : k₀ ≠ ⟨0, hN_pos⟩ := fun h ↦ by rw [h] at hk₀_lt; exact lt_irrefl _ hk₀_lt
      refine ⟨(k₀ : ℕ), Nat.pos_of_ne_zero (fun h ↦ hk₀_ne (Fin.ext h)), k₀.isLt.le,
        fun k hk ↦ ?_, fun k hk ↦ (hanti hk).trans_lt hk₀_lt⟩
      have hk_not : k ∉ S := fun hmem ↦
        not_le_of_gt (Fin.mk_lt_mk.mpr hk : k < k₀) (S.min'_le k hmem)
      have hge : ρ' ⟨0, hN_pos⟩ ≤ ρ' k := not_lt.mp fun hlt' ↦
        hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt'⟩)
      exact le_antisymm (hanti (Fin.zero_le k)) hge
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨N, hN_pos, le_rfl, fun k _ ↦ ?_, fun k hk ↦ absurd hk (not_le_of_gt k.isLt)⟩
      have hk_not : k ∉ S := by simp [hS]
      have hge : ρ' ⟨0, hN_pos⟩ ≤ ρ' k := not_lt.mp fun hlt' ↦
        hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt'⟩)
      exact le_antisymm (hanti (Fin.zero_le k)) hge
  let vStar : Fin N → ℝ := uStar ∘ σ
  have hvStar_comp : vStar ∘ σ.symm = uStar := by ext j; simp [vStar]
  have hvStar_mem : vStar ∈ relaxedControlSet N := (hmem_iff vStar).mpr (hvStar_comp ▸ huStar)
  have hvStar_max : ∀ v ∈ relaxedControlSet N,
      modeMaxObjective ρ' lam ψComp' v ≤ modeMaxObjective ρ' lam ψComp' vStar := by
    intro v hv; rw [hobj_eq v, hobj_eq vStar, hvStar_comp]
    exact hmax (v ∘ σ.symm) ((hmem_iff v).mp hv)
  obtain ⟨k, hk_lt, hk_eq⟩ :=
    max_cond_of_sorted hψ' hlam hm1 hmN hanti heq hlt hvStar_mem hvStar_max
  refine ⟨σ k, fun j ↦ ?_, ?_⟩
  · calc ρ j = ρ' (σ.symm j) := by simp [ρ']
      _ ≤ ρ' ⟨0, hN_pos⟩ := hanti (Fin.zero_le (σ.symm j))
      _ = ρ' k := (heq k hk_lt).symm
      _ = ρ (σ k) := rfl
  · rw [← hvStar_comp, hk_eq]
    ext j
    by_cases hj : j = σ k
    · subst hj; simp
    · have hne : k ≠ σ.symm j := fun h ↦ hj (by rw [h, Equiv.apply_symm_apply])
      simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hne.symm]

/-- Every maximizer of `modeMaxObjective ρ lam ψComp` on `relaxedControlSet N` is one-hot for
`0 < lam` and `IsDiscretenessPromotingWith ψ ψComp`. -/
theorem isOneHotVec_of_max_modeMaxObjective {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {lam : ℝ}
    {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ} {uStar : Fin N → ℝ}
    (hψ : IsDiscretenessPromotingWith ψ ψComp) (hlam : 0 < lam)
    (huStar : uStar ∈ relaxedControlSet N)
    (hmax : ∀ u ∈ relaxedControlSet N,
      modeMaxObjective ρ lam ψComp u ≤ modeMaxObjective ρ lam ψComp uStar) :
    IsOneHotVec uStar := by
  obtain ⟨i, _, rfl⟩ := max_cond_argMax_oneHot hψ hlam huStar hmax
  exact isOneHotVec_single i

/-- `IsMaxOn` corollary: every maximizer of `modeMaxObjective ρ lam ψComp` on `relaxedControlSet N`
is one-hot when `0 < lam`. -/
theorem isOneHotVec_of_isMaxOn_modeMaxObjective {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {lam : ℝ}
    {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ} {uStar : Fin N → ℝ}
    (hψ : IsDiscretenessPromotingWith ψ ψComp) (hlam : 0 < lam)
    (huStar : uStar ∈ relaxedControlSet N)
    (hmax : IsMaxOn (modeMaxObjective ρ lam ψComp) (relaxedControlSet N) uStar) :
    IsOneHotVec uStar :=
  isOneHotVec_of_max_modeMaxObjective hψ hlam huStar fun _ hu ↦ hmax hu

/-- Hypothesis sharpness for `0 < λ`: when `λ = 0`, `N = 2`, `m = 2`, and `ρ = ![1, 1]`, the
interior midpoint `u* = ![1 / 2, 1 / 2]` belongs to `relaxedControlSet 2` and maximizes
`modeMaxObjective ρ 0 (fun _ ↦ quadDiscretenessComp)` on `relaxedControlSet 2`, yet `u*` is not
one-hot. -/
theorem not_forall_max_cond_at_lam_zero :
    let ρ : Fin 2 → ℝ := ![1, 1]
    let uStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    Antitone ρ ∧ (∀ i : Fin 2, (i : ℕ) < 2 → ρ i = ρ 0) ∧
      (∀ i : Fin 2, 2 ≤ (i : ℕ) → ρ i < ρ 0) ∧
      uStar ∈ relaxedControlSet 2 ∧
      (∀ u ∈ relaxedControlSet 2,
        modeMaxObjective ρ 0 (fun _ ↦ quadDiscretenessComp) u ≤
          modeMaxObjective ρ 0 (fun _ ↦ quadDiscretenessComp) uStar) ∧
      ¬ IsOneHotVec uStar := by
  intro ρ uStar
  have hanti : Antitone ρ := fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp [ρ]
  have heq : ∀ i : Fin 2, (i : ℕ) < 2 → ρ i = ρ 0 := fun i _ ↦ by fin_cases i <;> simp [ρ]
  have hlt : ∀ i : Fin 2, 2 ≤ (i : ℕ) → ρ i < ρ 0 := fun i hi ↦ absurd hi (not_le_of_gt i.isLt)
  have huStar_mem : uStar ∈ relaxedControlSet 2 := by
    refine (mem_relaxedControlSet_iff).mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [uStar]
    · simp [Fin.sum_univ_two, uStar]; norm_num
  have hmax : ∀ u ∈ relaxedControlSet 2,
      modeMaxObjective ρ 0 (fun _ ↦ quadDiscretenessComp) u ≤
        modeMaxObjective ρ 0 (fun _ ↦ quadDiscretenessComp) uStar := by
    intro u hu
    have hu_sum : u 0 + u 1 = 1 := by
      simpa [Fin.sum_univ_two] using (mem_relaxedControlSet_iff.mp hu).2
    have huStar_sum : uStar 0 + uStar 1 = 1 := by
      simpa [Fin.sum_univ_two] using (mem_relaxedControlSet_iff.mp huStar_mem).2
    simp only [modeMaxObjective_apply, zero_mul, sub_zero, Fin.sum_univ_two]
    have hρ0 : ρ 0 = 1 := rfl
    have hρ1 : ρ 1 = 1 := rfl
    rw [hρ0, hρ1, one_mul, one_mul, hu_sum, one_mul, one_mul, huStar_sum]
  have hnot : ¬ IsOneHotVec uStar := fun hoh ↦ by
    rcases ((isOneHotVec_iff uStar).mp hoh).1 0 with h | h <;> norm_num [uStar] at h
  exact ⟨hanti, heq, hlt, huStar_mem, hmax, hnot⟩

/-! ### Clarke's Free-Endpoint Bolza Pontryagin Maximum Principle -/

private noncomputable def modeCLM {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin N → ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin N, v i • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A i)

private lemma modeCLM_toLp {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin N → ℝ) (w : Fin n → ℝ) :
    modeCLM A v (WithLp.toLp 2 w) = WithLp.toLp 2 (plantPhi A w *ᵥ v) := by
  let toEL : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  have h1 : modeCLM A v (WithLp.toLp 2 w) = ∑ i : Fin N, v i • toEL (A i *ᵥ w) := by
    simp only [modeCLM, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Matrix.toEuclideanCLM_toLp]
    rfl
  rw [h1, plantPhi_mulVec]
  simp_rw [← map_smul, ← map_sum]
  rfl

private lemma continuous_modeCLM {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Continuous (modeCLM A) := by
  change Continuous fun (v : Fin N → ℝ) ↦
    ∑ i : Fin N, v i • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A i)
  fun_prop

private lemma norm_modeCLM_le {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {v : Fin N → ℝ} (hv : v ∈ relaxedControlSet N) :
    ‖modeCLM A v‖ ≤ ∑ i : Fin N, ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A i)‖ := by
  calc ‖modeCLM A v‖
    _ ≤ ∑ i : Fin N, ‖v i • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A i)‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin N, |v i| * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A i)‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin N, 1 * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A i)‖ :=
        Finset.sum_le_sum fun i _ ↦ by
          have hi := (mem_relaxedControlSet_iff.mp hv).1 i
          gcongr; rw [abs_of_nonneg hi.1]; exact hi.2
    _ = ∑ i : Fin N, ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A i)‖ :=
        Finset.sum_congr rfl fun i _ ↦ one_mul _

private lemma aestronglyMeasurable_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {L : ℝ → E →L[ℝ] E} {x : ℝ → E}
    (hL : AEStronglyMeasurable L μ) (hx : AEStronglyMeasurable x μ) :
    AEStronglyMeasurable (fun s ↦ L s (x s)) μ :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hL.prodMk hx)

private lemma controlTrajectory_toLp_eq {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin N → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ s ∂volume.restrict (Icc 0 T), u s ∈ relaxedControlSet N) :
    ∀ t ∈ Icc 0 T,
      WithLp.toLp 2 (controlTrajectory A ξ T u t) =
        WithLp.toLp 2 ξ + ∫ s in (0 : ℝ)..t,
          modeCLM A (u s) (WithLp.toLp 2 (controlTrajectory A ξ T u s)) := by
  let x := controlTrajectory A ξ T u
  have hx := isControlTrajectory_controlTrajectory_of_ae_mem_relaxedControlSet
    (A := A) (ξ := ξ) hT hu_meas hu_mem
  have hx_cont : ContinuousOn x (Icc 0 T) := hx.1
  have hRHS_intOn : IntegrableOn (fun s ↦ plantPhi A (x s) *ᵥ u s) (Icc 0 T) := by
    have hm_x : AEStronglyMeasurable x (volume.restrict (Icc 0 T)) :=
      hx_cont.aestronglyMeasurable measurableSet_Icc
    have hm_sum : AEStronglyMeasurable (fun s ↦ plantPhi A (x s) *ᵥ u s)
        (volume.restrict (Icc 0 T)) := by
      simp_rw [plantPhi_mulVec]
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
      exact ((continuous_apply i).comp_aestronglyMeasurable hu_meas).smul
        ((Matrix.mulVecLin (A i)).toContinuousLinearMap.continuous.comp_aestronglyMeasurable hm_x)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
    let C : ℝ := ∑ i : Fin N, ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖ * max M 0
    refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono' hm_sum ?_
    filter_upwards [hu_mem, ae_restrict_mem measurableSet_Icc] with s hs_mem hs_Icc
    rw [plantPhi_mulVec]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hsi := (mem_relaxedControlSet_iff.mp hs_mem).1 i
    have hnorm_u : |u s i| ≤ 1 := by rw [abs_of_nonneg hsi.1]; exact hsi.2
    have hAx : ‖A i *ᵥ x s‖ ≤ ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖ * max M 0 :=
      ((Matrix.mulVecLin (A i)).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((hM s hs_Icc).trans (le_max_left M 0)) (norm_nonneg _))
    simpa only [one_mul] using mul_le_mul hnorm_u hAx (norm_nonneg _) zero_le_one
  let toEL : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  intro t ht
  have hi_t : IntervalIntegrable (fun s ↦ plantPhi A (x s) *ᵥ u s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hRHS_intOn.mono_set (Icc_subset_Icc_right ht.2))
  have hxt := hx.2.2 t ht
  dsimp only [x] at hi_t hxt
  have hcomm := congrArg toEL hxt
  rw [map_add, ← toEL.intervalIntegral_comp_comm hi_t] at hcomm
  simpa only [toEL, ContinuousLinearEquiv.coe_coe, PiLp.coe_symm_continuousLinearEquiv,
    modeCLM_toLp] using hcomm

private lemma tendsto_inv_mul_integral_sub_left {f : ℝ → ℝ} {T τ L : ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hτ : τ ∈ Ioo 0 T)
    (hd : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, f s) L τ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in (τ - ε)..τ, f s) (𝓝[>] 0) (𝓝 L) := by
  have htend : Tendsto (fun ε : ℝ ↦ τ - ε) (𝓝[>] 0) (𝓝[≠] τ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun ε hε h ↦ hε.ne' (sub_eq_self.mp h)⟩
    have hsub : ContinuousAt (fun ε : ℝ ↦ τ - ε) 0 := continuousAt_const.sub continuousAt_id
    simpa only [sub_zero] using hsub.tendsto.mono_left nhdsWithin_le_nhds
  refine (hd.tendsto_slope.comp htend).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hτ.1] with ε hε
  have h0T : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le (hτ.1.le.trans hτ.2.le)
  have hτε_mem : τ - ε ∈ Icc 0 T := ⟨by linarith [hε.2], by linarith [hε.1, hτ.2]⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (h0T ▸ hτε_mem)))
    (hf.mono_set (uIcc_subset_uIcc (h0T ▸ hτε_mem) (h0T ▸ Ioo_subset_Icc_self hτ)))
  have hsub_int : (∫ s in (0 : ℝ)..τ, f s) - ∫ s in (0 : ℝ)..(τ - ε), f s =
      ∫ s in (τ - ε)..τ, f s := by linarith [hadj]
  rw [Function.comp_apply, slope_def_field, show (τ - ε) - τ = -ε by ring, div_neg,
    ← neg_div, neg_sub, hsub_int, inv_mul_eq_div]

private lemma integral_eq_subinterval_of_support_Ioc {f : ℝ → ℝ} {T τ ε : ℝ}
    (hτε0 : 0 ≤ τ - ε) (hτετ : τ - ε ≤ τ) (hτT : τ ≤ T)
    (hf : IntervalIntegrable f volume 0 T)
    (hzero : ∀ s, s ∉ Ioc (τ - ε) τ → f s = 0) :
    (∫ s in (0 : ℝ)..T, f s) = ∫ s in (τ - ε)..τ, f s := by
  have h0T : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le (hτε0.trans (hτετ.trans hτT))
  have hτε_mem : τ - ε ∈ uIcc (0 : ℝ) T := h0T ▸ ⟨hτε0, hτετ.trans hτT⟩
  have hτ_mem : τ ∈ uIcc (0 : ℝ) T := h0T ▸ ⟨hτε0.trans hτετ, hτT⟩
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hτε_mem))
    (hf.mono_set (uIcc_subset_uIcc hτε_mem hτ_mem))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hτ_mem))
    (hf.mono_set (uIcc_subset_uIcc hτ_mem right_mem_uIcc))
  have hz_left : (∫ s in (0 : ℝ)..(τ - ε), f s) = 0 := by
    have hc : ∀ᵐ s, s ∈ uIoc (0 : ℝ) (τ - ε) → f s = 0 :=
      Eventually.of_forall fun s hs ↦ hzero s fun hmem ↦ by
        rw [uIoc_of_le hτε0] at hs; exact not_le_of_gt hmem.1 hs.2
    rw [intervalIntegral.integral_congr_ae hc, intervalIntegral.integral_zero]
  have hz_right : (∫ s in τ..T, f s) = 0 := by
    have hc : ∀ᵐ s, s ∈ uIoc τ T → f s = 0 :=
      Eventually.of_forall fun s hs ↦ hzero s fun hmem ↦ by
        rw [uIoc_of_le hτT] at hs; exact not_lt_of_ge hmem.2 hs.1
    rw [intervalIntegral.integral_congr_ae hc, intervalIntegral.integral_zero]
  linarith [hs1, hs2, hz_left, hz_right]

private lemma terminalCost_sub_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    terminalCost Q y - terminalCost Q x =
      ((Q + Qᵀ) *ᵥ x) ⬝ᵥ (y - x) + terminalCost Q (y - x) := by
  calc terminalCost Q y - terminalCost Q x
    _ = (x + (y - x)) ⬝ᵥ Q *ᵥ (x + (y - x)) - x ⬝ᵥ Q *ᵥ x := by simp [terminalCost_apply]
    _ = x ⬝ᵥ Q *ᵥ (y - x) + (y - x) ⬝ᵥ Q *ᵥ x + (y - x) ⬝ᵥ Q *ᵥ (y - x) := by
        simp only [mulVec_add, dotProduct_add, add_dotProduct]; ring
    _ = ((Q + Qᵀ) *ᵥ x) ⬝ᵥ (y - x) + terminalCost Q (y - x) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm (y - x) (Q *ᵥ x),
          add_mulVec, add_dotProduct, terminalCost_apply]
        ring

private lemma aestronglyMeasurable_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure ℝ} {p q : ℝ → E}
    (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ) :
    AEStronglyMeasurable (fun s ↦ inner ℝ (p s) (q s)) μ :=
  (continuous_inner (𝕜 := ℝ) (E := E)).comp_aestronglyMeasurable (hp.prodMk hq)

private lemma intervalIntegrable_inner_modeCLM {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {pE xE : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin N → ℝ} {T Mp Mx B : ℝ} (hT : 0 ≤ T)
    (hpE : ContinuousOn pE (Icc 0 T)) (hxE : ContinuousOn xE (Icc 0 T))
    (hu_sm : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ s, u s ∈ relaxedControlSet N)
    (hMp : ∀ s ∈ Icc 0 T, ‖pE s‖ ≤ Mp) (hMx : ∀ s ∈ Icc 0 T, ‖xE s‖ ≤ Mx)
    (hB_nn : 0 ≤ B) (hB_le : ∀ v ∈ relaxedControlSet N, ‖modeCLM A v‖ ≤ B) :
    IntervalIntegrable (fun s ↦ inner ℝ (pE s) (modeCLM A (u s) (xE s))) volume 0 T := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
  have hM : AEStronglyMeasurable (fun s ↦ modeCLM A (u s)) (volume.restrict (Icc 0 T)) :=
    (continuous_modeCLM A).comp_aestronglyMeasurable hu_sm
  have hm := aestronglyMeasurable_inner (hpE.aestronglyMeasurable measurableSet_Icc)
    (aestronglyMeasurable_clm_apply hM (hxE.aestronglyMeasurable measurableSet_Icc))
  refine (integrableOn_const (C := max Mp 0 * (B * max Mx 0))
    (hs := measure_Icc_lt_top.ne)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hMp s hs).trans (le_max_left Mp 0))
    (((modeCLM A (u s)).le_opNorm _).trans (mul_le_mul (hB_le (u s) (hu_mem s))
      ((hMx s hs).trans (le_max_left Mx 0)) (norm_nonneg _) hB_nn))
    (norm_nonneg _) (le_max_right Mp 0))

private lemma integrableOn_modeCLM_apply {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {xE : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin N → ℝ} {T Mx B : ℝ} (hxE : ContinuousOn xE (Icc 0 T))
    (hu_sm : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ s, u s ∈ relaxedControlSet N) (hMx : ∀ s ∈ Icc 0 T, ‖xE s‖ ≤ Mx)
    (hB_nn : 0 ≤ B) (hB_le : ∀ v ∈ relaxedControlSet N, ‖modeCLM A v‖ ≤ B) :
    IntegrableOn (fun s ↦ modeCLM A (u s) (xE s)) (Icc 0 T) := by
  have hm : AEStronglyMeasurable (fun s ↦ modeCLM A (u s) (xE s)) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_clm_apply ((continuous_modeCLM A).comp_aestronglyMeasurable hu_sm)
      (hxE.aestronglyMeasurable measurableSet_Icc)
  refine (integrableOn_const (C := B * max Mx 0) (hs := measure_Icc_lt_top.ne)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ((modeCLM A (u s)).le_opNorm _).trans (mul_le_mul (hB_le (u s) (hu_mem s))
    ((hMx s hs).trans (le_max_left Mx 0)) (norm_nonneg _) hB_nn)

/-- **Clarke's Free-Endpoint Bolza Pontryagin Maximum Principle** for Problem 3:
for `0 < T`, `0 < λ`, `IsDiscretenessPromotingWith ψ ψComp`, and any optimal relaxed control
`uStar` with trajectory `xStar`, there exists an absolutely continuous costate `p : ℝ → Fin n → ℝ`
on `[0, T]` satisfying `p T = -((Q + Qᵀ) *ᵥ xStar T)` such that for a.e. `t ∈ [0, T]`,
`uStar t ∈ relaxedControlSet N` and `uStar t` maximizes `modeMaxObjective` with weights
`i ↦ p t ⬝ᵥ A i *ᵥ xStar t` over `relaxedControlSet N`. -/
theorem exists_costate_ae_maximizes_modeMaxObjective {n N : ℕ} [NeZero N]
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {T lam : ℝ} {ψ : (Fin N → ℝ) → ℝ} {ψComp : Fin N → ℝ → ℝ}
    (hT : 0 < T) (_hlam : 0 < lam) (hψ : IsDiscretenessPromotingWith ψ ψComp)
    {uStar : ℝ → Fin N → ℝ} (hOpt : IsOptimalRelaxedControl A Q ξ T lam ψ uStar) :
    let xStar := controlTrajectory A ξ T uStar
    ∃ p : ℝ → Fin n → ℝ,
      AbsolutelyContinuousOnInterval p 0 T ∧
      p T = -((Q + Qᵀ) *ᵥ xStar T) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        uStar t ∈ relaxedControlSet N ∧
          ∀ u ∈ relaxedControlSet N,
            modeMaxObjective (fun i ↦ p t ⬝ᵥ A i *ᵥ xStar t) lam ψComp u ≤
              modeMaxObjective (fun i ↦ p t ⬝ᵥ A i *ᵥ xStar t) lam ψComp (uStar t) := by
  intro xStar
  have huOpt := (isOptimalRelaxedControl_iff A Q ξ T lam ψ uStar).mp hOpt
  have huAdm := (isRelaxedAdmissible_iff T ψ uStar).mp huOpt.1
  obtain ⟨uRep, huRep_sm, huRep_mem, hae_u⟩ := huAdm.1.exists_stronglyMeasurable_range_subset
    isClosed_relaxedControlSet.measurableSet nonempty_relaxedControlSet huAdm.2.1
  let xRep := controlTrajectory A ξ T uRep
  have hx_eqOn : EqOn xStar xRep (Icc 0 T) :=
    controlTrajectory_eqOn_of_ae_eq hT.le huAdm.1
      (integrableOn_norm_of_ae_mem_relaxedControlSet huAdm.1 huAdm.2.1) hae_u
  have hxT_eq : xStar T = xRep T := hx_eqOn (right_mem_Icc.mpr hT.le)
  have hψ_uRep_int : IntegrableOn (fun s ↦ ψ (uRep s)) (Icc 0 T) :=
    huAdm.2.2.congr_fun_ae (hae_u.fun_comp ψ)
  have hcost_uRep_eq : relaxedCost A Q ξ T lam ψ uStar = relaxedCost A Q ξ T lam ψ uRep := by
    rw [relaxedCost_def, relaxedCost_def, controlTerminalCost_def, controlTerminalCost_def]
    change terminalCost Q (xStar T) + lam * regularizationTerm T ψ uStar =
      terminalCost Q (xRep T) + lam * regularizationTerm T ψ uRep
    rw [hxT_eq, regularizationTerm_def, regularizationTerm_def]
    congr 2
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_u] with s hs hs_mem
    rw [uIoc_of_le hT.le] at hs_mem; rw [hs ⟨hs_mem.1.le, hs_mem.2⟩]
  let Q_CLM := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q
  let B : ℝ := ∑ i : Fin N, ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A i)‖
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_uRep_sm : StronglyMeasurable (fun s ↦ modeCLM A (uRep s)) :=
    (continuous_modeCLM A).comp_stronglyMeasurable huRep_sm
  have hM_uRep_int : IntegrableOn (fun s ↦ ‖modeCLM A (uRep s)‖) (Icc 0 T) := by
    refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono'
      hM_uRep_sm.aestronglyMeasurable.norm ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_modeCLM_le A (huRep_mem s)
  let pE_T : EuclideanSpace ℝ (Fin n) := -WithLp.toLp 2 ((Q + Qᵀ) *ᵥ xStar T)
  obtain ⟨pE, hpE_ac, hpE_T, hpE_eq, -, -⟩ := ODE.existsUnique_backwardAdjointSol
    (A := fun s ↦ modeCLM A (uRep s)) (g := 0) hT.le
    hM_uRep_sm.aestronglyMeasurable hM_uRep_int integrableOn_zero pE_T
  let p : ℝ → Fin n → ℝ := fun t ↦ WithLp.ofLp (pE t)
  have hp_ac : AbsolutelyContinuousOnInterval p 0 T :=
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp_absolutelyContinuousOnInterval hpE_ac
  have hp_T : p T = -((Q + Qᵀ) *ᵥ xStar T) := by simp [p, hpE_T, pE_T]
  have hpE_cont : ContinuousOn pE (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hpE_ac.continuousOn
  have hxRep_cont : ContinuousOn xRep (Icc 0 T) := continuousOn_controlTrajectory A ξ T uRep
  have hxRep_E_cont : ContinuousOn (fun s ↦ WithLp.toLp 2 (xRep s)) (Icc 0 T) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn hxRep_cont
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hxRep_E_cont
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hpE_cont
  let Mx' : ℝ := max Mx 0
  let Mp' : ℝ := max Mp 0
  let Kx : ℝ := 2 * B * Mx' * Real.exp (T * B)
  let C_err : ℝ := ‖Q_CLM‖ * Kx ^ 2 + Mp' * (2 * B) * Kx
  have hMp'_nn : 0 ≤ Mp' := le_max_right Mp 0
  let g₁ : ℝ → ℝ := fun s ↦ inner ℝ (pE s) (modeCLM A (uRep s) (WithLp.toLp 2 (xRep s)))
  let g₂ : ℝ → ℝ := fun s ↦ ψ (uRep s)
  have hg₁_int : IntervalIntegrable g₁ volume 0 T :=
    intervalIntegrable_inner_modeCLM hT.le hpE_cont hxRep_E_cont
      huRep_sm.aestronglyMeasurable huRep_mem hMp hMx hB_nn (fun _ hv' ↦ norm_modeCLM_le A hv')
  have hg₂_int : IntervalIntegrable g₂ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hψ_uRep_int
  have hneedle_ineq : ∀ τ ∈ Ioo 0 T,
      HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, g₁ s) (g₁ τ) τ →
      HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, g₂ s) (g₂ τ) τ →
      ∀ v ∈ relaxedControlSet N,
        modeMaxObjective (fun i ↦ p τ ⬝ᵥ A i *ᵥ xRep τ) lam ψComp v ≤
          modeMaxObjective (fun i ↦ p τ ⬝ᵥ A i *ᵥ xRep τ) lam ψComp (uRep τ) := by
    intro τ hτ hd₁ hd₂ v hv
    let hv_func : ℝ → ℝ := fun s ↦ inner ℝ (pE s) (modeCLM A v (WithLp.toLp 2 (xRep s)))
    have hv_cont : ContinuousOn hv_func (Icc 0 T) :=
      continuous_inner.comp_continuousOn
        (hpE_cont.prodMk ((modeCLM A v).continuous.comp_continuousOn hxRep_E_cont))
    have hv_int : IntervalIntegrable hv_func volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hv_cont.integrableOn_Icc
    have hvd : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, hv_func s) (hv_func τ) τ :=
      intervalIntegral.integral_hasDerivAt_right
        (hv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hτ)))
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          (hv_cont.aestronglyMeasurable measurableSet_Icc) (Icc_mem_nhds hτ.1 hτ.2))
        (hv_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
    have hlim_lhs : Tendsto (fun ε : ℝ ↦ (ε⁻¹ * ∫ s in (τ - ε)..τ, hv_func s) - lam * ψ v)
        (𝓝[>] 0) (𝓝 (hv_func τ - lam * ψ v)) :=
      (tendsto_inv_mul_integral_sub_left hv_int hτ hvd).sub tendsto_const_nhds
    have hlim_rhs : Tendsto (fun ε : ℝ ↦
        (ε⁻¹ * ∫ s in (τ - ε)..τ, g₁ s) - lam * (ε⁻¹ * ∫ s in (τ - ε)..τ, g₂ s) + C_err * ε)
        (𝓝[>] 0) (𝓝 (g₁ τ - lam * g₂ τ)) := by
      have h0 : Tendsto (fun ε : ℝ ↦ C_err * ε) (𝓝[>] 0) (𝓝 (C_err * 0)) :=
        (continuous_const.mul continuous_id).continuousWithinAt.tendsto
      simpa only [mul_zero, add_zero] using
        ((tendsto_inv_mul_integral_sub_left hg₁_int hτ hd₁).sub
          (tendsto_const_nhds.mul (tendsto_inv_mul_integral_sub_left hg₂_int hτ hd₂))).add h0
    have hev_ineq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (ε⁻¹ * ∫ s in (τ - ε)..τ, hv_func s) - lam * ψ v ≤
          (ε⁻¹ * ∫ s in (τ - ε)..τ, g₁ s) - lam * (ε⁻¹ * ∫ s in (τ - ε)..τ, g₂ s) +
            C_err * ε := by
      filter_upwards [Ioo_mem_nhdsGT hτ.1] with ε hε
      have hε0 : 0 < ε := hε.1
      have hτε0 : 0 ≤ τ - ε := by linarith [hε.2]
      have hτετ : τ - ε ≤ τ := by linarith
      let uε : ℝ → Fin N → ℝ := fun s ↦ if s ∈ Ioc (τ - ε) τ then v else uRep s
      have huε_sm : StronglyMeasurable uε :=
        StronglyMeasurable.ite measurableSet_Ioc stronglyMeasurable_const huRep_sm
      have huε_mem : ∀ s, uε s ∈ relaxedControlSet N := fun s ↦ by
        dsimp only [uε]; split_ifs <;> [exact hv; exact huRep_mem s]
      have huε_psi_int : IntegrableOn (fun s ↦ ψ (uε s)) (Icc 0 T) := by
        have hsum_eq : (fun s ↦ ψ (uε s)) =
            (Ioc (τ - ε) τ).indicator (fun _ ↦ ψ v) +
              (Ioc (τ - ε) τ)ᶜ.indicator (fun s ↦ ψ (uRep s)) := by
          ext s; dsimp only [uε, Pi.add_apply]; split_ifs with hs <;> simp [hs]
        rw [hsum_eq]
        exact ((integrableOn_const (C := ψ v) (hs := measure_Icc_lt_top.ne)).indicator
          measurableSet_Ioc).add (hψ_uRep_int.indicator measurableSet_Ioc.compl)
      have huε_adm : IsRelaxedAdmissible T ψ uε :=
        (isRelaxedAdmissible_iff T ψ uε).mpr
          ⟨huε_sm.aestronglyMeasurable, Eventually.of_forall huε_mem, huε_psi_int⟩
      let xε := controlTrajectory A ξ T uε
      have hxε0 : xε 0 = ξ := controlTrajectory_zero A ξ T uε
      have hxRep0 : xRep 0 = ξ := controlTrajectory_zero A ξ T uRep
      have hxε_cont : ContinuousOn xε (Icc 0 T) := continuousOn_controlTrajectory A ξ T uε
      have hxε_E_cont : ContinuousOn (fun s ↦ WithLp.toLp 2 (xε s)) (Icc 0 T) :=
        (PiLp.continuous_toLp 2 _).comp_continuousOn hxε_cont
      have hxε_E_eq := controlTrajectory_toLp_eq A ξ hT.le huε_sm.aestronglyMeasurable
        (Eventually.of_forall huε_mem)
      have hxRep_E_eq := controlTrajectory_toLp_eq A ξ hT.le huRep_sm.aestronglyMeasurable
        (Eventually.of_forall huRep_mem)
      have hM_uε_sm : StronglyMeasurable (fun s ↦ modeCLM A (uε s)) :=
        (continuous_modeCLM A).comp_stronglyMeasurable huε_sm
      have hcar : ODE.IsCaratheodoryLipschitzOn (fun s z ↦ modeCLM A (uε s) z) 0 T (fun _ ↦ B) := by
        refine (ODE.isCaratheodoryLipschitzOn_iff _ 0 T _).mpr ⟨hT.le,
          integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne),
          Eventually.of_forall fun _ ↦ hB_nn,
          fun z ↦ ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) z).continuous
            |>.comp_stronglyMeasurable hM_uε_sm).aestronglyMeasurable,
          by simpa only [map_zero] using integrableOn_zero,
          Eventually.of_forall fun s z w ↦ ?_⟩
        rw [← map_sub]
        exact ((modeCLM A (uε s)).le_opNorm (z - w)).trans
          (mul_le_mul_of_nonneg_right (norm_modeCLM_le A (huε_mem s)) (norm_nonneg _))
      have hI_sub : uIcc (τ - ε) τ ⊆ uIcc 0 T := uIcc_subset_uIcc
        (by rw [uIcc_of_le hT.le]; exact ⟨hτε0, hτετ.trans hτ.2.le⟩)
        (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hτ)
      have hf₂_int : IntegrableOn (fun s ↦ modeCLM A (uRep s) (WithLp.toLp 2 (xRep s)))
          (Icc 0 T) :=
        integrableOn_modeCLM_apply hxRep_E_cont huRep_sm.aestronglyMeasurable huRep_mem hMx hB_nn
          (fun _ hv' ↦ norm_modeCLM_le A hv')
      have hpert := ODE.norm_sub_le_of_eq_add_intervalIntegral hcar hxε_E_cont hxRep_E_cont
        hf₂_int (fun t ht ↦ by change WithLp.toLp 2 (xε t) = _; rw [hxε0]; exact hxε_E_eq t ht)
        (fun t ht ↦ by change WithLp.toLp 2 (xRep t) = _; rw [hxRep0]; exact hxRep_E_eq t ht)
      let diff_u : ℝ → ℝ :=
        fun s ↦ ‖modeCLM A (uε s) (WithLp.toLp 2 (xRep s)) -
          modeCLM A (uRep s) (WithLp.toLp 2 (xRep s))‖
      have hdiff_pt : ∀ s ∈ Icc 0 T, diff_u s ≤ 2 * B * Mx' := fun s hs ↦ by
        have hbd : ∀ w, w ∈ relaxedControlSet N →
            ‖modeCLM A w (WithLp.toLp 2 (xRep s))‖ ≤ B * Mx' := fun w hw ↦
          ((modeCLM A w).le_opNorm _).trans (mul_le_mul (norm_modeCLM_le A hw)
            ((hMx s hs).trans (le_max_left Mx 0)) (norm_nonneg _) hB_nn)
        calc diff_u s ≤ _ + _ := norm_sub_le _ _
          _ ≤ B * Mx' + B * Mx' := add_le_add (hbd _ (huε_mem s)) (hbd _ (huRep_mem s))
          _ = 2 * B * Mx' := by ring
      have hdiff_u_int : IntervalIntegrable diff_u volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          ((integrableOn_modeCLM_apply hxRep_E_cont huε_sm.aestronglyMeasurable huε_mem
            hMx hB_nn (fun _ hv' ↦ norm_modeCLM_le A hv')).sub hf₂_int).norm
      have hdiff_int_le : (∫ s in (0 : ℝ)..T, diff_u s) ≤ (2 * B * Mx') * ε := by
        rw [integral_eq_subinterval_of_support_Ioc hτε0 hτετ hτ.2.le hdiff_u_int fun s hs ↦ by
          have hu_s : uε s = uRep s := by dsimp only [uε]; split_ifs; rfl
          simp [diff_u, hu_s]]
        calc ∫ s in (τ - ε)..τ, diff_u s
          _ ≤ ∫ s in (τ - ε)..τ, (2 * B * Mx') :=
              intervalIntegral.integral_mono_on hτετ (hdiff_u_int.mono_set hI_sub)
                intervalIntegrable_const fun s hs ↦ hdiff_pt s ⟨hτε0.trans hs.1, hs.2.trans hτ.2.le⟩
          _ = (2 * B * Mx') * ε := by
              rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul]; ring
      have hx_diff_bound : ∀ t ∈ Icc 0 T,
          ‖WithLp.toLp 2 (xε t) - WithLp.toLp 2 (xRep t)‖ ≤ Kx * ε := fun t ht ↦ by
        have hpt := hpert t ht
        rw [hxε0, hxRep0, sub_self, norm_zero, zero_add] at hpt
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hpt
        have hI_le := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hdiff_u_int
        have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hB_nn)
        calc ‖WithLp.toLp 2 (xε t) - WithLp.toLp 2 (xRep t)‖
          _ ≤ (∫ s in (0 : ℝ)..t, diff_u s) * Real.exp (t * B) := hpt
          _ ≤ (∫ s in (0 : ℝ)..T, diff_u s) * Real.exp (T * B) :=
              mul_le_mul hI_le hexp_le (Real.exp_nonneg _)
                (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _)
          _ ≤ ((2 * B * Mx') * ε) * Real.exp (T * B) :=
              mul_le_mul_of_nonneg_right hdiff_int_le (Real.exp_nonneg _)
          _ = Kx * ε := by dsimp only [Kx]; ring
      let y : ℝ → EuclideanSpace ℝ (Fin n) :=
        fun t ↦ WithLp.toLp 2 (xε t) - WithLp.toLp 2 (xRep t)
      let forcing : ℝ → EuclideanSpace ℝ (Fin n) :=
        fun s ↦ (modeCLM A (uε s) - modeCLM A (uRep s)) (WithLp.toLp 2 (xε s))
      have hy0_zero : y 0 = 0 := by simp [y, hxε0, hxRep0]
      have hy_cont : ContinuousOn y (Icc 0 T) := hxε_E_cont.sub hxRep_E_cont
      have hforc_int : IntegrableOn forcing (Icc 0 T) := by
        have hm : AEStronglyMeasurable forcing (volume.restrict (Icc 0 T)) :=
          aestronglyMeasurable_clm_apply
            (hM_uε_sm.aestronglyMeasurable.sub hM_uRep_sm.aestronglyMeasurable)
            (hxε_E_cont.aestronglyMeasurable measurableSet_Icc)
        obtain ⟨Mε, hMε⟩ := isCompact_Icc.exists_bound_of_continuousOn hxε_E_cont
        refine (integrableOn_const (C := (2 * B) * max Mε 0)
          (hs := measure_Icc_lt_top.ne)).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        refine ((modeCLM A (uε s) - modeCLM A (uRep s)).le_opNorm _).trans ?_
        refine mul_le_mul ((norm_sub_le _ _).trans (by
          linarith [norm_modeCLM_le A (huε_mem s), norm_modeCLM_le A (huRep_mem s)]))
          ((hMε s hs).trans (le_max_left Mε 0)) (norm_nonneg _) (by positivity)
      have hy_eq : ∀ t ∈ Icc 0 T,
          y t = y 0 + ∫ s in (0 : ℝ)..t, (modeCLM A (uRep s) (y s) + forcing s) := fun t ht ↦ by
        have hi_rep : IntervalIntegrable (fun s ↦ modeCLM A (uRep s) (WithLp.toLp 2 (xRep s)))
            volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (hf₂_int.mono_set (Icc_subset_Icc_right ht.2))
        have hi_eps : IntervalIntegrable (fun s ↦ modeCLM A (uε s) (WithLp.toLp 2 (xε s)))
            volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((hcar.integrableOn_comp hxε_E_cont).mono_set (Icc_subset_Icc_right ht.2))
        have hcongr : ∀ s, modeCLM A (uRep s) (y s) + forcing s =
            modeCLM A (uε s) (WithLp.toLp 2 (xε s)) -
              modeCLM A (uRep s) (WithLp.toLp 2 (xRep s)) := fun s ↦ by
          simp only [y, forcing, map_sub, sub_apply]; abel
        simp_rw [hcongr]
        rw [hy0_zero, zero_add, intervalIntegral.integral_sub hi_eps hi_rep]
        dsimp only [y]; rw [hxε_E_eq t ht, hxRep_E_eq t ht]; abel
      have hadj := ODE.inner_adjoint_sub_eq_integral (A := fun s ↦ modeCLM A (uRep s))
        (v := forcing) (g := 0) hT.le hM_uRep_sm.aestronglyMeasurable hM_uRep_int hforc_int
        integrableOn_zero hy_cont hpE_cont hy_eq fun t ht ↦ by rw [hpE_T]; exact hpE_eq t ht
      simp only [hy0_zero, inner_zero_right, Pi.zero_apply, inner_zero_left, sub_zero] at hadj
      have hfn_int : IntervalIntegrable (fun s ↦ inner ℝ (pE s) (forcing s)) volume 0 T := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ?_
        have hm := aestronglyMeasurable_inner
          (hpE_cont.aestronglyMeasurable measurableSet_Icc) hforc_int.1
        refine (hforc_int.norm.const_mul Mp').mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hMp s hs).trans (le_max_left Mp 0)) (norm_nonneg _))
      have hinner_0T : (∫ s in (0 : ℝ)..T, inner ℝ (pE s) (forcing s)) =
          ∫ s in (τ - ε)..τ, inner ℝ (pE s) ((modeCLM A v - modeCLM A (uRep s))
            (WithLp.toLp 2 (xε s))) := by
        rw [integral_eq_subinterval_of_support_Ioc hτε0 hτετ hτ.2.le hfn_int fun s hs ↦ by
          have hu_s : uε s = uRep s := by dsimp only [uε]; split_ifs; rfl
          simp [forcing, hu_s]]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hτετ] at hs
        have hu_s : uε s = v := by dsimp only [uε]; split_ifs <;> [rfl; contradiction]
        simp [forcing, hu_s]
      rw [hinner_0T] at hadj
      have hterm_diff : terminalCost Q (xε T) - terminalCost Q (xRep T) =
          -inner ℝ (pE T) (y T) + terminalCost Q (xε T - xRep T) := by
        rw [terminalCost_sub_eq Q (xRep T) (xε T)]
        congr 1
        have h1 : pE T = -WithLp.toLp 2 ((Q + Qᵀ) *ᵥ xRep T) := by
          rw [hpE_T]; simp only [pE_T, hxT_eq]
        have h2 : y T = WithLp.toLp 2 (xε T - xRep T) := by simp [y]
        rw [h1, h2, inner_neg_left, neg_neg, EuclideanSpace.inner_toLp_toLp, star_trivial,
          dotProduct_comm]
      have hquad_term : terminalCost Q (xε T - xRep T) ≤ ‖Q_CLM‖ * Kx ^ 2 * ε ^ 2 := by
        let dE := WithLp.toLp 2 (xε T - xRep T)
        have hdot : terminalCost Q (xε T - xRep T) = inner ℝ dE (Q_CLM dE) := by
          rw [terminalCost_apply]; exact (Matrix.inner_toEuclideanCLM Q dE dE).symm
        have hd_bound : ‖dE‖ ≤ Kx * ε := by
          simpa [dE] using hx_diff_bound T (right_mem_Icc.mpr hT.le)
        rw [hdot]
        calc inner ℝ dE (Q_CLM dE)
          _ ≤ |inner ℝ dE (Q_CLM dE)| := le_abs_self _
          _ ≤ ‖dE‖ * ‖Q_CLM dE‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖dE‖ * (‖Q_CLM‖ * ‖dE‖) :=
              mul_le_mul_of_nonneg_left (Q_CLM.le_opNorm dE) (norm_nonneg _)
          _ = ‖Q_CLM‖ * ‖dE‖ ^ 2 := by ring
          _ ≤ ‖Q_CLM‖ * (Kx * ε) ^ 2 := by gcongr
          _ = ‖Q_CLM‖ * Kx ^ 2 * ε ^ 2 := by ring
      have hreg_diff : regularizationTerm T ψ uε - regularizationTerm T ψ uRep =
          ε * ψ v - ∫ s in (τ - ε)..τ, g₂ s := by
        rw [regularizationTerm_def, regularizationTerm_def, ← intervalIntegral.integral_sub
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr huε_psi_int) hg₂_int]
        have hfn2_int : IntervalIntegrable (fun s ↦ ψ (uε s) - g₂ s) volume 0 T :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr huε_psi_int).sub hg₂_int
        rw [integral_eq_subinterval_of_support_Ioc hτε0 hτετ hτ.2.le hfn2_int fun s hs ↦ by
          have hu_s : uε s = uRep s := by dsimp only [uε]; split_ifs; rfl
          simp [g₂, hu_s]]
        have hcongr : ∀ᵐ s, s ∈ uIoc (τ - ε) τ → ψ (uε s) - g₂ s = ψ v - g₂ s :=
          Eventually.of_forall fun s hs ↦ by
            rw [uIoc_of_le hτετ] at hs
            have hu_s : uε s = v := by dsimp only [uε]; split_ifs <;> [rfl; contradiction]
            simp [hu_s]
        rw [intervalIntegral.integral_congr_ae hcongr,
          intervalIntegral.integral_sub intervalIntegrable_const (hg₂_int.mono_set hI_sub),
          intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul]
      have hrem_pt : ∀ s ∈ Icc (τ - ε) τ,
          ‖inner ℝ (pE s) ((modeCLM A v - modeCLM A (uRep s)) (y s))‖ ≤
            Mp' * (2 * B) * (Kx * ε) := fun s hs ↦ by
        have hs_Icc : s ∈ Icc 0 T := ⟨hτε0.trans hs.1, hs.2.trans hτ.2.le⟩
        have h1 : ‖modeCLM A v - modeCLM A (uRep s)‖ ≤ 2 * B :=
          (norm_sub_le _ _).trans
            (by linarith [norm_modeCLM_le A hv, norm_modeCLM_le A (huRep_mem s)])
        calc ‖inner ℝ (pE s) ((modeCLM A v - modeCLM A (uRep s)) (y s))‖
          _ ≤ ‖pE s‖ * ‖(modeCLM A v - modeCLM A (uRep s)) (y s)‖ := abs_real_inner_le_norm _ _
          _ ≤ Mp' * ((2 * B) * (Kx * ε)) := mul_le_mul ((hMp s hs_Icc).trans (le_max_left Mp 0))
              (((modeCLM A v - modeCLM A (uRep s)).le_opNorm _).trans
                (mul_le_mul h1 (hx_diff_bound s hs_Icc) (norm_nonneg _) (by positivity)))
              (norm_nonneg _) hMp'_nn
          _ = Mp' * (2 * B) * (Kx * ε) := by ring
      have hsub_y : IntervalIntegrable
          (fun s ↦ inner ℝ (pE s) ((modeCLM A v - modeCLM A (uRep s)) (y s)))
          volume (τ - ε) τ := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hτετ).mpr ?_
        have hI : Icc (τ - ε) τ ⊆ Icc 0 T := Icc_subset_Icc hτε0 hτ.2.le
        have hm := aestronglyMeasurable_inner (μ := volume.restrict (Icc (τ - ε) τ))
          ((hpE_cont.mono hI).aestronglyMeasurable measurableSet_Icc)
          (aestronglyMeasurable_clm_apply
            ((aestronglyMeasurable_const (b := modeCLM A v)).sub
              (hM_uRep_sm.aestronglyMeasurable.mono_measure (Measure.restrict_mono hI le_rfl)))
            ((hy_cont.mono hI).aestronglyMeasurable measurableSet_Icc))
        refine (integrableOn_const (C := Mp' * (2 * B) * (Kx * ε))
          (hs := measure_Icc_lt_top.ne)).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hrem_pt s hs
      have hquad_rem : -(∫ s in (τ - ε)..τ,
          inner ℝ (pE s) ((modeCLM A v - modeCLM A (uRep s)) (y s))) ≤
          Mp' * (2 * B) * Kx * ε ^ 2 := by
        calc -(∫ s in (τ - ε)..τ, inner ℝ (pE s) ((modeCLM A v - modeCLM A (uRep s)) (y s)))
          _ ≤ ‖∫ s in (τ - ε)..τ, inner ℝ (pE s) ((modeCLM A v - modeCLM A (uRep s)) (y s))‖ :=
              neg_le_abs _
          _ ≤ ∫ s in (τ - ε)..τ, (Mp' * (2 * B) * (Kx * ε)) :=
              intervalIntegral.norm_integral_le_of_norm_le hτετ
                (Eventually.of_forall fun s hs ↦ hrem_pt s ⟨hs.1.le, hs.2⟩)
                intervalIntegrable_const
          _ = Mp' * (2 * B) * Kx * ε ^ 2 := by
              rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul]; ring
      have hsplit_inner :
          (∫ s in (τ - ε)..τ,
            inner ℝ (pE s) ((modeCLM A v - modeCLM A (uRep s)) (WithLp.toLp 2 (xε s)))) =
          (∫ s in (τ - ε)..τ, hv_func s) - (∫ s in (τ - ε)..τ, g₁ s) +
            ∫ s in (τ - ε)..τ, inner ℝ (pE s) ((modeCLM A v - modeCLM A (uRep s)) (y s)) := by
        have hsub_v := hv_int.mono_set hI_sub
        have hsub_1 := hg₁_int.mono_set hI_sub
        rw [← intervalIntegral.integral_sub hsub_v hsub_1,
          ← intervalIntegral.integral_add (hsub_v.sub hsub_1) hsub_y]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hdecomp : WithLp.toLp 2 (xε s) = WithLp.toLp 2 (xRep s) + y s := by simp [y]
        rw [hdecomp, map_add, inner_add_right, sub_apply, inner_sub_right]
      have hcost_nonneg : 0 ≤ relaxedCost A Q ξ T lam ψ uε - relaxedCost A Q ξ T lam ψ uRep := by
        rw [← hcost_uRep_eq]; exact sub_nonneg.mpr (huOpt.2 uε huε_adm)
      rw [relaxedCost_def, relaxedCost_def, controlTerminalCost_def, controlTerminalCost_def]
        at hcost_nonneg
      change 0 ≤ (terminalCost Q (xε T) + lam * regularizationTerm T ψ uε) -
        (terminalCost Q (xRep T) + lam * regularizationTerm T ψ uRep) at hcost_nonneg
      have hcomb : 0 ≤ -inner ℝ (pE T) (y T) + terminalCost Q (xε T - xRep T) +
          lam * (ε * ψ v - ∫ s in (τ - ε)..τ, g₂ s) := by
        rw [← hterm_diff, ← hreg_diff]; linarith
      rw [hadj, hsplit_inner] at hcomb
      have hraw : (∫ s in (τ - ε)..τ, hv_func s) - lam * (ε * ψ v) ≤
          (∫ s in (τ - ε)..τ, g₁ s) - lam * (∫ s in (τ - ε)..τ, g₂ s) + C_err * ε ^ 2 := by
        dsimp only [C_err]; linarith
      have hmul := mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hε0.le)
      have heq_l : ε⁻¹ * ((∫ s in (τ - ε)..τ, hv_func s) - lam * (ε * ψ v)) =
          (ε⁻¹ * ∫ s in (τ - ε)..τ, hv_func s) - lam * ψ v := by field_simp [hε0.ne']
      have heq_r : ε⁻¹ * ((∫ s in (τ - ε)..τ, g₁ s) - lam * (∫ s in (τ - ε)..τ, g₂ s) +
          C_err * ε ^ 2) =
          (ε⁻¹ * ∫ s in (τ - ε)..τ, g₁ s) - lam * (ε⁻¹ * ∫ s in (τ - ε)..τ, g₂ s) +
            C_err * ε := by field_simp [hε0.ne']
      rwa [heq_l, heq_r] at hmul
    have hpt_ineq : hv_func τ - lam * ψ v ≤ g₁ τ - lam * g₂ τ :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev_ineq
    have hrewrite : ∀ w : Fin N → ℝ,
        modeMaxObjective (fun i ↦ p τ ⬝ᵥ A i *ᵥ xRep τ) lam ψComp w =
          inner ℝ (pE τ) (modeCLM A w (WithLp.toLp 2 (xRep τ))) - lam * ψ w := by
      intro w
      rw [modeMaxObjective_eq_sum_sub hψ, modeCLM_toLp, EuclideanSpace.inner_toLp_toLp,
        star_trivial, dotProduct_comm, plantPhi_mulVec]
      congr 1; dsimp only [p]; rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, smul_eq_mul, mul_comm]
    rw [hrewrite v, hrewrite (uRep τ)]; exact hpt_ineq
  refine ⟨p, hp_ac, hp_T, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne_0 : ∀ᵐ τ : ℝ, τ ≠ 0 := by simp [ae_iff, measure_singleton]
  have hne_T : ∀ᵐ τ : ℝ, τ ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_u,
    hg₁_int.ae_hasDerivAt_integral, hg₂_int.ae_hasDerivAt_integral, hne_0, hne_T]
    with τ hτ_u hd₁ hd₂ hτ0 hτT hτ_Icc
  have hτ_Ioo : τ ∈ Ioo 0 T := ⟨hτ_Icc.1.lt_of_ne' hτ0, hτ_Icc.2.lt_of_ne hτT⟩
  have hτ_uIcc : τ ∈ uIcc 0 T := uIcc_of_le hT.le ▸ hτ_Icc
  have h_uEq : uStar τ = uRep τ := hτ_u hτ_Icc
  have h_xEq : xStar τ = xRep τ := hx_eqOn hτ_Icc
  refine ⟨h_uEq ▸ huRep_mem τ, fun u hu ↦ ?_⟩
  rw [h_xEq, h_uEq]
  exact hneedle_ineq τ hτ_Ioo (hd₁ hτ_uIcc 0 left_mem_uIcc) (hd₂ hτ_uIcc 0 left_mem_uIcc) u hu

/-! ### Discreteness Lemma and Relaxation Validity Theorem -/

/-- Almost-everywhere one-hot characterization of optimal relaxed controls on `[0, T]` under
`0 < T`, `0 < λ`, and `IsDiscretenessPromoting ψ`. -/
theorem ae_isOneHotVec_of_isOptimalRelaxedControl {n N : ℕ} [NeZero N]
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {T lam : ℝ} {ψ : (Fin N → ℝ) → ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hψ : IsDiscretenessPromoting ψ)
    {uStar : ℝ → Fin N → ℝ} (hOpt : IsOptimalRelaxedControl A Q ξ T lam ψ uStar) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), IsOneHotVec (uStar t) := by
  obtain ⟨ψComp, hψw⟩ := (isDiscretenessPromoting_iff ψ).mp hψ
  obtain ⟨p, -, -, hp_max⟩ := exists_costate_ae_maximizes_modeMaxObjective hT hlam hψw hOpt
  filter_upwards [hp_max] with t ⟨ht_mem, ht_max⟩
  exact isOneHotVec_of_max_modeMaxObjective hψw hlam ht_mem ht_max

/-- Every optimal relaxed control for Problem 3 is an admissible one-hot control for Problem 2. -/
theorem isOneHotControl_of_isOptimalRelaxedControl {n N : ℕ} [NeZero N]
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {T lam : ℝ} {ψ : (Fin N → ℝ) → ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hψ : IsDiscretenessPromoting ψ)
    {uStar : ℝ → Fin N → ℝ} (hOpt : IsOptimalRelaxedControl A Q ξ T lam ψ uStar) :
    IsOneHotControl T uStar :=
  (isOneHotControl_iff T uStar).mpr
    ⟨((isRelaxedAdmissible_iff T ψ uStar).mp
      ((isOptimalRelaxedControl_iff A Q ξ T lam ψ uStar).mp hOpt).1).1,
      ae_isOneHotVec_of_isOptimalRelaxedControl hT hlam hψ hOpt⟩

/-- The regularization term `Ω(u*)` vanishes for any optimal relaxed control `u*`. -/
theorem regularizationTerm_eq_zero_of_isOptimalRelaxedControl {n N : ℕ} [NeZero N]
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {T lam : ℝ} {ψ : (Fin N → ℝ) → ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hψ : IsDiscretenessPromoting ψ)
    {uStar : ℝ → Fin N → ℝ} (hOpt : IsOptimalRelaxedControl A Q ξ T lam ψ uStar) :
    regularizationTerm T ψ uStar = 0 :=
  (isOneHotControl_of_isOptimalRelaxedControl hT hlam hψ hOpt).regularizationTerm_eq_zero
    hT.le hψ.apply_single_eq_zero

/-- For any optimal relaxed control `u*`, the regularized cost `J_λ(u*)` equals the terminal
state cost `J(u*)`. -/
theorem relaxedCost_eq_controlTerminalCost_of_isOptimalRelaxedControl {n N : ℕ} [NeZero N]
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {T lam : ℝ} {ψ : (Fin N → ℝ) → ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hψ : IsDiscretenessPromoting ψ)
    {uStar : ℝ → Fin N → ℝ} (hOpt : IsOptimalRelaxedControl A Q ξ T lam ψ uStar) :
    relaxedCost A Q ξ T lam ψ uStar = controlTerminalCost A Q ξ T uStar := by
  rw [relaxedCost_def,
    regularizationTerm_eq_zero_of_isOptimalRelaxedControl hT hlam hψ hOpt, mul_zero, add_zero]

/-- **Relaxation Validity Theorem (One-Hot Formulation)**: under `0 < T`, `0 < λ`, and
`IsDiscretenessPromoting ψ`, any optimal solution `u*` to Problem 3 is an optimal solution to
Problem 2. -/
theorem isOptimalOneHotControl_of_isOptimalRelaxedControl {n N : ℕ} [NeZero N]
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {T lam : ℝ} {ψ : (Fin N → ℝ) → ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hψ : IsDiscretenessPromoting ψ)
    {uStar : ℝ → Fin N → ℝ} (hOpt : IsOptimalRelaxedControl A Q ξ T lam ψ uStar) :
    IsOptimalOneHotControl A Q ξ T uStar := by
  refine (isOptimalOneHotControl_iff A Q ξ T uStar).mpr
    ⟨isOneHotControl_of_isOptimalRelaxedControl hT hlam hψ hOpt, fun u hu ↦ ?_⟩
  have hle := ((isOptimalRelaxedControl_iff A Q ξ T lam ψ uStar).mp hOpt).2 u
    (hu.isRelaxedAdmissible hψ.apply_single_eq_zero)
  rw [relaxedCost_eq_controlTerminalCost_of_isOptimalRelaxedControl hT hlam hψ hOpt,
    relaxedCost_def, hu.regularizationTerm_eq_zero hT.le hψ.apply_single_eq_zero,
    mul_zero, add_zero] at hle
  exact hle

/-- **Relaxation Validity Theorem (Switching Signal Formulation)**: under `0 < T`, `0 < λ`, and
`IsDiscretenessPromoting ψ`, decoding any optimal relaxed control `u*` via `signalOfOneHotControl`
yields an optimal switching signal for Problem 1. -/
theorem isOptimalSwitchingSignal_of_isOptimalRelaxedControl {n N : ℕ} [NeZero N]
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {T lam : ℝ} {ψ : (Fin N → ℝ) → ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hψ : IsDiscretenessPromoting ψ)
    {uStar : ℝ → Fin N → ℝ} (hOpt : IsOptimalRelaxedControl A Q ξ T lam ψ uStar) :
    IsOptimalSwitchingSignal A Q ξ T (signalOfOneHotControl uStar) :=
  isOptimalSwitchingSignal_signalOfOneHotControl
    (isOptimalOneHotControl_of_isOptimalRelaxedControl hT hlam hψ hOpt)

/-- Equality of optimal terminal costs between any optimal relaxed control `u*` and any optimal
one-hot control `v*`. -/
theorem controlTerminalCost_eq_of_isOptimalRelaxedControl_of_isOptimalOneHotControl
    {n N : ℕ} [NeZero N] {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {ξ : Fin n → ℝ} {T lam : ℝ} {ψ : (Fin N → ℝ) → ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hψ : IsDiscretenessPromoting ψ)
    {uStar vStar : ℝ → Fin N → ℝ}
    (huStar : IsOptimalRelaxedControl A Q ξ T lam ψ uStar)
    (hvStar : IsOptimalOneHotControl A Q ξ T vStar) :
    controlTerminalCost A Q ξ T uStar = controlTerminalCost A Q ξ T vStar := by
  have hu_oh := isOptimalOneHotControl_of_isOptimalRelaxedControl hT hlam hψ huStar
  have hv_opt := (isOptimalOneHotControl_iff A Q ξ T vStar).mp hvStar
  exact le_antisymm (((isOptimalOneHotControl_iff A Q ξ T uStar).mp hu_oh).2 vStar hv_opt.1)
    (hv_opt.2 uStar ((isOptimalOneHotControl_iff A Q ξ T uStar).mp hu_oh).1)

/-! ### Planar Unstable Switching Witness (`n = 2, N = 2`) and Sharpness at `λ = 0` -/

/-- Planar unstable two-mode switched family `A₀ = diag(-2, 1)`, `A₁ = diag(1, -2)`. -/
@[expose] def witnessSwitchA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.diagonal ![-2, 1], Matrix.diagonal ![1, -2]]

/-- Definitional unfolding of `witnessSwitchA`. -/
theorem witnessSwitchA_def :
    witnessSwitchA = ![Matrix.diagonal ![-2, 1], Matrix.diagonal ![1, -2]] := rfl

@[simp, grind =]
theorem witnessSwitchA_zero : witnessSwitchA 0 = Matrix.diagonal ![-2, 1] := rfl

@[simp, grind =]
theorem witnessSwitchA_one : witnessSwitchA 1 = Matrix.diagonal ![1, -2] := rfl

/-- Initial state `[1, 1]ᵀ` for the planar unstable switching witness. -/
@[expose] def witnessSwitchInit : Fin 2 → ℝ := ![1, 1]

/-- Definitional unfolding of `witnessSwitchInit`. -/
theorem witnessSwitchInit_def : witnessSwitchInit = ![1, 1] := rfl

@[simp, grind =]
theorem witnessSwitchInit_zero : witnessSwitchInit 0 = 1 := rfl

@[simp, grind =]
theorem witnessSwitchInit_one : witnessSwitchInit 1 = 1 := rfl

/-- Symmetric bang-bang switching control spending `t ∈ [0, 1/2)` in mode `0` and `t ∈ [1/2, 1]`
in mode `1`. -/
@[expose] noncomputable def witnessBangBangControl (t : ℝ) : Fin 2 → ℝ :=
  if t < (1 / 2 : ℝ) then Pi.single 0 1 else Pi.single 1 1

/-- Definitional unfolding of `witnessBangBangControl`. -/
theorem witnessBangBangControl_def :
    witnessBangBangControl =
      fun t : ℝ ↦ if t < (1 / 2 : ℝ) then Pi.single 0 1 else Pi.single 1 1 := rfl

@[simp, grind =]
theorem witnessBangBangControl_apply (t : ℝ) :
    witnessBangBangControl t =
      if t < (1 / 2 : ℝ) then Pi.single 0 1 else Pi.single 1 1 := rfl

/-- Both subsystems `witnessSwitchA 0` and `witnessSwitchA 1` have negative determinant `-2 < 0`. -/
theorem witnessSwitchA_det (i : Fin 2) : (witnessSwitchA i).det = -2 := by
  fin_cases i
  · change (witnessSwitchA 0).det = -2
    rw [witnessSwitchA_zero, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  · change (witnessSwitchA 1).det = -2
    rw [witnessSwitchA_one, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num

private lemma vec2_eq_add_single (a b : ℝ) :
    (![a, b] : Fin 2 → ℝ) = a • Pi.single 0 1 + b • Pi.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma ac_vec2 {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : AbsolutelyContinuousOnInterval f₁ a b)
    (h₂ : AbsolutelyContinuousOnInterval f₂ a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (![f₁ t, f₂ t] : Fin 2 → ℝ)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at h₁ h₂ ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hE₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hE₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hE hsum ↦ ?_⟩
  have h1 := hE₁ E hE (hsum.trans_le (min_le_left δ₁ δ₂))
  have h2 := hE₂ E hE (hsum.trans_le (min_le_right δ₁ δ₂))
  have hle : ∑ i ∈ Finset.range E.1,
      dist (![f₁ (E.2 i).1, f₂ (E.2 i).1] : Fin 2 → ℝ) ![f₁ (E.2 i).2, f₂ (E.2 i).2] ≤
      (∑ i ∈ Finset.range E.1, dist (f₁ (E.2 i).1) (f₁ (E.2 i).2)) +
      (∑ i ∈ Finset.range E.1, dist (f₂ (E.2 i).1) (f₂ (E.2 i).2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k; fin_cases k
    · simp [dist_eq_norm]
    · simp [dist_eq_norm]
  linarith [hle, h1, h2]

private lemma controlTrajectory_witnessSwitchA_eqOn {u : ℝ → Fin 2 → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 1)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 1), u t ∈ relaxedControlSet 2) :
    let β₁ : ℝ → ℝ := fun s ↦ 1 - 3 * u s 0
    let β₂ : ℝ → ℝ := fun s ↦ 3 * u s 0 - 2
    EqOn (controlTrajectory witnessSwitchA witnessSwitchInit 1 u)
      (fun t ↦ ![Real.exp (∫ s in (0 : ℝ)..t, β₁ s),
        Real.exp (∫ s in (0 : ℝ)..t, β₂ s)]) (Icc 0 1) := by
  intro β₁ β₂
  have hu_int : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 1) :=
    integrableOn_norm_of_ae_mem_relaxedControlSet hu_meas hu_mem
  have hu0_meas : AEStronglyMeasurable (fun s ↦ u s 0) (volume.restrict (Icc 0 1)) :=
    (continuous_apply 0).comp_aestronglyMeasurable hu_meas
  have hβ₁_int : IntervalIntegrable β₁ volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ?_
    refine (integrableOn_const (C := (4 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      (aestronglyMeasurable_const.sub (hu0_meas.const_mul 3)) ?_
    filter_upwards [hu_mem] with s hs
    have hs0 := (mem_relaxedControlSet_iff.mp hs).1 0
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs0.1, hs0.2]
  have hβ₂_int : IntervalIntegrable β₂ volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ?_
    refine (integrableOn_const (C := (5 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      ((hu0_meas.const_mul 3).sub aestronglyMeasurable_const) ?_
    filter_upwards [hu_mem] with s hs
    have hs0 := (mem_relaxedControlSet_iff.mp hs).1 0
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs0.1, hs0.2]
  let B₁ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, β₁ s
  let B₂ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, β₂ s
  let x₁ : ℝ → ℝ := fun t ↦ Real.exp (B₁ t)
  let x₂ : ℝ → ℝ := fun t ↦ Real.exp (B₂ t)
  let xCand : ℝ → Fin 2 → ℝ := fun t ↦ ![x₁ t, x₂ t]
  have hx₁_ac : AbsolutelyContinuousOnInterval x₁ 0 1 :=
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt (φ := Real.exp) (γ := B₁)
      (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hβ₁_int left_mem_uIcc)
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hx₂_ac : AbsolutelyContinuousOnInterval x₂ 0 1 :=
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt (φ := Real.exp) (γ := B₂)
      (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hβ₂_int left_mem_uIcc)
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hxCand_ac : AbsolutelyContinuousOnInterval xCand 0 1 := ac_vec2 hx₁_ac hx₂_ac
  have hxCand_0 : xCand 0 = witnessSwitchInit := by
    ext i; fin_cases i <;> simp [xCand, x₁, x₂, B₁, B₂]
  have hxCand_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 1),
      HasDerivAt xCand (plantPhi witnessSwitchA (xCand t) *ᵥ u t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_mem,
      hβ₁_int.ae_hasDerivAt_integral, hβ₂_int.ae_hasDerivAt_integral]
      with t ht_mem hd₁ hd₂ ht_Icc
    have ht_u : t ∈ uIcc (0 : ℝ) 1 := uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht_Icc
    have hdx₁ : HasDerivAt x₁ (x₁ t * β₁ t) t := (hd₁ ht_u 0 left_mem_uIcc).exp
    have hdx₂ : HasDerivAt x₂ (x₂ t * β₂ t) t := (hd₂ ht_u 0 left_mem_uIcc).exp
    have hsum_u : u t 0 + u t 1 = 1 := by
      simpa [Fin.sum_univ_two] using (mem_relaxedControlSet_iff.mp (ht_mem ht_Icc)).2
    have hvec_eq : (x₁ t * β₁ t) • (Pi.single 0 1 : Fin 2 → ℝ) +
        (x₂ t * β₂ t) • (Pi.single 1 1 : Fin 2 → ℝ) =
        plantPhi witnessSwitchA (xCand t) *ᵥ u t := by
      ext i; rw [plantPhi_mulVec]
      have hu1 : u t 1 = 1 - u t 0 := by linarith
      fin_cases i <;> dsimp
      · simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_two,
          witnessSwitchA_zero, witnessSwitchA_one, Matrix.mulVec_diagonal, xCand, β₁]
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), hu1]
        simp only [mul_one, mul_zero, add_zero, Matrix.cons_val_zero]; ring
      · simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_two,
          witnessSwitchA_zero, witnessSwitchA_one, Matrix.mulVec_diagonal, xCand, β₂]
        rw [Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.single_eq_same, hu1]
        simp only [mul_zero, mul_one, zero_add, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have hx_eq : xCand =
        fun t ↦ x₁ t • (Pi.single 0 1 : Fin 2 → ℝ) + x₂ t • (Pi.single 1 1 : Fin 2 → ℝ) :=
      funext fun t ↦ vec2_eq_add_single (x₁ t) (x₂ t)
    rw [← hvec_eq, hx_eq]
    exact (hdx₁.smul_const _).add (hdx₂.smul_const _)
  have hxCand_traj : IsControlTrajectory witnessSwitchA witnessSwitchInit 1 u xCand :=
    (isControlTrajectory_iff_ac_ae_hasDerivAt zero_le_one hu_meas hu_int).mpr
      ⟨hxCand_ac, hxCand_0, hxCand_deriv⟩
  exact (eqOn_controlTrajectory_of_isControlTrajectory zero_le_one hu_meas hu_int hxCand_traj).symm

/-- Exact terminal state formula `x(u; 1) = [exp(1 - 3α), exp(3α - 2)]ᵀ` for any relaxed control
`u` on `[0, 1]`, where `α = ∫ t in 0..1, u t 0`. -/
theorem controlTrajectory_witnessSwitchA_end {u : ℝ → Fin 2 → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 1)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 1), u t ∈ relaxedControlSet 2) :
    let α := ∫ t in (0 : ℝ)..1, u t 0
    controlTrajectory witnessSwitchA witnessSwitchInit 1 u 1 =
      ![Real.exp (1 - 3 * α), Real.exp (3 * α - 2)] := by
  intro α
  have hu0_int : IntervalIntegrable (fun s ↦ u s 0) volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ?_
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      ((continuous_apply 0).comp_aestronglyMeasurable hu_meas) ?_
    filter_upwards [hu_mem] with s hs
    have hs0 := (mem_relaxedControlSet_iff.mp hs).1 0
    rw [Real.norm_eq_abs, abs_of_nonneg hs0.1]; exact hs0.2
  have h1 := controlTrajectory_witnessSwitchA_eqOn hu_meas hu_mem (right_mem_Icc.mpr zero_le_one)
  have hB₁ : (∫ s in (0 : ℝ)..1, (1 - 3 * u s 0)) = 1 - 3 * α := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hu0_int.const_mul 3),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]; simp [α]
  have hB₂ : (∫ s in (0 : ℝ)..1, (3 * u s 0 - 2)) = 3 * α - 2 := by
    rw [intervalIntegral.integral_sub (hu0_int.const_mul 3) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]; simp [α]
  simpa only [hB₁, hB₂] using h1

/-- Exact terminal cost formula `J(u) = exp(2 - 6α) + exp(6α - 4)` with `Q = I` for any relaxed
control `u` on `[0, 1]`. -/
theorem controlTerminalCost_witnessSwitchA_eq {u : ℝ → Fin 2 → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 1)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 1), u t ∈ relaxedControlSet 2) :
    let α := ∫ t in (0 : ℝ)..1, u t 0
    controlTerminalCost witnessSwitchA 1 witnessSwitchInit 1 u =
      Real.exp (2 - 6 * α) + Real.exp (6 * α - 4) := by
  intro α
  rw [controlTerminalCost_def, terminalCost_apply, Matrix.one_mulVec,
    controlTrajectory_witnessSwitchA_end hu_meas hu_mem]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Real.exp_add]
  change Real.exp (1 - 3 * α + (1 - 3 * α)) + Real.exp (3 * α - 2 + (3 * α - 2)) =
    Real.exp (2 - 6 * α) + Real.exp (6 * α - 4)
  congr 1 <;> [congr 1; congr 1] <;> ring

/-- Sharp lower bound `2 * exp (-1) ≤ controlTerminalCost witnessSwitchA 1 witnessSwitchInit 1 u`
across all relaxed controls `u` on `[0, 1]`. -/
theorem two_mul_exp_neg_one_le_controlTerminalCost_witnessSwitchA {u : ℝ → Fin 2 → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 1)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 1), u t ∈ relaxedControlSet 2) :
    2 * Real.exp (-1) ≤ controlTerminalCost witnessSwitchA 1 witnessSwitchInit 1 u := by
  rw [controlTerminalCost_witnessSwitchA_eq hu_meas hu_mem]
  let α := ∫ t in (0 : ℝ)..1, u t 0
  have hsq := sq_nonneg (Real.exp (1 - 3 * α) - Real.exp (3 * α - 2))
  have h1 : Real.exp (2 - 6 * α) = Real.exp (1 - 3 * α) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (6 * α - 4) = Real.exp (3 * α - 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hprod : Real.exp (1 - 3 * α) * Real.exp (3 * α - 2) = Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]; nlinarith [hprod]

private lemma two_mul_exp_neg_one_lt_exp_two : 2 * Real.exp (-1) < Real.exp 2 := by
  have hm1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_lt_exp one_ne_zero
  have h2e : (2 : ℝ) < Real.exp 2 := by
    calc (2 : ℝ) < 2 * 2 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := mul_lt_mul' h2_lt_e.le h2_lt_e zero_le_two (by linarith)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  linarith

/-- Constant mode `0` fails to stabilize `witnessSwitchInit`: coordinate `1` reaches `exp 1 > 1`
and its switched cost strictly exceeds `2 * exp (-1)`. -/
theorem switchedTrajectory_witness_const_zero :
    switchedTrajectory witnessSwitchA witnessSwitchInit 1 (fun _ ↦ 0) 1 1 = Real.exp 1 ∧
      1 < switchedTrajectory witnessSwitchA witnessSwitchInit 1 (fun _ ↦ 0) 1 1 ∧
      2 * Real.exp (-1) < switchedCost witnessSwitchA 1 witnessSwitchInit 1 (fun _ ↦ 0) := by
  let σ : ℝ → Fin 2 := fun _ ↦ 0
  have hσ : IsSwitchingSignal 1 σ := (isSwitchingSignal_iff 1 σ).mpr aemeasurable_const
  have hu_meas := hσ.aestronglyMeasurable_oneHotOfSignal
  have hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 1), oneHotOfSignal σ t ∈ relaxedControlSet 2 :=
    Eventually.of_forall fun t ↦ (isOneHotVec_oneHotOfSignal σ t).mem_relaxedControlSet
  have hα : (∫ t in (0 : ℝ)..1, oneHotOfSignal σ t 0) = 1 := by simp [σ, oneHotOfSignal_apply]
  have hend : switchedTrajectory witnessSwitchA witnessSwitchInit 1 σ 1 =
      ![Real.exp (-2), Real.exp 1] := by
    rw [switchedTrajectory_def, controlTrajectory_witnessSwitchA_end hu_meas hu_mem, hα]; norm_num
  have hc1 : switchedTrajectory witnessSwitchA witnessSwitchInit 1 σ 1 1 = Real.exp 1 := by
    simp [hend]
  have hcost : switchedCost witnessSwitchA 1 witnessSwitchInit 1 σ =
      Real.exp (-4) + Real.exp 2 := by
    rw [← controlTerminalCost_oneHotOfSignal,
      controlTerminalCost_witnessSwitchA_eq hu_meas hu_mem, hα]; norm_num
  exact ⟨hc1, hc1 ▸ Real.one_lt_exp_iff.mpr one_pos,
    by rw [hcost]; linarith [Real.exp_pos (-4), two_mul_exp_neg_one_lt_exp_two]⟩

/-- Constant mode `1` fails to stabilize `witnessSwitchInit`: coordinate `0` reaches `exp 1 > 1`
and its switched cost strictly exceeds `2 * exp (-1)`. -/
theorem switchedTrajectory_witness_const_one :
    switchedTrajectory witnessSwitchA witnessSwitchInit 1 (fun _ ↦ 1) 1 0 = Real.exp 1 ∧
      1 < switchedTrajectory witnessSwitchA witnessSwitchInit 1 (fun _ ↦ 1) 1 0 ∧
      2 * Real.exp (-1) < switchedCost witnessSwitchA 1 witnessSwitchInit 1 (fun _ ↦ 1) := by
  let σ : ℝ → Fin 2 := fun _ ↦ 1
  have hσ : IsSwitchingSignal 1 σ := (isSwitchingSignal_iff 1 σ).mpr aemeasurable_const
  have hu_meas := hσ.aestronglyMeasurable_oneHotOfSignal
  have hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 1), oneHotOfSignal σ t ∈ relaxedControlSet 2 :=
    Eventually.of_forall fun t ↦ (isOneHotVec_oneHotOfSignal σ t).mem_relaxedControlSet
  have hα : (∫ t in (0 : ℝ)..1, oneHotOfSignal σ t 0) = 0 := by simp [σ, oneHotOfSignal_apply]
  have hend : switchedTrajectory witnessSwitchA witnessSwitchInit 1 σ 1 =
      ![Real.exp 1, Real.exp (-2)] := by
    rw [switchedTrajectory_def, controlTrajectory_witnessSwitchA_end hu_meas hu_mem, hα]; norm_num
  have hc0 : switchedTrajectory witnessSwitchA witnessSwitchInit 1 σ 1 0 = Real.exp 1 := by
    simp [hend]
  have hcost : switchedCost witnessSwitchA 1 witnessSwitchInit 1 σ =
      Real.exp 2 + Real.exp (-4) := by
    rw [← controlTerminalCost_oneHotOfSignal,
      controlTerminalCost_witnessSwitchA_eq hu_meas hu_mem, hα]; norm_num
  exact ⟨hc0, hc0 ▸ Real.one_lt_exp_iff.mpr one_pos,
    by rw [hcost]; linarith [Real.exp_pos (-4), two_mul_exp_neg_one_lt_exp_two]⟩

/-- `witnessBangBangControl` is an admissible one-hot control on `[0, 1]`. -/
theorem isOneHotControl_witnessBangBangControl :
    IsOneHotControl 1 witnessBangBangControl := by
  refine (isOneHotControl_iff 1 witnessBangBangControl).mpr ⟨?_, Eventually.of_forall fun t ↦ ?_⟩
  · rw [witnessBangBangControl_def]
    exact (StronglyMeasurable.ite measurableSet_Iio stronglyMeasurable_const
      stronglyMeasurable_const).aestronglyMeasurable
  · rw [witnessBangBangControl_apply]
    split_ifs <;> [exact isOneHotVec_single 0; exact isOneHotVec_single 1]

/-- `witnessBangBangControl` is relaxed-admissible on `[0, 1]` for `l1MinusL2Psi`. -/
theorem isRelaxedAdmissible_witnessBangBangControl :
    IsRelaxedAdmissible 1 l1MinusL2Psi witnessBangBangControl :=
  isOneHotControl_witnessBangBangControl.isRelaxedAdmissible
    isDiscretenessPromoting_l1MinusL2Psi.apply_single_eq_zero

/-- The bang-bang control `witnessBangBangControl` attains the exact terminal cost
`2 * exp (-1)`. -/
theorem controlTerminalCost_witnessBangBangControl :
    controlTerminalCost witnessSwitchA 1 witnessSwitchInit 1 witnessBangBangControl =
      2 * Real.exp (-1) := by
  have hu := (isRelaxedAdmissible_iff 1 l1MinusL2Psi witnessBangBangControl).mp
    isRelaxedAdmissible_witnessBangBangControl
  have hu0_int : IntervalIntegrable (fun t ↦ witnessBangBangControl t 0) volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ?_
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      ((continuous_apply 0).comp_aestronglyMeasurable hu.1) ?_
    filter_upwards with t; rw [witnessBangBangControl_apply]; split_ifs <;> norm_num
  have hmid : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨by norm_num, by norm_num⟩
  have hα : (∫ t in (0 : ℝ)..1, witnessBangBangControl t 0) = 1 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hu0_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hmid))
      (hu0_int.mono_set (uIcc_subset_uIcc hmid right_mem_uIcc))]
    have hi1 : (∫ t in (0 : ℝ)..(1 / 2), witnessBangBangControl t 0) = 1 / 2 := by
      have hcongr : ∀ᵐ t, t ∈ uIoc (0 : ℝ) (1 / 2) → witnessBangBangControl t 0 = 1 := by
        have hne : ∀ᵐ t : ℝ, t ≠ (1 / 2 : ℝ) := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with t ht hmem
        rw [uIoc_of_le (by norm_num)] at hmem
        have hlt : t < (1 / 2 : ℝ) := hmem.2.lt_of_ne ht
        rw [witnessBangBangControl_apply]; split_ifs; · simp
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]; norm_num
    have hi2 : (∫ t in (1 / 2 : ℝ)..1, witnessBangBangControl t 0) = 0 := by
      have hcongr : ∀ᵐ t, t ∈ uIoc (1 / 2 : ℝ) 1 → witnessBangBangControl t 0 = 0 :=
        Eventually.of_forall fun t ht ↦ by
          rw [uIoc_of_le (by norm_num)] at ht
          have hge : ¬ t < (1 / 2 : ℝ) := not_lt.mpr ht.1.le
          rw [witnessBangBangControl_apply]; split_ifs; · simp
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]
    rw [hi1, hi2, add_zero]
  rw [controlTerminalCost_witnessSwitchA_eq hu.1 hu.2.1, hα]; norm_num; ring

/-- `witnessBangBangControl` is an optimal relaxed control for Problem 3 with `Q = I`, `T = 1`,
`λ = 1`, and `ψ = l1MinusL2Psi`. -/
theorem isOptimalRelaxedControl_witnessBangBangControl :
    IsOptimalRelaxedControl witnessSwitchA 1 witnessSwitchInit 1 1 l1MinusL2Psi
      witnessBangBangControl := by
  refine (isOptimalRelaxedControl_iff _ _ _ _ _ _ _).mpr
    ⟨isRelaxedAdmissible_witnessBangBangControl, fun u hu ↦ ?_⟩
  have hu_adm := (isRelaxedAdmissible_iff 1 l1MinusL2Psi u).mp hu
  have hreg_bb : regularizationTerm 1 l1MinusL2Psi witnessBangBangControl = 0 :=
    isOneHotControl_witnessBangBangControl.regularizationTerm_eq_zero zero_le_one
      isDiscretenessPromoting_l1MinusL2Psi.apply_single_eq_zero
  have hreg_u : 0 ≤ regularizationTerm 1 l1MinusL2Psi u := by
    rw [regularizationTerm_def]
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    filter_upwards [hu_adm.2.1] with t ht
    exact isDiscretenessPromoting_l1MinusL2Psi.nonneg_of_mem_relaxedControlSet ht
  rw [relaxedCost_def, relaxedCost_def, hreg_bb, controlTerminalCost_witnessBangBangControl,
    mul_zero, add_zero, one_mul]
  linarith [two_mul_exp_neg_one_le_controlTerminalCost_witnessSwitchA hu_adm.1 hu_adm.2.1]

/-- **Joint Intended-Domain Non-Vacuity Witness**: all standing and local hypotheses of Lemma 2
and Theorem 1 are simultaneously satisfied on the planar unstable two-mode switched system with
`Q = I` positive definite, `det A_i = -2 < 0`, non-stabilizing constant modes, `T = 1 > 0`,
`λ = 1 > 0`, `ψ = l1MinusL2Psi`, and bang-bang optimal control `witnessBangBangControl`. -/
theorem witness_joint_nonvacuity :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (∀ i : Fin 2, (witnessSwitchA i).det = -2) ∧
      1 < switchedTrajectory witnessSwitchA witnessSwitchInit 1 (fun _ ↦ 0) 1 1 ∧
      1 < switchedTrajectory witnessSwitchA witnessSwitchInit 1 (fun _ ↦ 1) 1 0 ∧
      IsDiscretenessPromoting (l1MinusL2Psi (N := 2)) ∧
      IsOptimalRelaxedControl witnessSwitchA 1 witnessSwitchInit 1 1 l1MinusL2Psi
        witnessBangBangControl ∧
      IsOptimalOneHotControl witnessSwitchA 1 witnessSwitchInit 1 witnessBangBangControl ∧
      IsOptimalSwitchingSignal witnessSwitchA 1 witnessSwitchInit 1
        (signalOfOneHotControl witnessBangBangControl) ∧
      regularizationTerm 1 l1MinusL2Psi witnessBangBangControl = 0 ∧
      relaxedCost witnessSwitchA 1 witnessSwitchInit 1 1 l1MinusL2Psi witnessBangBangControl =
        2 * Real.exp (-1) := by
  have hopt := isOptimalRelaxedControl_witnessBangBangControl
  exact ⟨Matrix.PosDef.one, witnessSwitchA_det,
    switchedTrajectory_witness_const_zero.2.1, switchedTrajectory_witness_const_one.2.1,
    isDiscretenessPromoting_l1MinusL2Psi, hopt,
    isOptimalOneHotControl_of_isOptimalRelaxedControl one_pos one_pos
      isDiscretenessPromoting_l1MinusL2Psi hopt,
    isOptimalSwitchingSignal_of_isOptimalRelaxedControl one_pos one_pos
      isDiscretenessPromoting_l1MinusL2Psi hopt,
    regularizationTerm_eq_zero_of_isOptimalRelaxedControl one_pos one_pos
      isDiscretenessPromoting_l1MinusL2Psi hopt,
    (relaxedCost_eq_controlTerminalCost_of_isOptimalRelaxedControl one_pos one_pos
      isDiscretenessPromoting_l1MinusL2Psi hopt).trans
      controlTerminalCost_witnessBangBangControl⟩

/-- **Continuous-Time Sharpness at `λ = 0`**: when `λ = 0`, the constant interior midpoint
control `t ↦ ![1 / 2, 1 / 2]` solves the unregularized relaxed problem on `witnessSwitchA` while
failing to be one-hot at every point of `[0, 1]`. -/
theorem not_ae_isOneHotVec_at_lam_zero_witness :
    let uInterior : ℝ → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
    IsOptimalRelaxedControl witnessSwitchA 1 witnessSwitchInit 1 0 l1MinusL2Psi uInterior ∧
      ¬ (∀ᵐ t ∂volume.restrict (Icc 0 1), IsOneHotVec (uInterior t)) := by
  intro uInterior
  have huInt_mem : ∀ t : ℝ, uInterior t ∈ relaxedControlSet 2 := fun _ ↦ by
    refine (mem_relaxedControlSet_iff).mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [uInterior]
    · simp [Fin.sum_univ_two, uInterior]; norm_num
  have huInt_meas : AEStronglyMeasurable uInterior (volume.restrict (Icc 0 1)) :=
    aestronglyMeasurable_const
  have huInt_adm : IsRelaxedAdmissible 1 l1MinusL2Psi uInterior :=
    (isRelaxedAdmissible_iff 1 l1MinusL2Psi uInterior).mpr
      ⟨huInt_meas, Eventually.of_forall huInt_mem,
        integrableOn_const (C := l1MinusL2Psi ![1 / 2, 1 / 2]) (hs := measure_Icc_lt_top.ne)⟩
  have hα : (∫ t in (0 : ℝ)..1, uInterior t 0) = 1 / 2 := by simp [uInterior]
  have hcost_eq : controlTerminalCost witnessSwitchA 1 witnessSwitchInit 1 uInterior =
      2 * Real.exp (-1) := by
    rw [controlTerminalCost_witnessSwitchA_eq huInt_meas (Eventually.of_forall huInt_mem), hα]
    norm_num; ring
  have hopt : IsOptimalRelaxedControl witnessSwitchA 1 witnessSwitchInit 1 0 l1MinusL2Psi
      uInterior := by
    refine (isOptimalRelaxedControl_iff _ _ _ _ _ _ _).mpr ⟨huInt_adm, fun u hu ↦ ?_⟩
    have hu_adm := (isRelaxedAdmissible_iff 1 l1MinusL2Psi u).mp hu
    rw [relaxedCost_def, relaxedCost_def, zero_mul, add_zero, zero_mul, add_zero, hcost_eq]
    exact two_mul_exp_neg_one_le_controlTerminalCost_witnessSwitchA hu_adm.1 hu_adm.2.1
  have hnot_ae : ¬ (∀ᵐ t ∂volume.restrict (Icc 0 1), IsOneHotVec (uInterior t)) := by
    intro hae
    have hne : volume.restrict (Icc (0 : ℝ) 1) ≠ 0 := by
      intro h0
      have h1 : volume (Icc (0 : ℝ) 1) = 0 := by
        have := congrArg (fun μ : Measure ℝ ↦ μ (Icc 0 1)) h0
        simpa only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] using this
      simp [Real.volume_Icc] at h1
    have : NeZero (volume.restrict (Icc (0 : ℝ) 1)) := ⟨hne⟩
    obtain ⟨t, ht⟩ := hae.exists
    rcases ((isOneHotVec_iff (uInterior t)).mp ht).1 0 with h | h <;> norm_num [uInterior] at h
  exact ⟨hopt, hnot_ae⟩

end Papers.arxiv_2505_01803
