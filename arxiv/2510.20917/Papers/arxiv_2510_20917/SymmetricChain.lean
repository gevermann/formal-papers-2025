module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell Gabrys, Stefan Sremac, "A Convex
   Optimization Approach to the Discrete Hanging Chain Problem", arXiv:2510.20917,
   https://arxiv.org/abs/2510.20917v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20917.KKTAndResidual

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.NormNum

/-!
# Symmetric Discrete Hanging Chain and Reduction to a Single Equation

Formalizes the symmetric-chain assumptions, symmetry definition, weight-antisymmetry lemma, and
main reduction theorem from Section 4 (`\label{sec:symmetric}`, `24HangingChain.tex:222-358`) of
Gabrys and Sremac, *A Convex Optimization Approach to the Discrete Hanging Chain Problem*
(`arXiv:2510.20917v1`), together with concrete symmetric chain examples verifying non-vacuity.

## Main declarations

- `Papers.arxiv_2510_20917.ChainParams.IsSymmetric`: symmetric link masses and lengths
  `m_i = m_{n+1-i}` and `ℓ_i = ℓ_{n+1-i}`.
- `Papers.arxiv_2510_20917.ChainParams.IsSymmetricSolution`: symmetric feasible chain shape
  `y_i = -y_{n+1-i}`.
- `Papers.arxiv_2510_20917.ChainParams.odd_multiplier_eq`: determination of the equality
  multiplier `λ = -c_{(n+1)/2}` for odd `n`.
- `Papers.arxiv_2510_20917.ChainParams.coeff_sub_halfTotalMass_rev`: weight antisymmetry
  `c_i - c̄ = -(c_{n+1-i} - c̄)`.
- `Papers.arxiv_2510_20917.ChainParams.symmetric_optimal_solution`,
  `Papers.arxiv_2510_20917.ChainParams.symmetric_optimal_solution_main`: existence and
  uniqueness of `μ > 0` such that `y_i(μ) = -ℓ_i (c_i - c̄) / √((c_i - c̄)^2 + μ^2)` is the
  unique optimal solution to `\label{eq:conv}` and `\label{eq:main}` and is symmetric.
- `Papers.arxiv_2510_20917.sampleSymmetricChain2`,
  `Papers.arxiv_2510_20917.sampleSymmetricChain3`: concrete symmetric 2-link and 3-link chains
  inhabiting `IsSymmetric` and illustrating the closed-form solution.

## Source correspondence

- `\label{assump:symm}` (`24HangingChain.tex:228-234`): `ChainParams.IsSymmetric`,
  `isSymmetric_iff_half`.
- `\label{def:sym}` (`24HangingChain.tex:267-274`): `ChainParams.IsSymmetricSolution`,
  `isSymmetricSolution_iff_half`.
- `\label{eq:yiodd}` (`24HangingChain.tex:276-286`): `ChainParams.odd_multiplier_eq`.
- `\label{lem:tech}` (`24HangingChain.tex:293-313`): `ChainParams.coeff_sub_halfTotalMass_rev`.
- `\label{thm:symopt}` (`24HangingChain.tex:315-358`): `ChainParams.symmetric_optimal_solution`,
  `ChainParams.symmetric_optimal_solution_main`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_20917

namespace ChainParams

/-! ### 1. Symmetric Chain Assumption and Solution Symmetry -/

section SymmetryDefs
variable {n : ℕ}

/-- Symmetric chain assumption (`\label{assump:symm}`, `24HangingChain.tex:228-234`): `IsValid`
together with linkwise reflection symmetry `m_i = m_{n+1-i}` and `ℓ_i = ℓ_{n+1-i}`. -/
def IsSymmetric (p : ChainParams n) : Prop :=
  p.IsValid ∧ ∀ i : Fin n, p.mass i = p.mass i.rev ∧ p.len i = p.len i.rev

/-- Definitional unfolding of `ChainParams.IsSymmetric`. -/
theorem isSymmetric_def (p : ChainParams n) :
    p.IsSymmetric = (p.IsValid ∧ ∀ i : Fin n, p.mass i = p.mass i.rev ∧ p.len i = p.len i.rev) :=
  rfl

@[simp, grind =] theorem isSymmetric_iff (p : ChainParams n) :
    p.IsSymmetric ↔ p.IsValid ∧ ∀ i : Fin n, p.mass i = p.mass i.rev ∧ p.len i = p.len i.rev :=
  Iff.rfl

theorem IsSymmetric.isValid {p : ChainParams n} (hp : p.IsSymmetric) : p.IsValid := hp.1

theorem IsSymmetric.mass_rev {p : ChainParams n} (hp : p.IsSymmetric) (i : Fin n) :
    p.mass i = p.mass i.rev := (hp.2 i).1

theorem IsSymmetric.len_rev {p : ChainParams n} (hp : p.IsSymmetric) (i : Fin n) :
    p.len i = p.len i.rev := (hp.2 i).2

/-- Equivalence between `ChainParams.IsSymmetric` and symmetry restricted to the first
`⌊n / 2⌋` links `i < n / 2` (`24HangingChain.tex:232`). -/
theorem isSymmetric_iff_half (p : ChainParams n) :
    p.IsSymmetric ↔ p.IsValid ∧
      ∀ i : Fin n, (i : ℕ) < n / 2 → p.mass i = p.mass i.rev ∧ p.len i = p.len i.rev := by
  rw [isSymmetric_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : (i : ℕ) < n / 2
  · exact h i hi
  · by_cases hrev : (i.rev : ℕ) < n / 2
    · obtain ⟨hm, hl⟩ := h i.rev hrev
      rw [Fin.rev_rev] at hm hl
      exact ⟨hm.symm, hl.symm⟩
    · have hfixed : i.rev = i := by
        ext
        simp only [Fin.val_rev] at hrev ⊢
        have hlt : (i : ℕ) < n := i.isLt
        omega
      rw [hfixed]
      exact ⟨rfl, rfl⟩

/-- Symmetric feasible solution predicate (`\label{def:sym}`, `24HangingChain.tex:267-274`): `y`
is feasible for `\label{eq:conv}` and satisfies `y_i = -y_{n+1-i}` for all `i`. -/
def IsSymmetricSolution (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  p.IsFeasibleConv y ∧ ∀ i : Fin n, y i = -y i.rev

/-- Definitional unfolding of `ChainParams.IsSymmetricSolution`. -/
theorem isSymmetricSolution_def (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsSymmetricSolution y = (p.IsFeasibleConv y ∧ ∀ i : Fin n, y i = -y i.rev) := rfl

@[simp, grind =] theorem isSymmetricSolution_iff (p : ChainParams n)
    (y : EuclideanSpace ℝ (Fin n)) :
    p.IsSymmetricSolution y ↔ p.IsFeasibleConv y ∧ ∀ i : Fin n, y i = -y i.rev := Iff.rfl

/-- Equivalence between `ChainParams.IsSymmetricSolution` and the two-clause characterization on
`i < n / 2` together with `y_{(n+1)/2} = 0` when `n = 2k + 1` is odd
(`24HangingChain.tex:270-272`). -/
theorem isSymmetricSolution_iff_half (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsSymmetricSolution y ↔ p.IsFeasibleConv y ∧
      (∀ i : Fin n, (i : ℕ) < n / 2 → y i = -y i.rev) ∧
      ∀ (k : ℕ) (hk : 2 * k + 1 = n), y ⟨k, by omega⟩ = 0 := by
  rw [isSymmetricSolution_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun i _ ↦ h i, fun k hk ↦ ?_⟩, ?_⟩
  · let mid : Fin n := ⟨k, by omega⟩
    have hmid_rev : mid.rev = mid := by
      ext
      simp only [mid, Fin.val_rev]
      omega
    have h1 := h mid
    rw [hmid_rev] at h1
    linarith
  · rintro ⟨hhalf, hodd⟩ i
    by_cases hi : (i : ℕ) < n / 2
    · exact hhalf i hi
    · by_cases hrev : (i.rev : ℕ) < n / 2
      · have h1 := hhalf i.rev hrev
        rw [Fin.rev_rev] at h1
        linarith
      · have hk_eq : 2 * (i : ℕ) + 1 = n := by
          simp only [Fin.val_rev] at hrev
          have hlt : (i : ℕ) < n := i.isLt
          omega
        have hmid_rev : i.rev = i := by
          ext
          simp only [Fin.val_rev]
          omega
        have hzero : y i = 0 := hodd (i : ℕ) hk_eq
        rw [hmid_rev, hzero, neg_zero]

/-- For an odd number of links `n = 2k + 1`, vanishing of the middle link vertical displacement
`y_k = 0` in `\label{eq:yi}` determines the multiplier `λ = -c_k`. -/
theorem odd_multiplier_eq {p : ChainParams n} {k : ℕ} (hk : 2 * k + 1 = n)
    (hlen : 0 < p.len ⟨k, by omega⟩) {lam mu : ℝ} (hmu : 0 < mu)
    (hyk : -(p.len ⟨k, by omega⟩ * (p.coeff ⟨k, by omega⟩ + lam)) /
      Real.sqrt ((p.coeff ⟨k, by omega⟩ + lam) ^ 2 + mu ^ 2) = 0) :
    lam = -p.coeff ⟨k, by omega⟩ := by
  have hsqrt_pos : 0 < Real.sqrt ((p.coeff ⟨k, by omega⟩ + lam) ^ 2 + mu ^ 2) := by positivity
  have hnum : p.len ⟨k, by omega⟩ * (p.coeff ⟨k, by omega⟩ + lam) = 0 :=
    neg_eq_zero.1 ((div_eq_zero_iff.1 hyk).resolve_right hsqrt_pos.ne')
  rcases mul_eq_zero.1 hnum with h1 | h2
  · linarith
  · linarith

/-- Under `IsValid`, for an odd number of links `n = 2k + 1`, any KKT point `(y, λ, μ)` whose
configuration `y` is symmetric satisfies `λ = -c_{(n+1)/2}` (`24HangingChain.tex:276-281`). -/
theorem odd_multiplier_eq_of_isChainKKT {p : ChainParams n} (hp : p.IsValid)
    {k : ℕ} (hk : 2 * k + 1 = n) {y : EuclideanSpace ℝ (Fin n)} {lam mu : ℝ}
    (hkkt : p.IsChainKKT y lam mu) (hsymm : p.IsSymmetricSolution y) :
    lam = -p.coeff ⟨k, by omega⟩ := by
  have hmu : 0 < mu := p.mu_pos_of_isChainKKT hp hkkt
  have hyk_zero : y ⟨k, by omega⟩ = 0 := ((p.isSymmetricSolution_iff_half y).1 hsymm).2.2 k hk
  have hyk_eq :=
    (p.isChainKKT_stationarity_iff (hp.len_pos ⟨k, by omega⟩) hmu
      (hkkt.1 ⟨k, by omega⟩)).1 (hkkt.2.1 ⟨k, by omega⟩)
  exact p.odd_multiplier_eq hk (hp.len_pos ⟨k, by omega⟩) hmu (hyk_eq.symm.trans hyk_zero)

end SymmetryDefs

/-! ### 2. Weight Antisymmetry Lemma and Main Theorem -/

section SymmetricMain
variable {n : ℕ}

private lemma coeff_sub_halfTotalMass_eq (p : ChainParams n) (i : Fin n) :
    p.coeff i - p.halfTotalMass =
      (1 / 2 : ℝ) * ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), p.mass j) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), p.mass j) := by
  rw [coeff_def, halfTotalMass_def]
  have hsplit1 : (∑ j : Fin n, p.mass j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), p.mass j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j < i), p.mass j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j < i) p.mass).symm
  have hsplit2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j < i), p.mass j) =
      p.mass i + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), p.mass j := by
    have h1 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun j : Fin n ↦ ¬ j < i)) (fun j : Fin n ↦ j = i) p.mass).symm
    have hfilt_eq : (Finset.univ.filter (fun j : Fin n ↦ ¬ j < i)).filter (fun j ↦ j = i) =
        {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_lt]
      exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨le_rfl, rfl⟩⟩
    have hfilt_gt : (Finset.univ.filter (fun j : Fin n ↦ ¬ j < i)).filter (fun j ↦ ¬ j = i) =
        Finset.univ.filter (fun j : Fin n ↦ i < j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.1 h.1) (Ne.symm h.2), fun h ↦ ⟨not_lt.2 h.le, h.ne'⟩⟩
    rw [hfilt_eq, hfilt_gt, Finset.sum_singleton] at h1
    exact h1
  linarith

/-- Technical antisymmetry lemma (`\label{lem:tech}`, `24HangingChain.tex:293-313`): under
`IsSymmetric`, the shifted weights `c_i - c̄` satisfy `c_i - c̄ = -(c_{n+1-i} - c̄)`. -/
theorem coeff_sub_halfTotalMass_rev {p : ChainParams n} (hp : p.IsSymmetric) (i : Fin n) :
    p.coeff i - p.halfTotalMass = -(p.coeff i.rev - p.halfTotalMass) := by
  have hgt_rev :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.rev < j), p.mass j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), p.mass j := by
    refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.rev) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Fin.rev_lt_iff.1 hj
    · intro j₁ _ j₂ _ h
      exact Fin.rev_injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨k.rev, ?_, Fin.rev_rev k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.rev_lt_iff.2 (by simpa using hk)
    · intro j _
      exact hp.mass_rev j
  have hlt_rev :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i.rev), p.mass j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), p.mass j := by
    refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.rev) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Fin.lt_rev_iff.1 hj
    · intro j₁ _ j₂ _ h
      exact Fin.rev_injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨k.rev, ?_, Fin.rev_rev k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.lt_rev_iff.2 (by simpa using hk)
    · intro j _
      exact hp.mass_rev j
  rw [coeff_sub_halfTotalMass_eq, coeff_sub_halfTotalMass_eq, hgt_rev, hlt_rev]
  ring

/-- For a symmetric chain with an odd number of links `n = 2k + 1`, the middle link weight
`c_{(n+1)/2}` equals half the total chain mass `c̄` (`24HangingChain.tex:287`). -/
theorem odd_mid_coeff_eq_halfTotalMass {p : ChainParams n} (hp : p.IsSymmetric)
    {k : ℕ} (hk : 2 * k + 1 = n) :
    p.coeff ⟨k, by omega⟩ = p.halfTotalMass := by
  let mid : Fin n := ⟨k, by omega⟩
  have hmid_rev : mid.rev = mid := by
    ext
    simp only [mid, Fin.val_rev]
    omega
  have h := p.coeff_sub_halfTotalMass_rev hp mid
  rw [hmid_rev] at h
  linarith

/-- Under `IsSymmetric`, the candidate profile `symmetricProfile mu` satisfies
`y_i(μ) = -y_{n+1-i}(μ)` for every `i` and `μ` (`24HangingChain.tex:324-327`). -/
theorem symmetricProfile_rev {p : ChainParams n} (hp : p.IsSymmetric) (mu : ℝ) (i : Fin n) :
    p.symmetricProfile mu i = -p.symmetricProfile mu i.rev := by
  rw [symmetricProfile_apply, symmetricProfile_apply, ← hp.len_rev i,
    coeff_sub_halfTotalMass_rev hp i]
  set w : ℝ := p.coeff i.rev - p.halfTotalMass
  have hsq : (-w) ^ 2 = w ^ 2 := neg_sq w
  rw [hsq]
  ring

/-- Under `IsSymmetric`, the candidate profile `symmetricProfile mu` automatically satisfies the
vertical closure constraint `∑_{i=1}^n y_i(μ) = 0` (`24HangingChain.tex:328`). -/
theorem symmetricProfile_sum_zero {p : ChainParams n} (hp : p.IsSymmetric) (mu : ℝ) :
    (∑ i : Fin n, p.symmetricProfile mu i) = 0 := by
  have hrev_sum : (∑ i : Fin n, p.symmetricProfile mu i.rev) =
      ∑ i : Fin n, p.symmetricProfile mu i :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ p.symmetricProfile mu i)
  have hneg_sum : (∑ i : Fin n, p.symmetricProfile mu i) =
      -(∑ i : Fin n, p.symmetricProfile mu i.rev) := by
    calc
      (∑ i : Fin n, p.symmetricProfile mu i)
        = ∑ i : Fin n, -p.symmetricProfile mu i.rev :=
          Finset.sum_congr rfl fun i _ ↦ p.symmetricProfile_rev hp mu i
      _ = -(∑ i : Fin n, p.symmetricProfile mu i.rev) := by simp only [Finset.sum_neg_distrib]
  linarith

/-- Whenever `μ > 0` solves `ϕ(μ) = 0` on a symmetric chain, `(symmetricProfile μ, -c̄, μ)`
satisfies all KKT conditions `IsChainKKT` (`24HangingChain.tex:328-351`). -/
theorem symmetricProfile_isChainKKT {p : ChainParams n} (hp : p.IsSymmetric) {mu : ℝ}
    (hmu : 0 < mu) (hroot : p.radialResidual mu = 0) :
    p.IsChainKKT (p.symmetricProfile mu) (-p.halfTotalMass) mu := by
  have hbox : ∀ i : Fin n, |p.symmetricProfile mu i| < p.len i :=
    p.symmetricProfile_strict_box hp.isValid.len_pos hmu
  have hineq0 : p.ineqConstraint (p.symmetricProfile mu) = 0 := by
    rw [p.ineqConstraint_symmetricProfile hp.isValid.len_pos hmu, hroot]
  refine ⟨hbox, ?_, p.symmetricProfile_sum_zero hp mu, hineq0.le, hmu.le, by rw [hineq0, mul_zero]⟩
  intro i
  rw [p.isChainKKT_stationarity_iff (hp.isValid.len_pos i) hmu (hbox i), symmetricProfile_apply]
  simp [sub_eq_add_neg]

/-- Main theorem (`\label{thm:symopt}`, `24HangingChain.tex:315-358`): for a symmetric valid chain,
there exists a unique `μ > 0` such that `y(μ)` defined by `\label{eq:yifinal}` is the unique
optimal solution to `\label{eq:conv}` and is symmetric. -/
theorem symmetric_optimal_solution {p : ChainParams n} (hp : p.IsSymmetric) :
    ∃! mu : ℝ, 0 < mu ∧ p.IsOptimalConv (p.symmetricProfile mu) ∧
      (∀ y' : EuclideanSpace ℝ (Fin n), p.IsOptimalConv y' → y' = p.symmetricProfile mu) ∧
      p.IsSymmetricSolution (p.symmetricProfile mu) := by
  obtain ⟨mu, ⟨hmu_pos, hmu_root⟩, hmu_uniq⟩ := p.existsUnique_radialResidual_eq_zero hp.isValid
  have hkkt : p.IsChainKKT (p.symmetricProfile mu) (-p.halfTotalMass) mu :=
    p.symmetricProfile_isChainKKT hp hmu_pos hmu_root
  have hopt : p.IsOptimalConv (p.symmetricProfile mu) :=
    p.isChainKKT_isOptimalConv hp.isValid hkkt
  have huniq_y := p.existsUnique_isOptimalConv hp.isValid
  have hsymm : p.IsSymmetricSolution (p.symmetricProfile mu) :=
    ⟨hopt.1, p.symmetricProfile_rev hp mu⟩
  refine ⟨mu, ⟨hmu_pos, hopt, fun y' hy' ↦ huniq_y.unique hy' hopt, hsymm⟩,
    fun mu' ⟨hmu'_pos, hopt', _, _⟩ ↦ ?_⟩
  have hineq0 : p.ineqConstraint (p.symmetricProfile mu') = 0 :=
    p.ineqConstraint_eq_zero_of_isOptimalConv hp.isValid hopt'
  have hroot' : p.radialResidual mu' = 0 := by
    rw [← p.ineqConstraint_symmetricProfile hp.isValid.len_pos hmu'_pos, hineq0]
  exact hmu_uniq mu' ⟨hmu'_pos, hroot'⟩

/-- Corollary of `\label{thm:symopt}` for the original non-convex problem `\label{eq:main}`:
for a symmetric valid chain, there exists a unique `μ > 0` such that `y(μ)` is the unique optimal
solution to `\label{eq:main}` and is symmetric. -/
theorem symmetric_optimal_solution_main {p : ChainParams n} (hp : p.IsSymmetric) :
    ∃! mu : ℝ, 0 < mu ∧ p.IsOptimalMain (p.symmetricProfile mu) ∧
      (∀ y' : EuclideanSpace ℝ (Fin n), p.IsOptimalMain y' → y' = p.symmetricProfile mu) ∧
      p.IsSymmetricSolution (p.symmetricProfile mu) := by
  simp_rw [← p.isOptimalConv_iff_isOptimalMain hp.isValid]
  exact p.symmetric_optimal_solution hp

end SymmetricMain

end ChainParams

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- A concrete symmetric 2-link chain with unit masses `m = (1, 1)`, unit lengths `ℓ = (1, 1)`,
and horizontal separation `d = √2`. -/
noncomputable def sampleSymmetricChain2 : ChainParams 2 where
  mass := ![1, 1]
  len := ![1, 1]
  dist := Real.sqrt 2

/-- `sampleSymmetricChain2` satisfies all hypotheses of `ChainParams.IsSymmetric` (and hence
`ChainParams.IsValid`), establishing joint non-vacuity of the main theorems. -/
theorem sampleSymmetricChain2_isSymmetric : sampleSymmetricChain2.IsSymmetric := by
  refine ⟨⟨le_rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [sampleSymmetricChain2]
  · intro i
    fin_cases i <;> simp [sampleSymmetricChain2]
  · intro i
    fin_cases i
    · simp only [sampleSymmetricChain2]
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    · simp only [sampleSymmetricChain2]
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  · simp only [sampleSymmetricChain2, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h4 : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4_eq : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · intro i
    fin_cases i <;> simp [sampleSymmetricChain2]

/-- Closed-form verification on `sampleSymmetricChain2`: `μ = 1 / 2` solves `ϕ(1 / 2) = 0`,
yielding the symmetric optimal configuration `y = (-1 / √2, 1 / √2)`. -/
theorem sampleSymmetricChain2_radialResidual_half :
    sampleSymmetricChain2.radialResidual (1 / 2 : ℝ) = 0 := by
  rw [ChainParams.radialResidual_def]
  simp only [sampleSymmetricChain2, Fin.sum_univ_two, ChainParams.coeff_def,
    ChainParams.halfTotalMass_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
  rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hrad : (1 / 2 * 1 + 1 - 1 / 2 * (1 + 1)) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
  have hrad' : (1 / 2 * 1 + 0 - 1 / 2 * (1 + 1)) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
  rw [hrad, hrad']
  have hsqrt_half : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
    exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [hsqrt_half]
  field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- A concrete symmetric 3-link chain (odd `n = 3`) with masses `m = (1, 2, 1)`, unit lengths
`ℓ = (1, 1, 1)`, and horizontal separation `d = 2`. -/
noncomputable def sampleSymmetricChain3 : ChainParams 3 where
  mass := ![1, 2, 1]
  len := ![1, 1, 1]
  dist := 2

/-- `sampleSymmetricChain3` satisfies `ChainParams.IsSymmetric` (illustrating the odd-link case
`n = 2k + 1` of `\label{thm:symopt}`). -/
theorem sampleSymmetricChain3_isSymmetric : sampleSymmetricChain3.IsSymmetric := by
  refine ⟨⟨by norm_num, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [sampleSymmetricChain3]
  · intro i
    fin_cases i <;> simp [sampleSymmetricChain3]
  · intro i
    fin_cases i <;> simp [sampleSymmetricChain3]
  · simp [sampleSymmetricChain3, Fin.sum_univ_three]
    norm_num
  · intro i
    fin_cases i <;> simp [sampleSymmetricChain3]

end Papers.arxiv_2510_20917
