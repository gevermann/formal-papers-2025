module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Qunsong Zeng, Minze Chen,
   Zhanwei Wang, Tianqi Mao, Dezhi Zheng, Kaibin Huang, "Rydberg Atomic Receivers for Multi-Band
   Communications and Sensing", arXiv:2505.24168 (v3), https://arxiv.org/abs/2505.24168. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_24168/README.md.
-/

public import Papers.arxiv_2505_24168.LindbladSteadyState

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bright-Subspace Uniqueness and Dark-Subspace Non-Uniqueness of Lindblad Steady States

Complete characterization of uniqueness and non-uniqueness of steady-state density matrices for the
`(N + 3)`-level Rydberg Lindblad master equation under the simplified relaxation operator
`lindbladRelaxation` (`γ₃ = ... = γ_{N+3} = 0`) from Section III-A and Appendix A of Mingyao Cui,
Qunsong Zeng, Minze Chen, Zhanwei Wang, Tianqi Mao, Dezhi Zheng, and Kaibin Huang, *Rydberg Atomic
Receivers for Multi-Band Communications and Sensing* (`arXiv:2505.24168v3`,
`manuscript_arxiv.tex`), proved under standard Lean axioms:

1. **Bright-Subspace Steady-State Uniqueness**: `HasZeroDarkPopulation`,
   `steadyStateRho_hasZeroDarkPopulation`, `steadyState_unique_of_darkPopulationZero`, and
   single-band unconditional uniqueness `steadyState_unique_singleBand`.
2. **Dark-Subspace Non-Uniqueness Counterexamples**: `darkSteadyStateRho`,
   `exists_darkSteadyState_counterexample`, and concrete `N = 2` counterexample
   `exists_dualBand_darkSteadyState_counterexample`.

## Main declarations

- `Papers.arxiv_2505_24168.HasZeroDarkPopulation`
- `Papers.arxiv_2505_24168.steadyStateRho_hasZeroDarkPopulation`
- `Papers.arxiv_2505_24168.steadyState_unique_of_darkPopulationZero`
- `Papers.arxiv_2505_24168.steadyState_unique_singleBand`
- `Papers.arxiv_2505_24168.darkSteadyStateRho`
- `Papers.arxiv_2505_24168.exists_darkSteadyState_counterexample`
- `Papers.arxiv_2505_24168.exists_dualBand_darkSteadyState_counterexample`

## Source correspondence

- Section III-A, Theorem 1 (`\label{eq:state}`, `manuscript_arxiv.tex:437-443`) and single-band
  Eq. (`\label{eq:rho21_2}`, `manuscript_arxiv.tex:452-455`): `HasZeroDarkPopulation`,
  `steadyStateRho_hasZeroDarkPopulation`, `steadyState_unique_of_darkPopulationZero`,
  `steadyState_unique_singleBand`.
- Appendix A (`\label{app:solution}`, `manuscript_arxiv.tex:1234-1253`, general `N`):
  bright-subspace entrywise uniqueness of `steadyStateRho` and multi-band dark-state non-uniqueness
  `darkSteadyStateRho`, `exists_darkSteadyState_counterexample`,
  `exists_dualBand_darkSteadyState_counterexample`.

## Formalization notes

- Under `lindbladRelaxation` (`γ₃ = ... = γ_{N+3} = 0`), for `N ≥ 2` the `(N - 1)`-dimensional
  submodule `darkRydbergSubspace Ω` is decoupled from both `rydbergHamiltonian` and
  `lindbladRelaxation`. Thus Theorem 1 requires `HasZeroDarkPopulation` for
  uniqueness: `exists_darkSteadyState_counterexample` and
  `exists_dualBand_darkSteadyState_counterexample` construct explicit positive-semidefinite
  unit-trace steady states with `ρ 0 1 = 0 ≠ steadyStateRho Ωp Ωc γ₂ Ω 0 1`, while
  `steadyState_unique_of_darkPopulationZero` proves uniqueness when dark population vanishes
  (see `Papers/arxiv_2505_24168/README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24168

open Complex Matrix
open scoped BigOperators Matrix ComplexOrder

/-! ### Dark-Subspace Population Predicate and Bright-Subspace Property -/

/-- Vanishing population of an `(N + 3) × (N + 3)` density matrix `ρ` on the dark Rydberg
submodule `darkRydbergSubspace Ω`: the quadratic form
`∑ n, ∑ m, star (v n) * ρ (rfLevelIndex n) (rfLevelIndex m) * v m` vanishes for every
`v ∈ darkRydbergSubspace Ω`. -/
def HasZeroDarkPopulation {N : ℕ} (Ω : Fin N → ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) : Prop :=
  ∀ v ∈ darkRydbergSubspace Ω,
    ∑ n : Fin N, ∑ m : Fin N, star (v n) * ρ (rfLevelIndex n) (rfLevelIndex m) * v m = 0

/-- Definitional unfolding of `HasZeroDarkPopulation`. -/
theorem hasZeroDarkPopulation_def {N : ℕ} (Ω : Fin N → ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) :
    HasZeroDarkPopulation Ω ρ =
      (∀ v ∈ darkRydbergSubspace Ω,
        ∑ n : Fin N, ∑ m : Fin N,
          star (v n) * ρ (rfLevelIndex n) (rfLevelIndex m) * v m = 0) := by rfl

/-- Characterization of `HasZeroDarkPopulation Ω ρ` by orthogonality `∑ n, (Ω n : ℂ) * v n = 0`. -/
@[simp]
theorem hasZeroDarkPopulation_iff {N : ℕ} {Ω : Fin N → ℝ}
    {ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ} :
    HasZeroDarkPopulation Ω ρ ↔
      ∀ v : Fin N → ℂ, ∑ n : Fin N, (Ω n : ℂ) * v n = 0 →
        ∑ n : Fin N, ∑ m : Fin N,
          star (v n) * ρ (rfLevelIndex n) (rfLevelIndex m) * v m = 0 := by
  simp [hasZeroDarkPopulation_def]

/-- The closed-form bright-subspace steady-state density matrix `steadyStateRho Ωp Ωc γ₂ Ω` has
zero population on `darkRydbergSubspace Ω`. -/
theorem steadyStateRho_hasZeroDarkPopulation {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    HasZeroDarkPopulation Ω (steadyStateRho Ωp Ωc γ₂ Ω) := by
  intro v hv
  rw [mem_darkRydbergSubspace_iff] at hv
  set S : ℝ := ∑ k : Fin N, Ω k ^ 2
  set D : ℝ := steadyStateDenom Ωp Ωc γ₂ Ω
  have hterm : ∀ n m : Fin N,
      star (v n) * steadyStateRho Ωp Ωc γ₂ Ω (rfLevelIndex n) (rfLevelIndex m) * v m =
        ((Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ) *
          (star ((Ω n : ℂ) * v n) * ((Ω m : ℂ) * v m)) := fun n m ↦ by
    rw [steadyStateRho_rf_rf]
    change star (v n) * ((Ω n * Ω m * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ) * v m = _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum, hv, star_zero, zero_mul,
    mul_zero]

/-! ### Bright-Subspace Steady-State Uniqueness -/

private theorem mulVec_dark_eq_zero_of_posSemidef {N : ℕ} {Ω : Fin N → ℝ}
    {ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ}
    (hρ_psd : ρ.PosSemidef) (hρ_dark : HasZeroDarkPopulation Ω ρ)
    {v : Fin N → ℂ} (hv : v ∈ darkRydbergSubspace Ω) (i : Fin (N + 3)) :
    ∑ m : Fin N, ρ i (rfLevelIndex m) * v m = 0 := by
  let x : Fin (N + 3) → ℂ := embedRfVec v
  have hquad : star x ⬝ᵥ (ρ *ᵥ x) = 0 := by
    simp only [x, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [sum_fin_add_three]
    simp only [embedRfVec_zero, embedRfVec_one, embedRfVec_two, embedRfVec_rf, star_zero,
      zero_mul, Finset.sum_const_zero, zero_add]
    have hrf : ∀ n : Fin N,
        ∑ l : Fin (N + 3), star (v n) * (ρ (rfLevelIndex n) l * embedRfVec v l) =
          ∑ m : Fin N, star (v n) * ρ (rfLevelIndex n) (rfLevelIndex m) * v m := fun n ↦ by
      rw [sum_fin_add_three]
      simp only [embedRfVec_zero, embedRfVec_one, embedRfVec_two, embedRfVec_rf, mul_zero,
        zero_add]
      exact Finset.sum_congr rfl fun m _ ↦ (mul_assoc _ _ _).symm
    rw [Finset.sum_congr rfl fun n _ ↦ hrf n]
    exact hρ_dark v hv
  have hzero_vec : ρ *ᵥ x = 0 := hρ_psd.dotProduct_mulVec_zero_iff.mp hquad
  have hi_zero : (ρ *ᵥ x) i = 0 := congrArg (fun f ↦ f i) hzero_vec
  simp only [x, Matrix.mulVec, dotProduct] at hi_zero
  rw [sum_fin_add_three] at hi_zero
  simpa using hi_zero

private theorem rf_col_row_factor_of_hasZeroDarkPopulation {N : ℕ} {Ω : Fin N → ℝ}
    (hΩ : ∑ n : Fin N, Ω n ^ 2 ≠ 0) {ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ}
    (hρ_psd : ρ.PosSemidef) (hρ_dark : HasZeroDarkPopulation Ω ρ) :
    let S : ℝ := ∑ n : Fin N, Ω n ^ 2
    (∀ i : Fin (N + 3), ∀ n : Fin N,
      ρ i (rfLevelIndex n) =
        ((Ω n : ℂ) / (S : ℂ)) * ∑ m : Fin N, (Ω m : ℂ) * ρ i (rfLevelIndex m)) ∧
    (∀ m : Fin N, ∀ j : Fin (N + 3),
      ρ (rfLevelIndex m) j =
        ((Ω m : ℂ) / (S : ℂ)) * ∑ k : Fin N, (Ω k : ℂ) * ρ (rfLevelIndex k) j) := by
  intro S
  have hS : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ
  have hcol : ∀ i : Fin (N + 3), ∀ n : Fin N,
      ρ i (rfLevelIndex n) =
        ((Ω n : ℂ) / (S : ℂ)) * ∑ m : Fin N, (Ω m : ℂ) * ρ i (rfLevelIndex m) := by
    intro i n
    let v : Fin N → ℂ := fun m ↦ (if m = n then 1 else 0) - ((Ω n : ℂ) * (Ω m : ℂ) / (S : ℂ))
    have hv : v ∈ darkRydbergSubspace Ω := by
      rw [mem_darkRydbergSubspace_iff]
      have hterm : ∀ m : Fin N, (Ω m : ℂ) * v m =
          (if m = n then (Ω m : ℂ) else 0) -
            ((Ω n : ℂ) / (S : ℂ)) * ((Ω m ^ 2 : ℝ) : ℂ) := fun m ↦ by
        dsimp only [v]
        split_ifs <;> (push_cast; ring)
      rw [Finset.sum_congr rfl (fun m _ ↦ hterm m), Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Complex.ofReal_sum]
      change (Ω n : ℂ) - ((Ω n : ℂ) / (S : ℂ)) * (S : ℂ) = 0
      field_simp [hS]; ring
    have hmul := mulVec_dark_eq_zero_of_posSemidef hρ_psd hρ_dark hv i
    have hterm2 : ∀ m : Fin N, ρ i (rfLevelIndex m) * v m =
        (if m = n then ρ i (rfLevelIndex m) else 0) -
          ((Ω n : ℂ) / (S : ℂ)) * ((Ω m : ℂ) * ρ i (rfLevelIndex m)) := fun m ↦ by
      dsimp only [v]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun m _ ↦ hterm2 m), Finset.sum_sub_distrib, Finset.sum_ite_eq']
      at hmul
    simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum] at hmul
    exact sub_eq_zero.mp hmul
  have hρ_herm : ρ.IsHermitian := hρ_psd.isHermitian
  refine ⟨hcol, fun m j ↦ ?_⟩
  have h1 : ρ (rfLevelIndex m) j = star (ρ j (rfLevelIndex m)) := by
    simpa only [Matrix.conjTranspose_apply] using
      (congrArg (fun M ↦ M (rfLevelIndex m) j) hρ_herm.eq).symm
  have h2 : ∀ k : Fin N, ρ (rfLevelIndex k) j = star (ρ j (rfLevelIndex k)) := fun k ↦ by
    simpa only [Matrix.conjTranspose_apply] using
      (congrArg (fun M ↦ M (rfLevelIndex k) j) hρ_herm.eq).symm
  rw [h1, hcol j m, Complex.star_def, map_mul, map_div₀, map_sum, Complex.conj_ofReal,
    Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h2 k, Complex.star_def, map_mul, Complex.conj_ofReal]

/-- Bright-subspace steady-state uniqueness: for positive physical parameters `0 < ħ`, `0 < Ωp`,
`0 < Ωc`, `0 < γ₂` and any nonzero radio-frequency Rabi vector `Ω` (`∑ n, Ω n ^ 2 ≠ 0`), any
positive-semidefinite unit-trace density matrix `ρ` solving `lindbladRHS ħ Ωp Ωc γ₂ Ω ρ = 0` with
`HasZeroDarkPopulation Ω ρ` coincides with `steadyStateRho Ωp Ωc γ₂ Ω`. -/
theorem steadyState_unique_of_darkPopulationZero {N : ℕ} {ħ Ωp Ωc γ₂ : ℝ}
    (hħ : 0 < ħ) (hΩp : 0 < Ωp) (hΩc : 0 < Ωc) (hγ₂ : 0 < γ₂)
    {Ω : Fin N → ℝ} (hΩ : ∑ n : Fin N, Ω n ^ 2 ≠ 0)
    {ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ}
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1)
    (hρ_ss : lindbladRHS ħ Ωp Ωc γ₂ Ω ρ = 0) (hρ_dark : HasZeroDarkPopulation Ω ρ) :
    ρ = steadyStateRho Ωp Ωc γ₂ Ω := by
  set S : ℝ := ∑ n : Fin N, Ω n ^ 2
  have hS : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ
  obtain ⟨hcol_rf, hrow_rf⟩ := rf_col_row_factor_of_hasZeroDarkPopulation hΩ hρ_psd hρ_dark
  change ∀ i : Fin (N + 3), ∀ n : Fin N,
    ρ i (rfLevelIndex n) =
      ((Ω n : ℂ) / (S : ℂ)) * ∑ m : Fin N, (Ω m : ℂ) * ρ i (rfLevelIndex m) at hcol_rf
  change ∀ m : Fin N, ∀ j : Fin (N + 3),
    ρ (rfLevelIndex m) j =
      ((Ω m : ℂ) / (S : ℂ)) * ∑ k : Fin N, (Ω k : ℂ) * ρ (rfLevelIndex k) j at hrow_rf
  have hρ_herm : ρ.IsHermitian := hρ_psd.isHermitian
  let r0R : ℂ := ∑ m : Fin N, (Ω m : ℂ) * ρ 0 (rfLevelIndex m)
  let r1R : ℂ := ∑ m : Fin N, (Ω m : ℂ) * ρ 1 (rfLevelIndex m)
  let r2R : ℂ := ∑ m : Fin N, (Ω m : ℂ) * ρ 2 (rfLevelIndex m)
  let rRR : ℂ :=
    ∑ k : Fin N, (Ω k : ℂ) * ∑ m : Fin N, (Ω m : ℂ) * ρ (rfLevelIndex k) (rfLevelIndex m)
  have hrRR_swap : ∑ n : Fin N, (Ω n : ℂ) *
      ∑ m : Fin N, (Ω m : ℂ) * ρ (rfLevelIndex m) (rfLevelIndex n) = rRR := by
    dsimp only [rRR]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hpref : (Complex.I / (ħ : ℂ)) * ((ħ / 2 : ℝ) : ℂ) = Complex.I / 2 := by
    push_cast; field_simp [hħ_c]
  have h_eq : ∀ a b : Fin (N + 3),
      (Complex.I / 2) *
        (ρ a 0 * (if b.1 = 1 then (Ωp : ℂ) else 0) +
         ρ a 1 * (if b.1 = 0 then (Ωp : ℂ) else if b.1 = 2 then (Ωc : ℂ) else 0) +
         ρ a 2 * (if b.1 = 1 then (Ωc : ℂ)
           else if 3 ≤ b.1 then (rfEntry Ω b : ℂ) else 0) +
         (if b.1 = 2 then ∑ n : Fin N, ρ a (rfLevelIndex n) * (Ω n : ℂ) else 0) -
         ((if a.1 = 1 then (Ωp : ℂ) else 0) * ρ 0 b +
          (if a.1 = 0 then (Ωp : ℂ) else if a.1 = 2 then (Ωc : ℂ) else 0) * ρ 1 b +
          (if a.1 = 1 then (Ωc : ℂ)
            else if 3 ≤ a.1 then (rfEntry Ω a : ℂ) else 0) * ρ 2 b +
          (if a.1 = 2 then ∑ n : Fin N, (Ω n : ℂ) * ρ (rfLevelIndex n) b else 0))) +
        lindbladRelaxation γ₂ ρ a b = 0 := fun a b ↦ by
    have h0 := congrArg (fun M ↦ M a b) hρ_ss
    rw [lindbladRHS_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      commutator_hamiltonian_apply, ← mul_assoc, hpref] at h0
    exact h0
  have hI2 : (-2 * Complex.I) * (Complex.I / 2) = 1 := by
    calc (-2 * Complex.I) * (Complex.I / 2) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by simp
  have hmul_I2 : ∀ z w : ℂ, (Complex.I / 2) * z + w = 0 → z + (-2 * Complex.I) * w = 0 := by
    intro z w h
    have hm := congrArg (fun u ↦ (-2 * Complex.I) * u) h
    rw [mul_add, ← mul_assoc, hI2, one_mul, mul_zero] at hm
    exact hm
  have e0R : ρ 0 2 * (S : ℂ) - (Ωp : ℂ) * r1R = 0 := by
    have h : ∑ n : Fin N, (Complex.I / 2) *
        (ρ 0 2 * ((Ω n ^ 2 : ℝ) : ℂ) - (Ωp : ℂ) * ((Ω n : ℂ) * ρ 1 (rfLevelIndex n))) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have h_n := congrArg (fun u ↦ (Ω n : ℂ) * u) (h_eq 0 (rfLevelIndex n))
      rw [mul_zero] at h_n
      refine Eq.trans ?_ h_n
      simp [lindbladRelaxation_def]; ring
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← Complex.ofReal_sum] at h
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero Complex.I_ne_zero two_ne_zero)
  have e1R : ρ 1 2 * (S : ℂ) - (Ωp : ℂ) * r0R - (Ωc : ℂ) * r2R +
      Complex.I * (γ₂ : ℂ) * r1R = 0 := by
    have h : ∑ n : Fin N, ((Complex.I / 2) *
        (ρ 1 2 * ((Ω n ^ 2 : ℝ) : ℂ) - (Ωp : ℂ) * ((Ω n : ℂ) * ρ 0 (rfLevelIndex n)) -
          (Ωc : ℂ) * ((Ω n : ℂ) * ρ 2 (rfLevelIndex n))) -
        ((γ₂ / 2 : ℝ) : ℂ) * ((Ω n : ℂ) * ρ 1 (rfLevelIndex n))) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have h_n := congrArg (fun u ↦ (Ω n : ℂ) * u) (h_eq 1 (rfLevelIndex n))
      rw [mul_zero] at h_n
      refine Eq.trans ?_ h_n
      simp [lindbladRelaxation_def]; ring
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum] at h
    have h' : (Complex.I / 2) * (ρ 1 2 * (S : ℂ) - (Ωp : ℂ) * r0R - (Ωc : ℂ) * r2R) +
        (-((γ₂ / 2 : ℝ) : ℂ) * r1R) = 0 := by linear_combination h
    have hm := hmul_I2 _ _ h'
    push_cast at hm
    linear_combination hm
  have e2R : ρ 2 2 * (S : ℂ) - (Ωc : ℂ) * r1R - rRR = 0 := by
    have h : ∑ n : Fin N, (Complex.I / 2) *
        (ρ 2 2 * ((Ω n ^ 2 : ℝ) : ℂ) - (Ωc : ℂ) * ((Ω n : ℂ) * ρ 1 (rfLevelIndex n)) -
          (Ω n : ℂ) * ∑ m : Fin N, (Ω m : ℂ) * ρ (rfLevelIndex m) (rfLevelIndex n)) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have h_n := congrArg (fun u ↦ (Ω n : ℂ) * u) (h_eq 2 (rfLevelIndex n))
      rw [mul_zero] at h_n
      refine Eq.trans ?_ h_n
      simp [lindbladRelaxation_def]; ring
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← Complex.ofReal_sum, hrRR_swap] at h
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero Complex.I_ne_zero two_ne_zero)
  have h_herm : ∀ a b : Fin (N + 3), star (ρ a b) = ρ b a := fun a b ↦ by
    simpa only [Matrix.conjTranspose_apply] using congrArg (fun M ↦ M b a) hρ_herm.eq
  have hI_s : star Complex.I = -Complex.I := by simp
  have hR_s : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun _ ↦ by simp
  have hRR_s : star rRR = rRR := by
    dsimp only [rRR]; rw [Complex.star_def, map_sum]
    simp_rw [map_mul, map_sum, Complex.conj_ofReal, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def,
      h_herm (rfLevelIndex k) (rfLevelIndex m)]
    ring
  have hr_rel : ∀ j : Fin (N + 3),
      ∑ n : Fin N, (Ω n : ℂ) * ρ (rfLevelIndex n) j =
        star (∑ n : Fin N, (Ω n : ℂ) * ρ j (rfLevelIndex n)) := fun j ↦ by
    rw [star_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul, hR_s, h_herm j (rfLevelIndex n), mul_comm]
  have hr_comm : ∀ a : Fin (N + 3), ∑ n : Fin N, ρ a (rfLevelIndex n) * (Ω n : ℂ) =
      ∑ n : Fin N, (Ω n : ℂ) * ρ a (rfLevelIndex n) :=
    fun a ↦ Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  have hγ_c : (γ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ₂.ne'
  have hΩp_c : (Ωp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩp.ne'
  have hΩc_c : (Ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩc.ne'
  have e00 : (ρ 0 1 - ρ 1 0) * (Ωp : ℂ) - 2 * Complex.I * (γ₂ : ℂ) * ρ 1 1 = 0 := by
    have h := hmul_I2 _ _ (by simpa [lindbladRelaxation_def] using h_eq 0 0); linear_combination h
  have e11 : (ρ 1 0 - ρ 0 1) * (Ωp : ℂ) + (ρ 1 2 - ρ 2 1) * (Ωc : ℂ) +
      2 * Complex.I * (γ₂ : ℂ) * ρ 1 1 = 0 := by
    have h := hmul_I2 _ _ (by simpa [lindbladRelaxation_def] using h_eq 1 1); linear_combination h
  have e22 : (ρ 2 1 - ρ 1 2) * (Ωc : ℂ) + (r2R - star r2R) = 0 := by
    have h := hmul_I2 _ _ (h_eq 2 2)
    simp only [lindbladRelaxation_def, fin_val_two_add_three, hr_comm 2, hr_rel 2,
      show ¬((2 : ℕ) = 0) by omega, show ¬((2 : ℕ) = 1) by omega,
      show ¬(3 ≤ (2 : ℕ)) by omega, and_self, or_self, ↓reduceIte, mul_zero, zero_mul,
      add_zero, zero_add] at h
    linear_combination h
  have e01 : (ρ 0 0 - ρ 1 1) * (Ωp : ℂ) + ρ 0 2 * (Ωc : ℂ) +
      Complex.I * (γ₂ : ℂ) * ρ 0 1 = 0 := by
    have h := hmul_I2 _ _ (by simpa [lindbladRelaxation_def] using h_eq 0 1)
    linear_combination h
  have e02 : ρ 0 1 * (Ωc : ℂ) - (Ωp : ℂ) * ρ 1 2 + r0R = 0 := by
    have h : ρ 0 1 * (Ωc : ℂ) + r0R - (Ωp : ℂ) * ρ 1 2 = 0 := by
      simpa [lindbladRelaxation_def, hr_comm 0] using h_eq 0 2
    linear_combination h
  have e12 : (ρ 1 1 - ρ 2 2) * (Ωc : ℂ) - (Ωp : ℂ) * ρ 0 2 + r1R +
      Complex.I * (γ₂ : ℂ) * ρ 1 2 = 0 := by
    have h := hmul_I2 _ _ (by simpa [lindbladRelaxation_def, hr_comm 1] using h_eq 1 2)
    linear_combination h
  have h21_eq : ρ 2 1 = ρ 1 2 := by
    have hmul : (ρ 1 2 - ρ 2 1) * (Ωc : ℂ) = 0 := by linear_combination e00 + e11
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hΩc_c)).symm
  have hr2R_s : star r2R = r2R := by
    have hsub : r2R - star r2R = 0 := by linear_combination e22 - (Ωc : ℂ) * h21_eq
    exact (sub_eq_zero.mp hsub).symm
  have hr1R_s : star r1R = r1R := by
    have hs := congrArg star e2R
    simp only [star_sub, star_mul, star_zero, h_herm 2 2, hR_s, hRR_s] at hs
    have hmul : (Ωc : ℂ) * (star r1R - r1R) = 0 := by linear_combination e2R - hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hΩc_c)
  have h20_eq : ρ 2 0 = ρ 0 2 := by
    have hs := congrArg star e0R
    simp only [star_sub, star_mul, star_zero, h_herm 0 2, hR_s, hr1R_s] at hs
    have hmul : (ρ 0 2 - ρ 2 0) * (S : ℂ) = 0 := by linear_combination e0R - hs
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hS)).symm
  have h10_eq : ρ 1 0 = -ρ 0 1 := by
    have hs := congrArg star e01
    simp only [star_add, star_sub, star_mul, star_zero, h_herm 0 0, h_herm 1 1, h_herm 0 2,
      h_herm 0 1, hI_s, hR_s, h20_eq] at hs
    have hmul : Complex.I * (γ₂ : ℂ) * (ρ 0 1 + ρ 1 0) = 0 := by linear_combination e01 - hs
    have hne : Complex.I * (γ₂ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hγ_c
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hmul).resolve_left hne)
  have h12_zero : ρ 1 2 = 0 := by
    have hs := congrArg star e12
    simp only [star_add, star_sub, star_mul, star_zero, h_herm 1 1, h_herm 2 2, h_herm 0 2,
      h_herm 1 2, hI_s, hR_s, h20_eq, hr1R_s, h21_eq] at hs
    have hmul : 2 * Complex.I * (γ₂ : ℂ) * ρ 1 2 = 0 := by linear_combination e12 - hs
    have hne : 2 * Complex.I * (γ₂ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hγ_c
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hr0R_s : star r0R = -r0R := by
    have hs := congrArg star e02
    simp only [star_add, star_sub, star_mul, star_zero, h_herm 0 1, hR_s, h10_eq, h12_zero] at hs
    have hadd : r0R + star r0R = 0 := by linear_combination e02 + hs + (Ωp : ℂ) * h12_zero
    exact eq_neg_of_add_eq_zero_right hadd
  have hr2R_zero : r2R = 0 := by
    have hs := congrArg star e1R
    simp only [star_add, star_sub, star_mul, star_zero, hI_s, hR_s, h12_zero, hr0R_s, hr2R_s,
      hr1R_s] at hs
    have hmul : -2 * (Ωc : ℂ) * r2R = 0 := by linear_combination e1R + hs - (S : ℂ) * h12_zero
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hΩc_c)
  have h01_eq : ρ 0 1 = Complex.I * ((γ₂ : ℂ) / (Ωp : ℂ)) * ρ 1 1 := by
    have h2 : 2 * (Ωp : ℂ) * ρ 0 1 = 2 * Complex.I * (γ₂ : ℂ) * ρ 1 1 := by
      linear_combination e00 + (Ωp : ℂ) * h10_eq
    field_simp [hΩp_c]; linear_combination (1 / 2 : ℂ) * h2
  have hr0R_eq : r0R = -Complex.I * ((γ₂ : ℂ) * (Ωc : ℂ) / (Ωp : ℂ)) * ρ 1 1 := by
    have h1 : r0R = -(Ωc : ℂ) * ρ 0 1 := by linear_combination e02 + (Ωp : ℂ) * h12_zero
    rw [h1, h01_eq]; ring
  have hr1R_eq : r1R = -(Ωc : ℂ) * ρ 1 1 := by
    have h1 : Complex.I * (γ₂ : ℂ) * r1R = (Ωp : ℂ) * r0R := by
      linear_combination e1R - (S : ℂ) * h12_zero + (Ωc : ℂ) * hr2R_zero
    rw [hr0R_eq] at h1
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hγ_c)
    rw [h1]; field_simp [hΩp_c]
  have h02_eq : ρ 0 2 = -((Ωp : ℂ) * (Ωc : ℂ) / (S : ℂ)) * ρ 1 1 := by
    have h1 : ρ 0 2 * (S : ℂ) = (Ωp : ℂ) * r1R := by linear_combination e0R
    rw [hr1R_eq] at h1; field_simp [hS]; linear_combination h1
  have h00_eq : ρ 0 0 =
      ((((Ωp : ℂ) ^ 2 + (γ₂ : ℂ) ^ 2) * (S : ℂ) +
        (Ωc : ℂ) ^ 2 * (Ωp : ℂ) ^ 2) / ((Ωp : ℂ) ^ 2 * (S : ℂ))) * ρ 1 1 := by
    have h1 : (Ωp : ℂ) * ρ 0 0 =
        (Ωp : ℂ) * ρ 1 1 - (Ωc : ℂ) * ρ 0 2 - Complex.I * (γ₂ : ℂ) * ρ 0 1 := by
      linear_combination e01
    rw [h02_eq, h01_eq] at h1
    field_simp [hΩp_c, hS] at h1 ⊢
    have h1' : (Ωp : ℂ) ^ 2 * ρ 0 0 * (S : ℂ) =
        (Ωp : ℂ) ^ 2 * ρ 1 1 * (S : ℂ) + (Ωc : ℂ) ^ 2 * (Ωp : ℂ) ^ 2 * ρ 1 1 -
          Complex.I ^ 2 * (γ₂ : ℂ) ^ 2 * ρ 1 1 * (S : ℂ) := by linear_combination h1
    rw [Complex.I_sq] at h1'; linear_combination h1'
  have h22_eq : ρ 2 2 = ((Ωp : ℂ) ^ 2 / (S : ℂ)) * ρ 1 1 := by
    have h1 : (Ωc : ℂ) * ρ 2 2 = (Ωc : ℂ) * ρ 1 1 - (Ωp : ℂ) * ρ 0 2 + r1R := by
      linear_combination -e12 + Complex.I * (γ₂ : ℂ) * h12_zero
    rw [h02_eq, hr1R_eq] at h1
    have hmul : (Ωc : ℂ) * (ρ 2 2 - ((Ωp : ℂ) ^ 2 / (S : ℂ)) * ρ 1 1) = 0 := by
      calc (Ωc : ℂ) * (ρ 2 2 - ((Ωp : ℂ) ^ 2 / (S : ℂ)) * ρ 1 1)
          = (Ωc : ℂ) * ρ 2 2 - (Ωc : ℂ) * (((Ωp : ℂ) ^ 2 / (S : ℂ)) * ρ 1 1) := by ring
        _ = ((Ωc : ℂ) * ρ 1 1 - (Ωp : ℂ) * (-((Ωp : ℂ) * (Ωc : ℂ) / (S : ℂ)) * ρ 1 1) +
              -(Ωc : ℂ) * ρ 1 1) - (Ωc : ℂ) * (((Ωp : ℂ) ^ 2 / (S : ℂ)) * ρ 1 1) := by rw [h1]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hΩc_c)
  have hrRR_eq : rRR = ((Ωp : ℂ) ^ 2 + (Ωc : ℂ) ^ 2) * ρ 1 1 := by
    have h1 : rRR = ρ 2 2 * (S : ℂ) - (Ωc : ℂ) * r1R := by linear_combination -e2R
    rw [h1, h22_eq, hr1R_eq]; field_simp [hS]; ring
  have hrf_row_sum : ∀ n : Fin N,
      ∑ m : Fin N, (Ω m : ℂ) * ρ (rfLevelIndex n) (rfLevelIndex m) =
        ((Ω n : ℂ) / (S : ℂ)) * rRR := fun n ↦ by
    have hterm_m : ∀ m : Fin N, (Ω m : ℂ) * ρ (rfLevelIndex n) (rfLevelIndex m) =
        ((Ω n : ℂ) / (S : ℂ)) *
          ((Ω m : ℂ) * ∑ k : Fin N, (Ω k : ℂ) * ρ (rfLevelIndex k) (rfLevelIndex m)) :=
      fun m ↦ by rw [hrow_rf n (rfLevelIndex m)]; ring
    rw [Finset.sum_congr rfl (fun m _ ↦ hterm_m m), ← Finset.mul_sum, hrRR_swap]
  have htr : ρ 0 0 + ρ 1 1 + ρ 2 2 + rRR / (S : ℂ) = 1 := by
    have h1 := hρ_tr
    simp only [Matrix.trace, Matrix.diag] at h1
    rw [sum_fin_add_three] at h1
    have hrf : ∑ n : Fin N, ρ (rfLevelIndex n) (rfLevelIndex n) = rRR / (S : ℂ) := by
      have hterm : ∀ n : Fin N, ρ (rfLevelIndex n) (rfLevelIndex n) =
          ((Ω n ^ 2 : ℝ) : ℂ) * (rRR / (S : ℂ) ^ 2) := fun n ↦ by
        rw [hcol_rf (rfLevelIndex n) n, hrf_row_sum n]; push_cast; ring
      rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), ← Finset.sum_mul, ← Complex.ofReal_sum]
      change (S : ℂ) * (rRR / (S : ℂ) ^ 2) = rRR / (S : ℂ)
      field_simp [hS]
    rwa [hrf] at h1
  set D : ℝ := steadyStateDenom Ωp Ωc γ₂ Ω
  have hD : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (steadyStateDenom_pos hΩp Ωc γ₂ Ω).ne'
  have h11_val : ρ 1 1 = ((Ωp ^ 2 * S / D : ℝ) : ℂ) := by
    rw [h00_eq, h22_eq, hrRR_eq] at htr
    have hD_c : (D : ℂ) = ((γ₂ : ℂ) ^ 2 + 2 * (Ωp : ℂ) ^ 2) * (S : ℂ) +
        2 * (Ωp : ℂ) ^ 2 * ((Ωc : ℂ) ^ 2 + (Ωp : ℂ) ^ 2) := by
      dsimp only [D]
      rw [steadyStateDenom_def, show (∑ n : Fin N, Ω n ^ 2) = S from rfl]; push_cast; rfl
    push_cast; field_simp [hΩp_c, hS, hD] at htr ⊢; rw [hD_c]; linear_combination htr
  have h00_val : ρ 0 0 = ((((Ωp ^ 2 + γ₂ ^ 2) * S + Ωc ^ 2 * Ωp ^ 2) / D : ℝ) : ℂ) := by
    rw [h00_eq, h11_val]; push_cast; field_simp [hΩp_c, hS, hD]
  have h01_val : ρ 0 1 = Complex.I * ((γ₂ * Ωp * S / D : ℝ) : ℂ) := by
    rw [h01_eq, h11_val]; push_cast; field_simp [hΩp_c, hD]
  have h02_val : ρ 0 2 = ((-(Ωc * Ωp ^ 3 / D) : ℝ) : ℂ) := by
    rw [h02_eq, h11_val]; push_cast; field_simp [hS, hD]
  have h22_val : ρ 2 2 = ((Ωp ^ 4 / D : ℝ) : ℂ) := by
    rw [h22_eq, h11_val]; push_cast; field_simp [hS, hD]
  have hr0R_val : r0R = -Complex.I * ((γ₂ * Ωc * Ωp * S / D : ℝ) : ℂ) := by
    rw [hr0R_eq, h11_val]; push_cast; field_simp [hΩp_c, hD]
  have hr1R_val : r1R = ((-(Ωc * Ωp ^ 2 * S / D) : ℝ) : ℂ) := by
    rw [hr1R_eq, h11_val]; push_cast; field_simp [hD]
  have hrRR_val : rRR = ((Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) * S / D : ℝ) : ℂ) := by
    rw [hrRR_eq, h11_val]; push_cast; field_simp [hD]
  have hS_def : (∑ n : Fin N, Ω n ^ 2) = S := rfl
  have hD_def : steadyStateDenom Ωp Ωc γ₂ Ω = D := rfl
  ext i j
  induction i using fin_add_three_rec <;> induction j using fin_add_three_rec
  · rw [h00_val, steadyStateRho_zero_zero]
  · rw [h01_val, steadyStateRho_zero_one]
  · rw [h02_val, steadyStateRho_zero_two]
  · rename_i n
    rw [hcol_rf 0 n, steadyStateRho_zero_rf, hD_def]
    change ((Ω n : ℂ) / (S : ℂ)) * r0R = -Complex.I * ((γ₂ * Ω n * Ωc * Ωp / D : ℝ) : ℂ)
    rw [hr0R_val]; push_cast; field_simp [hS, hD]
  · rw [← h_herm 0 1, h01_val, steadyStateRho_one_zero, hS_def, hD_def]; simp
  · rw [h11_val, steadyStateRho_one_one]
  · rw [h12_zero, steadyStateRho_one_two]
  · rename_i n
    rw [hcol_rf 1 n, steadyStateRho_one_rf, hD_def]
    change ((Ω n : ℂ) / (S : ℂ)) * r1R = ((-(Ω n * Ωc * Ωp ^ 2 / D) : ℝ) : ℂ)
    rw [hr1R_val]; push_cast; field_simp [hS, hD]
  · rw [← h_herm 0 2, h02_val, steadyStateRho_two_zero, hD_def]; simp
  · rw [← h_herm 1 2, h12_zero, star_zero, steadyStateRho_two_one]
  · rw [h22_val, steadyStateRho_two_two]
  · rename_i n
    rw [hcol_rf 2 n, steadyStateRho_two_rf]
    change ((Ω n : ℂ) / (S : ℂ)) * r2R = 0; rw [hr2R_zero, mul_zero]
  · rename_i m
    rw [hrow_rf m 0, hr_rel 0, steadyStateRho_rf_zero, hD_def]
    change ((Ω m : ℂ) / (S : ℂ)) * star r0R = Complex.I * ((γ₂ * Ω m * Ωc * Ωp / D : ℝ) : ℂ)
    rw [hr0R_val, star_mul, star_neg, hI_s, hR_s]; push_cast; field_simp [hS, hD]
  · rename_i m
    rw [hrow_rf m 1, hr_rel 1, steadyStateRho_rf_one, hD_def]
    change ((Ω m : ℂ) / (S : ℂ)) * star r1R = ((-(Ω m * Ωc * Ωp ^ 2 / D) : ℝ) : ℂ)
    rw [hr1R_val, hR_s]; push_cast; field_simp [hS, hD]
  · rename_i m
    rw [hrow_rf m 2, hr_rel 2, steadyStateRho_rf_two]
    change ((Ω m : ℂ) / (S : ℂ)) * star r2R = 0; rw [hr2R_zero, star_zero, mul_zero]
  · rename_i m n
    rw [hcol_rf (rfLevelIndex m) n, hrf_row_sum m, hrRR_val, steadyStateRho_rf_rf, hS_def, hD_def]
    push_cast; field_simp [hS, hD]

/-- Unconditional steady-state uniqueness in the single-band case (`N = 1`): for `0 < ħ`,
`0 < Ωp`, `0 < Ωc`, `0 < γ₂`, and `Ω 0 ≠ 0`, `darkRydbergSubspace Ω` is trivial, so
`steadyStateRho Ωp Ωc γ₂ Ω` is the unique positive-semidefinite unit-trace steady state of
`lindbladRHS ħ Ωp Ωc γ₂ Ω`. -/
theorem steadyState_unique_singleBand {ħ Ωp Ωc γ₂ : ℝ}
    (hħ : 0 < ħ) (hΩp : 0 < Ωp) (hΩc : 0 < Ωc) (hγ₂ : 0 < γ₂)
    {Ω : Fin 1 → ℝ} (hΩ : Ω 0 ≠ 0)
    {ρ : Matrix (Fin 4) (Fin 4) ℂ}
    (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1)
    (hρ_ss : lindbladRHS ħ Ωp Ωc γ₂ Ω ρ = 0) :
    ρ = steadyStateRho Ωp Ωc γ₂ Ω := by
  have hS : ∑ n : Fin 1, Ω n ^ 2 ≠ 0 := by rw [Fin.sum_univ_one]; exact pow_ne_zero 2 hΩ
  have hdark : HasZeroDarkPopulation Ω ρ := fun v hv ↦ by
    rw [mem_darkRydbergSubspace_iff, Fin.sum_univ_one] at hv
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp [(mul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr hΩ)]
  exact steadyState_unique_of_darkPopulationZero hħ hΩp hΩc hγ₂ hS hρ_psd hρ_tr hρ_ss hdark

/-! ### Dark-Subspace Non-Uniqueness and Explicit Counterexamples -/

private theorem pureDarkState_isSteadyState {N : ℕ} {ħ : ℝ} (hħ : 0 < ħ) (Ωp Ωc γ₂ : ℝ)
    {Ω : Fin N → ℝ} {v : Fin N → ℂ} (hv_dark : v ∈ darkRydbergSubspace Ω)
    (hv_norm : ∑ n : Fin N, star (v n) * v n = 1) :
    let ρ := Matrix.vecMulVec (embedRfVec v) (star (embedRfVec v))
    ρ.IsHermitian ∧ ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      lindbladRHS ħ Ωp Ωc γ₂ Ω ρ = 0 ∧ ρ 0 1 = 0 := by
  intro ρ
  rw [mem_darkRydbergSubspace_iff] at hv_dark
  have hpsd : ρ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  refine ⟨hpsd.isHermitian, hpsd, ?_, ?_, ?_⟩
  · simp only [ρ, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [sum_fin_add_three]
    simp only [embedRfVec_zero, embedRfVec_one, embedRfVec_two, embedRfVec_rf, star_zero,
      mul_zero, add_zero, zero_add]
    rw [← hv_norm]
    exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  · ext i j
    simp only [Matrix.zero_apply, lindbladRHS_def, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, commutator_hamiltonian_apply, lindbladRelaxation_def]
    have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
    have hpref : (Complex.I / (ħ : ℂ)) * ((ħ / 2 : ℝ) : ℂ) = Complex.I / 2 := by
      push_cast; field_simp [hħ_c]
    rw [← mul_assoc, hpref]
    have hsum_col : ∑ n : Fin N, ρ i (rfLevelIndex n) * (Ω n : ℂ) = 0 := by
      have hterm : ∀ n : Fin N, ρ i (rfLevelIndex n) * (Ω n : ℂ) =
          embedRfVec v i * star ((Ω n : ℂ) * v n) := fun n ↦ by
        simp only [ρ, Matrix.vecMulVec_apply, Pi.star_apply, embedRfVec_rf, star_mul,
          Complex.star_def, Complex.conj_ofReal]
        ring
      rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), ← Finset.mul_sum, ← star_sum, hv_dark,
        star_zero, mul_zero]
    have hsum_row : ∑ n : Fin N, (Ω n : ℂ) * ρ (rfLevelIndex n) j = 0 := by
      have hterm : ∀ n : Fin N, (Ω n : ℂ) * ρ (rfLevelIndex n) j =
          ((Ω n : ℂ) * v n) * star (embedRfVec v j) := fun n ↦ by
        simp only [ρ, Matrix.vecMulVec_apply, Pi.star_apply, embedRfVec_rf]
        ring
      rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), ← Finset.sum_mul, hv_dark, zero_mul]
    rw [hsum_col, hsum_row]
    dsimp only [ρ]
    induction i using fin_add_three_rec <;> induction j using fin_add_three_rec <;>
      simp [Matrix.vecMulVec_apply]
  · simp [ρ, Matrix.vecMulVec_apply]

/-- Pure dark-state density matrix `|d⟩⟨d|` for `2 ≤ N` supported on the first two
radio-frequency Rydberg levels and orthogonal to `Ω`. -/
noncomputable def darkSteadyStateRho {N : ℕ} (hN : 2 ≤ N) (Ω : Fin N → ℝ) :
    Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ :=
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨1, by omega⟩
  let normSq : ℝ := Ω p ^ 2 + Ω q ^ 2
  let v : Fin N → ℂ := fun n ↦
    if normSq = 0 then
      if n = p then 1 else 0
    else if n = p then ((Ω q / Real.sqrt normSq : ℝ) : ℂ)
    else if n = q then ((-(Ω p / Real.sqrt normSq) : ℝ) : ℂ)
    else 0
  Matrix.vecMulVec (embedRfVec v) (star (embedRfVec v))

/-- Definitional unfolding of `darkSteadyStateRho`. -/
theorem darkSteadyStateRho_def {N : ℕ} (hN : 2 ≤ N) (Ω : Fin N → ℝ) :
    darkSteadyStateRho hN Ω =
      let p : Fin N := ⟨0, by omega⟩
      let q : Fin N := ⟨1, by omega⟩
      let normSq : ℝ := Ω p ^ 2 + Ω q ^ 2
      let v : Fin N → ℂ := fun n ↦
        if normSq = 0 then
          if n = p then 1 else 0
        else if n = p then ((Ω q / Real.sqrt normSq : ℝ) : ℂ)
        else if n = q then ((-(Ω p / Real.sqrt normSq) : ℝ) : ℂ)
        else 0
      Matrix.vecMulVec (embedRfVec v) (star (embedRfVec v)) := by rfl

/-- Multi-band dark-state steady-state non-uniqueness (`2 ≤ N`): under the simplified relaxation
operator `lindbladRelaxation` with `0 < ħ`, `0 < Ωp`, `0 < γ₂`, arbitrary `Ωc`, and any nonzero
radio-frequency Rabi vector `Ω` (`∑ n, Ω n ^ 2 ≠ 0`), `darkSteadyStateRho hN Ω` is Hermitian,
positive semidefinite, unit trace, and stationary under `lindbladRHS ħ Ωp Ωc γ₂ Ω`, yet its
probe coherence entry `(0, 1)` vanishes and differs from `steadyStateRho Ωp Ωc γ₂ Ω 0 1`. -/
theorem exists_darkSteadyState_counterexample {N : ℕ} (hN : 2 ≤ N) {ħ Ωp γ₂ : ℝ}
    (hħ : 0 < ħ) (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) (Ωc : ℝ)
    {Ω : Fin N → ℝ} (hΩ : ∑ n : Fin N, Ω n ^ 2 ≠ 0) :
    let ρd := darkSteadyStateRho hN Ω
    ρd.IsHermitian ∧
      ρd.PosSemidef ∧
      Matrix.trace ρd = 1 ∧
      lindbladRHS ħ Ωp Ωc γ₂ Ω ρd = 0 ∧
      ρd 0 1 = 0 ∧
      ρd 0 1 ≠ steadyStateRho Ωp Ωc γ₂ Ω 0 1 := by
  intro ρd
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨1, by omega⟩
  have hpq : p ≠ q := fun h ↦ by simpa [p, q] using congrArg Fin.val h
  let normSq : ℝ := Ω p ^ 2 + Ω q ^ 2
  let v : Fin N → ℂ := fun n ↦
    if normSq = 0 then
      if n = p then 1 else 0
    else if n = p then ((Ω q / Real.sqrt normSq : ℝ) : ℂ)
    else if n = q then ((-(Ω p / Real.sqrt normSq) : ℝ) : ℂ)
    else 0
  have hv_props : v ∈ darkRydbergSubspace Ω ∧ ∑ n : Fin N, star (v n) * v n = 1 := by
    rw [mem_darkRydbergSubspace_iff]
    by_cases h0 : normSq = 0
    · have hp0 : Ω p = 0 := sq_eq_zero_iff.mp
        (by dsimp [normSq] at h0; nlinarith [sq_nonneg (Ω p), sq_nonneg (Ω q)])
      refine ⟨Finset.sum_eq_zero fun n _ ↦ ?_, ?_⟩
      · dsimp only [v]; simp only [h0, ↓reduceIte]; split_ifs with hnp <;> simp [hnp, hp0]
      · have hterm : ∀ n : Fin N, star (v n) * v n = if n = p then 1 else 0 := fun n ↦ by
          dsimp only [v]; simp only [h0, ↓reduceIte]; split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), Finset.sum_ite_eq']; simp
    · have hpos : 0 < normSq :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg (Ω p)) (sq_nonneg (Ω q))) (Ne.symm h0)
      have hs_mul_c : (Real.sqrt normSq : ℂ) * (Real.sqrt normSq : ℂ) = (normSq : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hpos.le
      have hnorm_c : (normSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      refine ⟨?_, ?_⟩
      · have hterm : ∀ n : Fin N, (Ω n : ℂ) * v n =
            (if n = p then ((Ω p * Ω q / Real.sqrt normSq : ℝ) : ℂ) else 0) +
              (if n = q then ((-(Ω q * Ω p / Real.sqrt normSq) : ℝ) : ℂ) else 0) := fun n ↦ by
          dsimp only [v]; simp only [h0, ↓reduceIte]
          by_cases hnp : n = p
          · subst hnp; simp only [↓reduceIte, hpq]; push_cast; ring
          · by_cases hnq : n = q
            · subst hnq; simp only [hnp, ↓reduceIte]; push_cast; ring
            · simp [hnp, hnq]
        rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; push_cast; ring
      · have hterm : ∀ n : Fin N, star (v n) * v n =
            (if n = p then ((Ω q ^ 2 / normSq : ℝ) : ℂ) else 0) +
              (if n = q then ((Ω p ^ 2 / normSq : ℝ) : ℂ) else 0) := fun n ↦ by
          dsimp only [v]; simp only [h0, ↓reduceIte]
          by_cases hnp : n = p
          · subst hnp; simp only [↓reduceIte, hpq, Complex.star_def, Complex.conj_ofReal]
            push_cast; rw [div_mul_div_comm, hs_mul_c, sq, add_zero]
          · by_cases hnq : n = q
            · subst hnq; simp only [hnp, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
              push_cast; rw [neg_mul_neg, div_mul_div_comm, hs_mul_c, sq, zero_add]
            · simp [hnp, hnq]
        rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        push_cast; field_simp [hnorm_c]; dsimp only [normSq]; push_cast; ring
  have hbase := pureDarkState_isSteadyState hħ Ωp Ωc γ₂ hv_props.1 hv_props.2
  have hρd_eq : ρd = Matrix.vecMulVec (embedRfVec v) (star (embedRfVec v)) := rfl
  rw [hρd_eq]
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, ?_⟩
  rw [hbase.2.2.2.2]
  intro h_eq
  have him := congrArg Complex.im h_eq.symm
  rw [im_steadyStateRho_zero_one hΩp hγ₂ Ωc Ω, Complex.zero_im] at him
  have hS_pos : 0 < ∑ n : Fin N, Ω n ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun n _ ↦ sq_nonneg (Ω n)) (Ne.symm hΩ)
  have hnum_pos : 0 < rho0 Ωp γ₂ * ∑ n : Fin N, Ω n ^ 2 :=
    mul_pos (rho0_pos hΩp hγ₂) hS_pos
  have hden_pos : 0 < (∑ n : Fin N, Ω n ^ 2) + saturationGamma Ωp Ωc γ₂ ^ 2 :=
    add_pos hS_pos (pow_pos (saturationGamma_pos hΩp hγ₂) 2)
  exact (div_pos hnum_pos hden_pos).ne' him

/-- Concrete dual-band (`N = 2`) counterexample at strictly positive physical parameters
`ħ = 1`, `Ωp = 1`, `Ωc = 1`, `γ₂ = 1`, and `Ω = ![1, 1]`: there exists a `5 × 5` Hermitian,
positive-semidefinite, unit-trace density matrix solving `lindbladRHS 1 1 1 1 ![1, 1] ρ = 0`
whose `(0, 1)` probe coherence vanishes and differs from `steadyStateRho 1 1 1 ![1, 1] 0 1`. -/
theorem exists_dualBand_darkSteadyState_counterexample :
    ∃ ρ : Matrix (Fin 5) (Fin 5) ℂ,
      ρ.IsHermitian ∧
        ρ.PosSemidef ∧
        Matrix.trace ρ = 1 ∧
        lindbladRHS 1 1 1 1 ![1, 1] ρ = 0 ∧
        ρ 0 1 = 0 ∧
        ρ 0 1 ≠ steadyStateRho 1 1 1 ![1, 1] 0 1 := by
  have hΩ : ∑ n : Fin 2, (![1, 1] : Fin 2 → ℝ) n ^ 2 ≠ 0 := by
    rw [Fin.sum_univ_two]
    norm_num
  exact ⟨darkSteadyStateRho (N := 2) le_rfl ![1, 1],
    exists_darkSteadyState_counterexample le_rfl zero_lt_one zero_lt_one zero_lt_one 1 hΩ⟩

end Papers.arxiv_2505_24168
