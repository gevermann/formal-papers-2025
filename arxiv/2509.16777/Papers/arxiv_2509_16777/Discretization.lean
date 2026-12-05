module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2509_16777.ContinuousDilation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discretization of the Dilation Triple and SBP Operators (Section 2.2)

Formalization of Section 2.2 of Seonggeun Park, *Explicit Quantum Circuits for Simulating
Linear Differential Equations via Dilation* (`arXiv:2509.16777`, `main.tex:270-393`).

## Main definitions

* `Papers.arxiv_2509_16777.gridStep`, `gridNode`: mesh size `h = 1 / M` and nodes
  `p_j = j / M` (`main.tex:272-273`).
* `Papers.arxiv_2509_16777.normConstSq`, `normConst`, `discreteProfileVec`, `ketRh`:
  normalization constant `C_{M,θ}` and discrete ancillary state `|r_h⟩` (`eq:rh`).
* `Papers.arxiv_2509_16777.midIndices`, `braLh`: mid-index set `I_mid` and evaluation
  functional `⟨l_h|` (`eq:lh`).
* `Papers.arxiv_2509_16777.sbpP`, `sbpH`, `sbpD`, `sbpB`, `splitOpGh`, `satOpGhTilde`,
  `opFhTilde`, `opFh`: the second-order SBP operators (`eq:SBP-DH`–`eq:Fh`).

## Main results

* `Papers.arxiv_2509_16777.normConstSq_bounds`: Lemma 3 (`lem:CM-bounds`, `eq:CM-bound`),
  proving `M / (2β + 1) ≤ C_{M,θ}^2 ≤ M / (2β + 1) + 1` for `M ≥ 1` and `β ≥ 0`.
* `Papers.arxiv_2509_16777.braLh_dot_ketRh`: exact normalization `⟨l_h | r_h⟩ = 1`
  (`main.tex:316`).
* `Papers.arxiv_2509_16777.sbp_identity`: the summation-by-parts identity
  `H D + (H D)ᴴ = B` (`eq:SBP-identity`).
* `Papers.arxiv_2509_16777.sat_energy_balance` and `energy_balance_sign_counterexample`:
  SAT energy balance (`eq:energy-balance`–`eq:tau-choice`), establishing the exact
  `-θ κ(t) |u_M|^2` sign needed for cancellation at `τ_M = θ κ(t) / 2`.
* `Papers.arxiv_2509_16777.satOpGhTilde_H_skew`, `opFhTilde_mem_skewAdjoint`,
  `opFh_mem_skewAdjoint`, and `opFh_sub_opFhTilde_corner_support`: exact skew-Hermiticity of
  `G̃_h` (in the `H`-inner product), `F̃_h`, and `F_h` (in `ℓ²`), and corner support of
  `Δ_h = F_h - F̃_h` (`eq:Gh-tilde`–`eq:Fh`).
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2509_16777

section GridAndStates

/-- Mesh size `h = 1 / M` (`main.tex:272`). -/
noncomputable def gridStep (M : ℕ) : ℝ :=
  1 / (M : ℝ)

theorem gridStep_eq (M : ℕ) : gridStep M = 1 / (M : ℝ) := by
  unfold gridStep; rfl

theorem gridStep_pos {M : ℕ} (hM : 0 < M) : 0 < gridStep M := by
  unfold gridStep; positivity

theorem gridStep_le_one {M : ℕ} (hM : 0 < M) : gridStep M ≤ 1 := by
  unfold gridStep
  exact div_le_one_of_le₀ (by exact_mod_cast hM) (by positivity)

theorem gridStep_inv (M : ℕ) : (gridStep M)⁻¹ = (M : ℝ) := by
  unfold gridStep; simp

/-- Grid node `p_j = j / M` for `j ∈ {0, ..., M}` (`main.tex:273`). -/
noncomputable def gridNode (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  (j.val : ℝ) / (M : ℝ)

theorem gridNode_eq (M : ℕ) (j : Fin (M + 1)) : gridNode M j = (j.val : ℝ) / (M : ℝ) := by
  unfold gridNode; rfl

theorem gridNode_zero (M : ℕ) : gridNode M 0 = 0 := by
  simp [gridNode]

theorem gridNode_one {M : ℕ} (hM : 0 < M) : gridNode M ⟨1, by omega⟩ = gridStep M := by
  simp [gridNode, gridStep]

theorem gridNode_last {M : ℕ} (hM : 0 < M) : gridNode M (Fin.last M) = 1 := by
  unfold gridNode
  simp [hM.ne']

theorem gridNode_nonneg (M : ℕ) (j : Fin (M + 1)) : 0 ≤ gridNode M j := by
  unfold gridNode
  positivity

theorem gridNode_le_one {M : ℕ} (hM : 0 < M) (j : Fin (M + 1)) : gridNode M j ≤ 1 := by
  unfold gridNode
  rw [div_le_one (by positivity : (0 : ℝ) < M)]
  exact_mod_cast Nat.le_of_lt_succ j.isLt

/-- Squared normalization constant `C_{M,θ}^2 = ∑_{j=0}^M p_j^{2β}` (`eq:rh`). -/
noncomputable def normConstSq (M : ℕ) (β : ℝ) : ℝ :=
  ∑ j : Fin (M + 1), gridNode M j ^ (2 * β)

theorem normConstSq_eq (M : ℕ) (β : ℝ) :
    normConstSq M β = ∑ j : Fin (M + 1), gridNode M j ^ (2 * β) := by
  unfold normConstSq; rfl

/-- Normalization constant `C_{M,θ} = (∑_{j=0}^M p_j^{2β})^{1/2}` (`eq:rh`). -/
noncomputable def normConst (M : ℕ) (β : ℝ) : ℝ :=
  Real.sqrt (normConstSq M β)

theorem normConst_eq (M : ℕ) (β : ℝ) : normConst M β = Real.sqrt (normConstSq M β) := by
  unfold normConst; rfl

theorem one_le_normConstSq {M : ℕ} (hM : 0 < M) (β : ℝ) : 1 ≤ normConstSq M β := by
  unfold normConstSq
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))), 0 ≤ gridNode M j ^ (2 * β) :=
    fun j _ ↦ Real.rpow_nonneg (gridNode_nonneg M j) _
  have hlast := Finset.single_le_sum hnonneg (Finset.mem_univ (Fin.last M))
  rw [gridNode_last hM, Real.one_rpow] at hlast
  exact hlast

theorem normConstSq_pos {M : ℕ} (hM : 0 < M) (β : ℝ) : 0 < normConstSq M β :=
  lt_of_lt_of_le zero_lt_one (one_le_normConstSq hM β)

theorem normConst_pos {M : ℕ} (hM : 0 < M) (β : ℝ) : 0 < normConst M β :=
  Real.sqrt_pos.mpr (normConstSq_pos hM β)

theorem normConst_sq {M : ℕ} (hM : 0 < M) (β : ℝ) : normConst M β ^ 2 = normConstSq M β :=
  Real.sq_sqrt (normConstSq_pos hM β).le

/-- Unnormalized discrete profile vector `g = (g(p_0), ..., g(p_M))ᵀ` with `g(p) = p^β`
(`main.tex:403`). -/
noncomputable def discreteProfileVec (M : ℕ) (β : ℝ) : Fin (M + 1) → ℂ :=
  fun j ↦ ((gridNode M j ^ β : ℝ) : ℂ)

theorem discreteProfileVec_apply (M : ℕ) (β : ℝ) (j : Fin (M + 1)) :
    discreteProfileVec M β j = ((gridNode M j ^ β : ℝ) : ℂ) := by
  unfold discreteProfileVec; rfl

/-- Normalized discrete ancillary state `|r_h⟩ = C_{M,θ}^{-1} ∑_{j=0}^M p_j^β |j⟩` (`eq:rh`). -/
noncomputable def ketRh (M : ℕ) (β : ℝ) : EuclideanSpace ℂ (Fin (M + 1)) :=
  WithLp.toLp 2 fun j ↦ (((normConst M β)⁻¹ : ℝ) : ℂ) * discreteProfileVec M β j

theorem ketRh_apply (M : ℕ) (β : ℝ) (j : Fin (M + 1)) :
    (ketRh M β).ofLp j = (((normConst M β)⁻¹ : ℝ) : ℂ) * discreteProfileVec M β j := by
  unfold ketRh; rfl

/-- Expansion of `|r_h⟩` in the computational basis `Cslib.Quantum.ket`. -/
theorem ketRh_eq_sum_ket (M : ℕ) (β : ℝ) :
    ketRh M β =
      ∑ j : Fin (M + 1),
        ((((normConst M β)⁻¹ * gridNode M j ^ β : ℝ) : ℂ)) • Cslib.Quantum.ket j := by
  have h := Cslib.Quantum.sum_smul_ket (ketRh M β)
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [ketRh, discreteProfileVec]

/-- `|r_h⟩` is a unit vector in `EuclideanSpace ℂ (Fin (M + 1))`. -/
theorem norm_ketRh {M : ℕ} (hM : 0 < M) (β : ℝ) : ‖ketRh M β‖ = 1 := by
  have hsq : ‖ketRh M β‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin (M + 1),
        ‖(ketRh M β).ofLp j‖ ^ 2 = (normConstSq M β)⁻¹ * gridNode M j ^ (2 * β) := by
      intro j
      simp only [ketRh, discreteProfileVec, WithLp.ofLp_toLp, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, normConst_sq hM]
      congr 1
      have hp := gridNode_nonneg M j
      rw [← Real.rpow_natCast (gridNode M j ^ β) 2, ← Real.rpow_mul hp]
      push_cast
      ring_nf
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ (normConstSq_pos hM β).ne'
  nlinarith [norm_nonneg (ketRh M β)]

/-- **Lemma 3** (`lem:CM-bounds`, `eq:CM-bound`, `main.tex:289-304`):
For `M ≥ 1` and `β ≥ 0`,
`M / (2β + 1) ≤ C_{M,θ}^2 ≤ M / (2β + 1) + 1`. -/
theorem normConstSq_bounds {M : ℕ} (hM : 0 < M) {β : ℝ} (hβ : 0 ≤ β) :
    (M : ℝ) / (2 * β + 1) ≤ normConstSq M β ∧
      normConstSq M β ≤ (M : ℝ) / (2 * β + 1) + 1 := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · unfold normConstSq
    simp only [mul_zero, Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  · set α : ℝ := 2 * β
    have hα_pos : 0 < α := by positivity
    have hM_pos : (0 : ℝ) < M := by positivity
    have hsum_eq : normConstSq M β =
        (∑ k ∈ Finset.range M, ((k + 1 : ℝ) ^ α)) / (M : ℝ) ^ α := by
      unfold normConstSq
      rw [Fin.sum_univ_succ, gridNode_zero, Real.zero_rpow hα_pos.ne', zero_add, Finset.sum_div]
      have hsucc : ∑ i : Fin M, gridNode M i.succ ^ (2 * β) =
          ∑ i : Fin M, (((i.val : ℝ) + 1) / (M : ℝ)) ^ α := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [gridNode, α]
      rw [hsucc, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (((k : ℝ) + 1) / (M : ℝ)) ^ α) M]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.div_rpow (by positivity) hM_pos.le]
    have hint_total : ∫ x in (0 : ℝ)..(M : ℝ), x ^ α = (M : ℝ) ^ (α + 1) / (α + 1) := by
      rw [integral_rpow (Or.inl (by linarith : -1 < α))]
      rw [Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero]
    have hmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a ^ α ≤ b ^ α :=
      fun ha hab ↦ Real.rpow_le_rpow ha hab hα_pos.le
    have hint_cont : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Icc 0 (M : ℝ)) :=
      fun x _ ↦ (Real.continuousAt_rpow_const x α (Or.inr hα_pos.le)).continuousWithinAt
    have hlower_sum : ∫ x in (0 : ℝ)..(M : ℝ), x ^ α ≤
        ∑ k ∈ Finset.range M, ((k + 1 : ℝ) ^ α) := by
      have hsplit : ∑ k ∈ Finset.range M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ α =
          ∫ x in ((0 : ℕ) : ℝ)..(M : ℝ), x ^ α := by
        refine intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hsub : Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Icc (0 : ℝ) (M : ℝ) := by
          intro x hx
          rw [Set.uIcc_of_le hle] at hx
          exact ⟨by linarith [hx.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)],
            le_trans hx.2 (by exact_mod_cast Nat.succ_le_of_lt hk)⟩
        exact (hint_cont.mono hsub).intervalIntegrable
      rw [Nat.cast_zero] at hsplit
      rw [← hsplit]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hklt : k + 1 ≤ M := Finset.mem_range.mp hk
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsub : Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Icc (0 : ℝ) (M : ℝ) := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        exact ⟨by linarith [hx.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)],
          le_trans hx.2 (by exact_mod_cast hklt)⟩
      calc ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ α
          ≤ ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℝ) ^ α) := by
            refine intervalIntegral.integral_mono_on hle
              (hint_cont.mono hsub).intervalIntegrable intervalIntegrable_const fun x hx ↦ ?_
            exact hmono (by linarith [hx.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
              (by simpa [Nat.cast_add, Nat.cast_one] using hx.2)
        _ = ((k + 1 : ℝ) ^ α) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            push_cast
            ring
    have hupper_sum : ∑ k ∈ Finset.range M, ((k + 1 : ℝ) ^ α) ≤
        (∫ x in (0 : ℝ)..(M : ℝ), x ^ α) + (M : ℝ) ^ α := by
      have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hM).symm
      rw [hM1, Finset.sum_range_succ, ← hM1]
      have hstep : ∑ k ∈ Finset.range (M - 1), ((k + 1 : ℝ) ^ α) ≤
          ∫ x in (0 : ℝ)..(M : ℝ), x ^ α := by
        have h1 : ∑ k ∈ Finset.range (M - 1), ((k + 1 : ℝ) ^ α) ≤
            ∑ k ∈ Finset.range (M - 1),
              ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ α := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hklt : k + 2 ≤ M := by
            have := Finset.mem_range.mp hk
            omega
          have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
          have hsub : Set.uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) ⊆ Set.Icc (0 : ℝ) (M : ℝ) := by
            intro x hx
            rw [Set.uIcc_of_le hle] at hx
            exact ⟨by linarith [hx.1, (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ (k + 1 : ℕ))],
              le_trans hx.2 (by exact_mod_cast hklt)⟩
          calc ((k + 1 : ℝ) ^ α)
              = ∫ _ in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), ((k + 1 : ℝ) ^ α) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                push_cast
                ring
            _ ≤ ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ α := by
                refine intervalIntegral.integral_mono_on hle
                  intervalIntegrable_const (hint_cont.mono hsub).intervalIntegrable fun x hx ↦ ?_
                exact hmono (by positivity) (by simpa [Nat.cast_add, Nat.cast_one] using hx.1)
        have h2 : ∑ k ∈ Finset.range (M - 1),
              ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ α =
            ∫ x in (1 : ℝ)..(M : ℝ), x ^ α := by
          have hsplit := intervalIntegral.sum_integral_adjacent_intervals
            (μ := MeasureTheory.volume)
            (f := fun x : ℝ ↦ x ^ α) (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (n := M - 1)
            (fun k hk ↦ by
              have hklt : k + 2 ≤ M := by omega
              have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
              have hsub : Set.uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) ⊆
                  Set.Icc (0 : ℝ) (M : ℝ) := by
                intro x hx
                rw [Set.uIcc_of_le hle] at hx
                exact ⟨by linarith [hx.1, (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ (k + 1 : ℕ))],
                  le_trans hx.2 (by exact_mod_cast hklt)⟩
              exact (hint_cont.mono hsub).intervalIntegrable)
          simpa [Nat.sub_add_cancel hM, add_assoc, one_add_one_eq_two] using hsplit
        have h3 : ∫ x in (1 : ℝ)..(M : ℝ), x ^ α ≤ ∫ x in (0 : ℝ)..(M : ℝ), x ^ α := by
          have h01 : 0 ≤ ∫ x in (0 : ℝ)..(1 : ℝ), x ^ α :=
            intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ Real.rpow_nonneg hx.1 α
          have hadd : (∫ x in (0 : ℝ)..(1 : ℝ), x ^ α) + (∫ x in (1 : ℝ)..(M : ℝ), x ^ α) =
              ∫ x in (0 : ℝ)..(M : ℝ), x ^ α :=
            intervalIntegral.integral_add_adjacent_intervals
              ((hint_cont.mono (by
                intro x hx
                rw [Set.uIcc_of_le zero_le_one] at hx
                exact ⟨hx.1, le_trans hx.2 (by exact_mod_cast hM)⟩)).intervalIntegrable)
              ((hint_cont.mono (by
                intro x hx
                rw [Set.uIcc_of_le (by exact_mod_cast hM : (1 : ℝ) ≤ M)] at hx
                exact ⟨le_trans zero_le_one hx.1, hx.2⟩)).intervalIntegrable)
          linarith
        linarith
      have hlast : (((M - 1 : ℕ) : ℝ) + 1) ^ α = (M : ℝ) ^ α := by
        congr 1
        exact_mod_cast Nat.sub_add_cancel hM
      linarith
    have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ α := Real.rpow_pos_of_pos hM_pos α
    have hdiv_eq : ((M : ℝ) ^ (α + 1) / (α + 1)) / (M : ℝ) ^ α = (M : ℝ) / (α + 1) := by
      rw [Real.rpow_add hM_pos, Real.rpow_one]
      field_simp [hMpow_pos.ne']
    rw [hsum_eq]
    constructor
    · rw [← hdiv_eq, ← hint_total]
      exact div_le_div_of_nonneg_right hlower_sum hMpow_pos.le
    · calc (∑ k ∈ Finset.range M, ((k + 1 : ℝ) ^ α)) / (M : ℝ) ^ α
          ≤ ((∫ x in (0 : ℝ)..(M : ℝ), x ^ α) + (M : ℝ) ^ α) / (M : ℝ) ^ α :=
            div_le_div_of_nonneg_right hupper_sum hMpow_pos.le
        _ = (M : ℝ) / (α + 1) + 1 := by
            rw [add_div, hint_total, hdiv_eq, div_self hMpow_pos.ne']

/-- The mid-index set `I_mid := {x ∈ {0, ..., M} | M / 4 ≤ x ≤ 3M / 4}` (`main.tex:308`). -/
noncomputable def midIndices (M : ℕ) : Finset (Fin (M + 1)) :=
  Finset.univ.filter fun x ↦ (M : ℝ) / 4 ≤ (x.val : ℝ) ∧ (x.val : ℝ) ≤ 3 * (M : ℝ) / 4

theorem mem_midIndices_iff {M : ℕ} {x : Fin (M + 1)} :
    x ∈ midIndices M ↔ (M : ℝ) / 4 ≤ (x.val : ℝ) ∧ (x.val : ℝ) ≤ 3 * (M : ℝ) / 4 := by
  simp [midIndices]

theorem midIndex_pos {M : ℕ} (hM : 0 < M) {x : Fin (M + 1)} (hx : x ∈ midIndices M) :
    (0 : ℝ) < (x.val : ℝ) := by
  have h1 := (mem_midIndices_iff.mp hx).1
  have hM_pos : (0 : ℝ) < M := by positivity
  linarith

theorem div_le_four_of_mem_midIndices {M : ℕ} (hM : 0 < M) {x : Fin (M + 1)}
    (hx : x ∈ midIndices M) :
    (M : ℝ) / (x.val : ℝ) ≤ 4 := by
  have h1 := (mem_midIndices_iff.mp hx).1
  rw [div_le_iff₀ (midIndex_pos hM hx)]
  linarith

/-- Discrete evaluation bra `⟨l_h| = C_{M,θ} (M / x)^β ⟨x|` (`eq:lh`). -/
noncomputable def braLh (M : ℕ) (β : ℝ) (x : Fin (M + 1)) : Fin (M + 1) → ℂ :=
  fun j ↦ if j = x then (((normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ)) else 0

theorem braLh_apply (M : ℕ) (β : ℝ) (x j : Fin (M + 1)) :
    braLh M β x j =
      if j = x then (((normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ)) else 0 := by
  unfold braLh; rfl

/-- Exact discrete normalization `⟨l_h | r_h⟩ = 1` for every `x ∈ I_mid` (`main.tex:316`). -/
theorem braLh_dot_ketRh {M : ℕ} (hM : 0 < M) (β : ℝ) {x : Fin (M + 1)}
    (hx : x ∈ midIndices M) :
    braLh M β x ⬝ᵥ (ketRh M β).ofLp = 1 := by
  have hx_pos : (0 : ℝ) < x.val := midIndex_pos hM hx
  have hM_pos : (0 : ℝ) < M := by positivity
  have hC_pos : 0 < normConst M β := normConst_pos hM β
  rw [dotProduct]
  have hsum : ∑ i : Fin (M + 1), braLh M β x i * (ketRh M β).ofLp i =
      (((normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ)) *
        ((((normConst M β)⁻¹ : ℝ) : ℂ) * ((gridNode M x ^ β : ℝ) : ℂ)) := by
    simp [braLh, ketRh, discreteProfileVec]
  rw [hsum]
  have hreal : (normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β) *
      ((normConst M β)⁻¹ * gridNode M x ^ β) = 1 := by
    unfold gridNode
    have hpow : ((M : ℝ) / (x.val : ℝ)) ^ β * ((x.val : ℝ) / (M : ℝ)) ^ β = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have hmul : (M : ℝ) / (x.val : ℝ) * ((x.val : ℝ) / (M : ℝ)) = 1 := by
        field_simp [hx_pos.ne', hM_pos.ne']
      rw [hmul, Real.one_rpow]
    calc (normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β) *
          ((normConst M β)⁻¹ * ((x.val : ℝ) / (M : ℝ)) ^ β)
        = (normConst M β * (normConst M β)⁻¹) *
            (((M : ℝ) / (x.val : ℝ)) ^ β * ((x.val : ℝ) / (M : ℝ)) ^ β) := by ring
      _ = 1 * 1 := by rw [mul_inv_cancel₀ hC_pos.ne', hpow]
      _ = 1 := one_mul 1
  exact_mod_cast hreal

end GridAndStates

section SBPOperators

private lemma star_mulVec_dotProduct {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Aᴴ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Diagonal coordinate matrix `P = diag(0, h, 2h, ..., 1)` (`main.tex:318`). -/
noncomputable def sbpP (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.diagonal fun i ↦ ((gridNode M i : ℝ) : ℂ)

/-- Diagonal norm matrix `H = h · diag(1/2, 1, ..., 1, 1/2)` (`eq:SBP-DH`). -/
noncomputable def sbpH (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.diagonal fun i ↦
    ((gridStep M * (if i.val = 0 ∨ i.val = M then (1 / 2 : ℝ) else 1) : ℝ) : ℂ)

/-- Inverse of `H` (`main.tex:353`). -/
noncomputable def sbpHInv (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.diagonal fun i ↦
    (((M : ℝ) * (if i.val = 0 ∨ i.val = M then (2 : ℝ) else 1) : ℝ) : ℂ)

/-- Positive square root `H^{1/2}` (`eq:Fh-tilde`). -/
noncomputable def sbpHSqrt (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.diagonal fun i ↦
    ((Real.sqrt (gridStep M * (if i.val = 0 ∨ i.val = M then (1 / 2 : ℝ) else 1)) : ℝ) : ℂ)

/-- Inverse square root `H^{-1/2}` (`eq:Fh-tilde`). -/
noncomputable def sbpHInvSqrt (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.diagonal fun i ↦
    (((Real.sqrt (gridStep M * (if i.val = 0 ∨ i.val = M then (1 / 2 : ℝ) else 1)))⁻¹ : ℝ) : ℂ)

/-- Boundary matrix `B = diag(-1, 0, ..., 0, 1)` (`eq:SBP-identity`). -/
def sbpB (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.diagonal fun i ↦ if i.val = 0 then (-1 : ℂ) else if i.val = M then 1 else 0

/-- Second-order SBP first-derivative matrix `D` (`eq:SBP-DH`). -/
noncomputable def sbpD (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.of fun i j ↦
    if i.val = 0 then
      if j.val = 0 then -(M : ℂ) else if j.val = 1 then (M : ℂ) else 0
    else if i.val = M then
      if j.val = M - 1 then -(M : ℂ) else if j.val = M then (M : ℂ) else 0
    else
      if j.val + 1 = i.val then -((M : ℂ) / 2)
      else if j.val = i.val + 1 then (M : ℂ) / 2
      else 0

theorem sbpH_isHermitian (M : ℕ) : (sbpH M).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp [sbpH, Matrix.conjTranspose_apply]
  · simp [sbpH, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]

theorem sbpP_isHermitian (M : ℕ) : (sbpP M).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp [sbpP, Matrix.conjTranspose_apply]
  · simp [sbpP, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]

theorem sbpH_mul_sbpHInv {M : ℕ} (hM : 0 < M) : sbpH M * sbpHInv M = 1 := by
  unfold sbpH sbpHInv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hreal : (gridStep M * (if i.val = 0 ∨ i.val = M then (1 / 2 : ℝ) else 1)) *
        ((M : ℝ) * (if i.val = 0 ∨ i.val = M then (2 : ℝ) else 1)) = 1 := by
      unfold gridStep
      split_ifs <;> field_simp [hM']
    exact_mod_cast hreal
  · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]

theorem sbpHSqrt_mul_sbpHInvSqrt {M : ℕ} (hM : 0 < M) :
    sbpHSqrt M * sbpHInvSqrt M = 1 := by
  unfold sbpHSqrt sbpHInvSqrt
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have hpos : 0 < gridStep M * (if i.val = 0 ∨ i.val = M then (1 / 2 : ℝ) else 1) := by
      unfold gridStep
      split_ifs <;> positivity
    have hsq : Real.sqrt (gridStep M * (if i.val = 0 ∨ i.val = M then (1 / 2 : ℝ) else 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    exact_mod_cast mul_inv_cancel₀ hsq
  · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]

theorem sbpHSqrt_mul_self {M : ℕ} : sbpHSqrt M * sbpHSqrt M = sbpH M := by
  unfold sbpHSqrt sbpH
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    have hnn : 0 ≤ gridStep M * (if i.val = 0 ∨ i.val = M then (1 / 2 : ℝ) else 1) := by
      unfold gridStep
      split_ifs <;> positivity
    exact_mod_cast Real.mul_self_sqrt hnn
  · simp [Matrix.diagonal_apply_ne, h]

private lemma sbpH_mul_sbpD_apply {M : ℕ} (hM : 0 < M) (i j : Fin (M + 1)) :
    (sbpH M * sbpD M) i j =
      if i.val = 0 then
        if j.val = 0 then -(1 / 2 : ℂ) else if j.val = 1 then (1 / 2 : ℂ) else 0
      else if i.val = M then
        if j.val = M - 1 then -(1 / 2 : ℂ) else if j.val = M then (1 / 2 : ℂ) else 0
      else
        if j.val + 1 = i.val then -(1 / 2 : ℂ)
        else if j.val = i.val + 1 then (1 / 2 : ℂ)
        else 0 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [sbpH, Matrix.diagonal_mul, sbpD, Matrix.of_apply]
  unfold gridStep
  by_cases hi0 : i.val = 0
  · simp only [hi0, true_or, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    split_ifs <;> first | (field_simp [hM']; done) | simp
  · by_cases hiM : i.val = M
    · simp only [hiM, or_true, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat]
      split_ifs <;> first | (field_simp [hM']; done) | simp
    · simp only [hi0, hiM, or_self, ↓reduceIte, mul_one, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_natCast]
      split_ifs <;> first | (field_simp [hM']; done) | simp

/-- **SBP identity** (`eq:SBP-identity`, `main.tex:333`):
`H D + (H D)ᴴ = B = diag(-1, 0, ..., 0, 1)` for all `M ≥ 1`. -/
theorem sbp_identity {M : ℕ} (hM : 0 < M) :
    sbpH M * sbpD M + (sbpH M * sbpD M)ᴴ = sbpB M := by
  ext i j
  rw [Matrix.add_apply, Matrix.conjTranspose_apply, sbpH_mul_sbpD_apply hM i j,
    sbpH_mul_sbpD_apply hM j i, sbpB]
  have hi : i.val ≤ M := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ M := Nat.le_of_lt_succ j.isLt
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    split_ifs <;> first | omega | norm_num
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    split_ifs <;> first | omega | norm_num

/-- SBP identity in `H`-inner-product form (`eq:SBP-identity`, `main.tex:333`):
`⟨u, D v⟩_H + ⟨D u, v⟩_H = uᴴ B v`. -/
theorem sbp_inner_identity {M : ℕ} (hM : 0 < M) (u v : Fin (M + 1) → ℂ) :
    star u ⬝ᵥ (sbpH M *ᵥ (sbpD M *ᵥ v)) + star (sbpD M *ᵥ u) ⬝ᵥ (sbpH M *ᵥ v) =
      star u ⬝ᵥ (sbpB M *ᵥ v) := by
  have h2 : star (sbpD M *ᵥ u) ⬝ᵥ (sbpH M *ᵥ v) =
      star u ⬝ᵥ ((sbpH M * sbpD M)ᴴ *ᵥ v) := by
    rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.conjTranspose_mul,
      (sbpH_isHermitian M).eq]
  rw [h2, Matrix.mulVec_mulVec, ← dotProduct_add, ← Matrix.add_mulVec, sbp_identity hM]

/-- The split discretization operator `G_h := 1/2 (P D + D P)` (`eq:Gh-def`). -/
noncomputable def splitOpGh (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  (1 / 2 : ℂ) • (sbpP M * sbpD M + sbpD M * sbpP M)

/-- The `H`-symmetric part of `G_h` equals `e_M e_Mᵀ`:
`H G_h + (H G_h)ᴴ = single M M 1` (`main.tex:344, 358`). -/
theorem splitOpGh_H_symm_part {M : ℕ} (hM : 0 < M) :
    sbpH M * splitOpGh M + (sbpH M * splitOpGh M)ᴴ =
      Matrix.single (Fin.last M) (Fin.last M) (1 : ℂ) := by
  have hHP : sbpH M * sbpP M = sbpP M * sbpH M := by
    unfold sbpH sbpP
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  have hPB : sbpP M * sbpB M = Matrix.single (Fin.last M) (Fin.last M) (1 : ℂ) := by
    unfold sbpP sbpB
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.single_apply]
      by_cases hi0 : i.val = 0
      · have hne : Fin.last M ≠ i := fun h ↦ by
          have := congrArg Fin.val h; simp [hi0] at this; omega
        simp [hi0, gridNode, hne]
      · by_cases hiM : i.val = M
        · have heq : i = Fin.last M := Fin.ext hiM
          subst heq
          have hMne : M ≠ 0 := hM.ne'
          simp [hMne, gridNode_last hM]
        · have hne : Fin.last M ≠ i := fun h ↦ hiM (congrArg Fin.val h).symm
          simp [hi0, hiM, hne]
    · rw [Matrix.diagonal_apply_ne _ hij]
      have hne : ¬ (Fin.last M = i ∧ Fin.last M = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
      simp [hne]
  have hBP : sbpB M * sbpP M = Matrix.single (Fin.last M) (Fin.last M) (1 : ℂ) := by
    rw [← hPB]
    unfold sbpP sbpB
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  have hexp : sbpH M * splitOpGh M =
      (1 / 2 : ℂ) • (sbpP M * (sbpH M * sbpD M) + (sbpH M * sbpD M) * sbpP M) := by
    unfold splitOpGh
    rw [Matrix.mul_smul, mul_add, ← Matrix.mul_assoc, hHP, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hexp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add]
  have hc1 : (sbpP M * (sbpH M * sbpD M))ᴴ = (sbpH M * sbpD M)ᴴ * sbpP M := by
    rw [Matrix.conjTranspose_mul, (sbpP_isHermitian M).eq]
  have hc2 : (sbpH M * sbpD M * sbpP M)ᴴ = sbpP M * (sbpH M * sbpD M)ᴴ := by
    rw [Matrix.conjTranspose_mul, (sbpP_isHermitian M).eq]
  rw [hc1, hc2]
  have hstar_half : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hstar_half, ← smul_add]
  have hrearr :
      sbpP M * (sbpH M * sbpD M) + (sbpH M * sbpD M) * sbpP M +
        ((sbpH M * sbpD M)ᴴ * sbpP M + sbpP M * (sbpH M * sbpD M)ᴴ) =
      sbpP M * (sbpH M * sbpD M + (sbpH M * sbpD M)ᴴ) +
        (sbpH M * sbpD M + (sbpH M * sbpD M)ᴴ) * sbpP M := by
    simp only [mul_add, add_mul]
    abel
  rw [hrearr, sbp_identity hM, hPB, hBP, ← two_smul ℂ, smul_smul]
  norm_num

/-- **SAT energy balance** (`eq:energy-balance`, `main.tex:358-367`):
For a solution of the SAT semi-discrete equation
`u'(t) = -θ κ(t) G_h u(t) + τ_M H⁻¹ (u_M(t) - g_R(t)) e_M`,
the derivative of the `H`-energy `E(t) = Re(u(t)ᴴ H u(t))` is
`-θ κ(t) |u_M(t)|^2 + 2 τ_M Re(u_M*(t) (u_M(t) - g_R(t)))`.
Setting `τ_M = θ κ(t) / 2` cancels the `|u_M(t)|^2` term and yields `-θ κ(t) Re(u_M*(t) g_R(t))`. -/
theorem sat_energy_balance {M : ℕ} (hM : 0 < M) {θ κ τM : ℝ} {gR : ℂ}
    {u : ℝ → Fin (M + 1) → ℂ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i)
      ((-((θ * κ : ℝ) : ℂ) • (splitOpGh M *ᵥ u t) +
        (τM : ℂ) • (sbpHInv M *ᵥ
          (fun j ↦ if j = Fin.last M then u t (Fin.last M) - gR else 0))) i) t) :
    HasDerivAt (fun s ↦ (star (u s) ⬝ᵥ (sbpH M *ᵥ u s)).re)
      (-(θ * κ) * ‖u t (Fin.last M)‖ ^ 2 +
        2 * τM * (star (u t (Fin.last M)) * (u t (Fin.last M) - gR)).re) t := by
  set du : Fin (M + 1) → ℂ :=
    -((θ * κ : ℝ) : ℂ) • (splitOpGh M *ᵥ u t) +
      (τM : ℂ) • (sbpHInv M *ᵥ
        (fun j ↦ if j = Fin.last M then u t (Fin.last M) - gR else 0))
  have hderiv_c : HasDerivAt (fun s ↦ star (u s) ⬝ᵥ (sbpH M *ᵥ u s))
      (star du ⬝ᵥ (sbpH M *ᵥ u t) + star (u t) ⬝ᵥ (sbpH M *ᵥ du)) t := by
    have hterm : ∀ i : Fin (M + 1),
        HasDerivAt (fun s ↦ star (u s i) * (sbpH M *ᵥ u s) i)
          (star (du i) * (sbpH M *ᵥ u t) i + star (u t i) * (sbpH M *ᵥ du) i) t := by
      intro i
      have h1 : HasDerivAt (fun s ↦ star (u s i)) (star (du i)) t := (hu i).star
      have h2 : HasDerivAt (fun s ↦ (sbpH M *ᵥ u s) i) ((sbpH M *ᵥ du) i) t := by
        simp only [Matrix.mulVec, dotProduct]
        simpa using HasDerivAt.fun_sum fun j _ ↦ (hu j).const_mul (sbpH M i j)
      exact h1.fun_mul h2
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (M + 1)))) fun i _ ↦ hterm i
    simpa [dotProduct, Finset.sum_add_distrib] using hsum
  have hre : HasDerivAt (fun s ↦ (star (u s) ⬝ᵥ (sbpH M *ᵥ u s)).re)
      (star du ⬝ᵥ (sbpH M *ᵥ u t) + star (u t) ⬝ᵥ (sbpH M *ᵥ du)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hderiv_c
  convert hre using 1
  have hsymm : star du ⬝ᵥ (sbpH M *ᵥ u t) = star (star (u t) ⬝ᵥ (sbpH M *ᵥ du)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hHji : star (sbpH M j i) = sbpH M i j := by
      have := congrFun (congrFun (sbpH_isHermitian M).eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hHji]
    ring
  have h2re : (star du ⬝ᵥ (sbpH M *ᵥ u t) + star (u t) ⬝ᵥ (sbpH M *ᵥ du)).re =
      2 * (star (u t) ⬝ᵥ (sbpH M *ᵥ du)).re := by
    rw [hsymm, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hpart1 : (star (u t) ⬝ᵥ (sbpH M *ᵥ (splitOpGh M *ᵥ u t))).re =
      (1 / 2 : ℝ) * ‖u t (Fin.last M)‖ ^ 2 := by
    have hadd : star (u t) ⬝ᵥ ((sbpH M * splitOpGh M) *ᵥ u t) +
        star (u t) ⬝ᵥ ((sbpH M * splitOpGh M)ᴴ *ᵥ u t) =
        star (u t (Fin.last M)) * u t (Fin.last M) := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, splitOpGh_H_symm_part hM]
      simp [dotProduct, Matrix.mulVec, Matrix.single_apply, ite_and]
    have hconj : star (u t) ⬝ᵥ ((sbpH M * splitOpGh M)ᴴ *ᵥ u t) =
        star (star (u t) ⬝ᵥ ((sbpH M * splitOpGh M) *ᵥ u t)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.conjTranspose_apply]
      ring
    have hre_eq := congrArg Complex.re hadd
    rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre_eq
    rw [Matrix.mulVec_mulVec]
    linarith
  have hpart2 : star (u t) ⬝ᵥ (sbpH M *ᵥ (sbpHInv M *ᵥ
      (fun j ↦ if j = Fin.last M then u t (Fin.last M) - gR else 0))) =
      star (u t (Fin.last M)) * (u t (Fin.last M) - gR) := by
    rw [Matrix.mulVec_mulVec, sbpH_mul_sbpHInv hM, Matrix.one_mulVec]
    simp [dotProduct]
  have hdu_val : star (u t) ⬝ᵥ (sbpH M *ᵥ du) =
      -((θ * κ : ℝ) : ℂ) * (star (u t) ⬝ᵥ (sbpH M *ᵥ (splitOpGh M *ᵥ u t))) +
        (τM : ℂ) * (star (u t (Fin.last M)) * (u t (Fin.last M) - gR)) := by
    simp only [du, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul, neg_smul, Matrix.mulVec_neg, dotProduct_neg, neg_mul, hpart2]
  rw [h2re, hdu_val, Complex.add_re]
  simp only [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, hpart1]
  ring

/-- Counterexample showing that in `eq:energy-balance` (`main.tex:359`), the sign of the first
term must be `-θ κ |u_M|^2` (not `+θ κ |u_M|^2`): for `M = 1`, `θ = κ = 1`, `τ_M = 0`,
`u = (0, 1)ᵀ`, the `H`-energy derivative is `-1`, whereas `+θ κ |u_M|^2 = +1`. -/
theorem energy_balance_sign_counterexample :
    let u : Fin 2 → ℂ := fun i ↦ if i = Fin.last 1 then 1 else 0
    (star (-(splitOpGh 1 *ᵥ u)) ⬝ᵥ (sbpH 1 *ᵥ u) +
      star u ⬝ᵥ (sbpH 1 *ᵥ (-(splitOpGh 1 *ᵥ u)))).re = -1 ∧
      (-1 : ℝ) ≠ ‖u (Fin.last 1)‖ ^ 2 := by
  intro u
  have h1 : star u ⬝ᵥ ((sbpH 1 * splitOpGh 1 + (sbpH 1 * splitOpGh 1)ᴴ) *ᵥ u) = 1 := by
    rw [splitOpGh_H_symm_part (by omega)]
    simp [u, dotProduct, Matrix.mulVec, Matrix.single_apply]
  have h2 : star (-(splitOpGh 1 *ᵥ u)) ⬝ᵥ (sbpH 1 *ᵥ u) +
      star u ⬝ᵥ (sbpH 1 *ᵥ (-(splitOpGh 1 *ᵥ u))) =
      -(star u ⬝ᵥ ((sbpH 1 * splitOpGh 1 + (sbpH 1 * splitOpGh 1)ᴴ) *ᵥ u)) := by
    rw [Matrix.add_mulVec, dotProduct_add, neg_add, Matrix.mulVec_neg, dotProduct_neg,
      star_neg, neg_dotProduct, Matrix.mulVec_mulVec, add_comm]
    congr 1
    rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.conjTranspose_mul,
      (sbpH_isHermitian 1).eq]
  rw [h2, h1]
  simp only [Complex.neg_re, Complex.one_re, true_and, u, ↓reduceIte, norm_one, one_pow]
  norm_num

/-- The SAT-modified operator `G̃_h := G_h - (1/2) H⁻¹ e_M e_Mᵀ` (`eq:Gh-tilde`). -/
noncomputable def satOpGhTilde (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  splitOpGh M - (1 / 2 : ℂ) • (sbpHInv M * Matrix.single (Fin.last M) (Fin.last M) (1 : ℂ))

/-- `G̃_h` is `H`-skew-Hermitian on all of `ℂ^{M+1}` (`main.tex:373`). -/
theorem satOpGhTilde_H_skew {M : ℕ} (hM : 0 < M) :
    sbpH M * satOpGhTilde M + (sbpH M * satOpGhTilde M)ᴴ = 0 := by
  unfold satOpGhTilde
  rw [mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, sbpH_mul_sbpHInv hM, one_mul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
  have hsingle_herm : (Matrix.single (Fin.last M) (Fin.last M) (1 : ℂ))ᴴ =
      Matrix.single (Fin.last M) (Fin.last M) (1 : ℂ) := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  have hstar_half : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hsingle_herm, hstar_half]
  have hrearr :
      sbpH M * splitOpGh M - (1 / 2 : ℂ) • Matrix.single (Fin.last M) (Fin.last M) 1 +
        ((sbpH M * splitOpGh M)ᴴ - (1 / 2 : ℂ) • Matrix.single (Fin.last M) (Fin.last M) 1) =
      (sbpH M * splitOpGh M + (sbpH M * splitOpGh M)ᴴ) -
        ((1 / 2 : ℂ) • Matrix.single (Fin.last M) (Fin.last M) 1 +
          (1 / 2 : ℂ) • Matrix.single (Fin.last M) (Fin.last M) 1) := by
    abel
  rw [hrearr, splitOpGh_H_symm_part hM, ← add_smul]
  norm_num

/-- Similarity-transformed skew-Hermitian operator `F̃_h := H^{1/2} G̃_h H^{-1/2}`
(`eq:Fh-tilde`). -/
noncomputable def opFhTilde (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  sbpHSqrt M * satOpGhTilde M * sbpHInvSqrt M

/-- `F̃_h` is skew-Hermitian in the standard `ℓ²` inner product (`main.tex:380`). -/
theorem opFhTilde_mem_skewAdjoint {M : ℕ} (hM : 0 < M) :
    opFhTilde M ∈ skewAdjoint (Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) := by
  rw [skewAdjoint.mem_iff]
  change (opFhTilde M)ᴴ = -opFhTilde M
  have hSqrt_herm : (sbpHSqrt M)ᴴ = sbpHSqrt M := by
    ext i j
    by_cases h : i = j
    · subst h; simp [sbpHSqrt, Matrix.conjTranspose_apply]
    · simp [sbpHSqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]
  have hInvSqrt_herm : (sbpHInvSqrt M)ᴴ = sbpHInvSqrt M := by
    ext i j
    by_cases h : i = j
    · subst h; simp [sbpHInvSqrt, Matrix.conjTranspose_apply]
    · simp [sbpHInvSqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]
  have hsum : opFhTilde M + (opFhTilde M)ᴴ = 0 := by
    unfold opFhTilde
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hInvSqrt_herm, hSqrt_herm]
    have h1 : sbpHSqrt M * satOpGhTilde M * sbpHInvSqrt M =
        sbpHInvSqrt M * (sbpH M * satOpGhTilde M) * sbpHInvSqrt M := by
      rw [← sbpHSqrt_mul_self, ← Matrix.mul_assoc (sbpHInvSqrt M),
        ← Matrix.mul_assoc (sbpHInvSqrt M)]
      have hcomm : sbpHInvSqrt M * sbpHSqrt M = 1 := by
        rw [← sbpHSqrt_mul_sbpHInvSqrt hM]
        unfold sbpHSqrt sbpHInvSqrt
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; ring
      rw [hcomm, one_mul]
    have h2 : sbpHInvSqrt M * ((satOpGhTilde M)ᴴ * sbpHSqrt M) =
        sbpHInvSqrt M * (sbpH M * satOpGhTilde M)ᴴ * sbpHInvSqrt M := by
      rw [Matrix.conjTranspose_mul, (sbpH_isHermitian M).eq, ← sbpHSqrt_mul_self]
      calc sbpHInvSqrt M * ((satOpGhTilde M)ᴴ * sbpHSqrt M)
          = sbpHInvSqrt M * ((satOpGhTilde M)ᴴ * (sbpHSqrt M * 1)) := by rw [mul_one]
        _ = sbpHInvSqrt M * ((satOpGhTilde M)ᴴ * (sbpHSqrt M * (sbpHSqrt M * sbpHInvSqrt M))) := by
            rw [sbpHSqrt_mul_sbpHInvSqrt hM]
        _ = sbpHInvSqrt M * ((satOpGhTilde M)ᴴ * (sbpHSqrt M * sbpHSqrt M)) * sbpHInvSqrt M := by
            simp only [Matrix.mul_assoc]
    rw [h1, h2, ← add_mul, ← mul_add, satOpGhTilde_H_skew hM, mul_zero, zero_mul]
  exact eq_neg_of_add_eq_zero_right hsum

/-- The simplified tridiagonal skew-Hermitian stencil `F_h` (`eq:Fh`, `main.tex:382-390`). -/
noncomputable def opFh (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.of fun i j ↦
    if j.val = i.val + 1 then ((2 * (i.val : ℂ) + 1) / 4)
    else if i.val = j.val + 1 then -((2 * (j.val : ℂ) + 1) / 4)
    else 0

theorem opFh_apply (M : ℕ) (i j : Fin (M + 1)) :
    opFh M i j =
      if j.val = i.val + 1 then ((2 * (i.val : ℂ) + 1) / 4)
      else if i.val = j.val + 1 then -((2 * (j.val : ℂ) + 1) / 4)
      else 0 := by
  unfold opFh
  rfl

/-- `F_h` is skew-Hermitian on all of `ℂ^{M+1}` (`main.tex:380-392`). -/
theorem opFh_mem_skewAdjoint (M : ℕ) :
    opFh M ∈ skewAdjoint (Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) := by
  rw [skewAdjoint.mem_iff]
  change (opFh M)ᴴ = -opFh M
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, opFh_apply, opFh_apply]
  split_ifs <;> first | omega | simp

/-- The difference `Δ_h := F_h - F̃_h` is skew-Hermitian and supported solely on the two
`2 × 2` corner blocks `i, j ∈ {0, 1}` and `i, j ∈ {M - 1, M}` (`main.tex:392`). -/
theorem opFh_sub_opFhTilde_corner_support {M : ℕ} (hM : 2 ≤ M) :
    (opFh M - opFhTilde M) ∈ skewAdjoint (Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ∧
      ∀ i j : Fin (M + 1),
        ¬ ((i.val ≤ 1 ∧ j.val ≤ 1) ∨ (M - 1 ≤ i.val ∧ M - 1 ≤ j.val)) →
          (opFh M - opFhTilde M) i j = 0 := by
  have hM_pos : 0 < M := by omega
  refine ⟨sub_mem (opFh_mem_skewAdjoint M) (opFhTilde_mem_skewAdjoint hM_pos), ?_⟩
  intro i j hnot
  rw [Matrix.sub_apply, sub_eq_zero]
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hstep_pos : 0 < gridStep M := by unfold gridStep; positivity
  have hentry_tilde :
      opFhTilde M i j =
        ((Real.sqrt (gridStep M * (if i.val = 0 ∨ i.val = M then (1 / 2 : ℝ) else 1)) : ℝ) : ℂ) *
          satOpGhTilde M i j *
          (((Real.sqrt (gridStep M * (if j.val = 0 ∨ j.val = M then (1 / 2 : ℝ) else 1)))⁻¹ :
            ℝ) : ℂ) := by
    unfold opFhTilde sbpHSqrt sbpHInvSqrt
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hsat : satOpGhTilde M i j =
      (1 / 2 : ℂ) * (((gridNode M i : ℝ) : ℂ) + ((gridNode M j : ℝ) : ℂ)) * sbpD M i j -
        if i = Fin.last M ∧ j = Fin.last M then (M : ℂ) else 0 := by
    unfold satOpGhTilde splitOpGh sbpP sbpHInv
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, smul_eq_mul]
    have hlast : (if (Fin.last M).val = 0 ∨ (Fin.last M).val = M then (2 : ℝ) else 1) = 2 := by
      simp
    by_cases hlastij : i = Fin.last M ∧ j = Fin.last M
    · rcases hlastij with ⟨rfl, rfl⟩
      simp only [Matrix.single_apply, true_and, ↓reduceIte, mul_one, hlast]
      push_cast
      ring
    · have hsing : Matrix.single (Fin.last M) (Fin.last M) (1 : ℂ) i j = 0 := by
        rw [Matrix.single_apply]
        have : ¬ (Fin.last M = i ∧ Fin.last M = j) :=
          fun ⟨h1, h2⟩ ↦ hlastij ⟨h1.symm, h2.symm⟩
        simp [this]
      simp only [hsing, mul_zero, hlastij, ↓reduceIte, sub_zero]
      ring
  by_cases hadj : j.val = i.val + 1 ∨ i.val = j.val + 1
  · have hi0 : i.val ≠ 0 := by
      intro hi; apply hnot; left; rcases hadj with h | h <;> omega
    have hj0 : j.val ≠ 0 := by
      intro hj; apply hnot; left; rcases hadj with h | h <;> omega
    have hiM : i.val ≠ M := by
      intro hi; apply hnot; right; rcases hadj with h | h <;> omega
    have hjM : j.val ≠ M := by
      intro hj; apply hnot; right; rcases hadj with h | h <;> omega
    have hnot_last : ¬ (i = Fin.last M ∧ j = Fin.last M) := fun ⟨h, _⟩ ↦ hiM (congrArg Fin.val h)
    rw [hentry_tilde, hsat]
    simp only [hnot_last, ↓reduceIte, sub_zero, hi0, hiM, hj0, hjM, or_self, mul_one]
    have hsqrt_ne : ((Real.sqrt (gridStep M) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hstep_pos).ne'
    have hcancel : ((Real.sqrt (gridStep M) : ℝ) : ℂ) *
        ((1 / 2 : ℂ) * (((gridNode M i : ℝ) : ℂ) + ((gridNode M j : ℝ) : ℂ)) * sbpD M i j) *
        (((Real.sqrt (gridStep M))⁻¹ : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (((gridNode M i : ℝ) : ℂ) + ((gridNode M j : ℝ) : ℂ)) * sbpD M i j := by
      rw [Complex.ofReal_inv]
      field_simp [hsqrt_ne]
    rw [hcancel]
    rcases hadj with h1 | h2
    · have hDval : sbpD M i j = (M : ℂ) / 2 := by
        unfold sbpD; rw [Matrix.of_apply]; split_ifs <;> first | omega | rfl
      have hFval : opFh M i j = (2 * (i.val : ℂ) + 1) / 4 := by
        rw [opFh_apply]; simp [h1]
      rw [hDval, hFval]
      unfold gridNode
      push_cast [h1]
      field_simp [hM_ne]
      ring
    · have hDval : sbpD M i j = -((M : ℂ) / 2) := by
        unfold sbpD; rw [Matrix.of_apply]; split_ifs <;> first | omega | rfl
      have hFval : opFh M i j = -((2 * (j.val : ℂ) + 1) / 4) := by
        rw [opFh_apply]; split_ifs <;> first | omega | rfl
      rw [hDval, hFval]
      unfold gridNode
      push_cast [h2]
      field_simp [hM_ne]
      ring
  · have h1 : ¬ (j.val = i.val + 1) := fun h ↦ hadj (Or.inl h)
    have h2 : ¬ (i.val = j.val + 1) := fun h ↦ hadj (Or.inr h)
    have hFh0 : opFh M i j = 0 := by
      rw [opFh_apply]; simp [h1, h2]
    rw [hFh0, hentry_tilde, hsat]
    have hnot_both_last : ¬ (i = Fin.last M ∧ j = Fin.last M) := by
      intro ⟨hi, hj⟩
      apply hnot
      right
      simp [hi, hj]
    have hD0 : sbpD M i j = 0 := by
      unfold sbpD
      rw [Matrix.of_apply]
      have hi : i.val ≤ M := Nat.le_of_lt_succ i.isLt
      have hj : j.val ≤ M := Nat.le_of_lt_succ j.isLt
      split_ifs <;> first | omega | rfl
    simp [hD0, hnot_both_last]

/-- Action of `F_h` on an interior coordinate `1 ≤ i ≤ M - 1` (`main.tex:527`). -/
theorem opFh_mulVec_interior {M : ℕ} (v : Fin (M + 1) → ℂ) (i : Fin (M + 1))
    (hi1 : 1 ≤ i.val) (hiM : i.val ≤ M - 1) :
    (opFh M *ᵥ v) i =
      ((2 * (i.val : ℂ) + 1) / 4) * v ⟨i.val + 1, by omega⟩ -
        ((2 * (i.val : ℂ) - 1) / 4) * v ⟨i.val - 1, by omega⟩ := by
  let ip : Fin (M + 1) := ⟨i.val + 1, by omega⟩
  let im : Fin (M + 1) := ⟨i.val - 1, by omega⟩
  have hip : ip.val = i.val + 1 := rfl
  have him : im.val = i.val - 1 := rfl
  have hne : ip ≠ im := fun h ↦ by
    have := congrArg Fin.val h; omega
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin (M + 1), opFh M i j * v j =
      opFh M i ip * v ip + opFh M i im * v im := by
    rw [← Finset.sum_subset (Finset.subset_univ ({ip, im} : Finset (Fin (M + 1))))]
    · rw [Finset.sum_pair hne]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : j.val ≠ i.val + 1 := fun h ↦ hj.1 (Fin.ext (by omega))
      have h2 : i.val ≠ j.val + 1 := fun h ↦ hj.2 (Fin.ext (by omega))
      have h0 : opFh M i j = 0 := by rw [opFh_apply]; split_ifs <;> first | omega | rfl
      rw [h0, zero_mul]
  have hp_val : opFh M i ip = (2 * (i.val : ℂ) + 1) / 4 := by
    rw [opFh_apply]; simp [hip]
  have hm_val : opFh M i im = -((2 * (im.val : ℂ) + 1) / 4) := by
    rw [opFh_apply]; split_ifs <;> first | omega | rfl
  rw [hsum, hp_val, hm_val]
  have him_cast : (im.val : ℂ) = (i.val : ℂ) - 1 := by
    rw [him, Nat.cast_sub hi1, Nat.cast_one]
  rw [him_cast]
  ring

/-- Action of `F_h` at the left boundary `i = 0` (`M ≥ 1`): `(F_h v)_0 = (1/4) v_1`. -/
theorem opFh_mulVec_zero {M : ℕ} (hM : 0 < M) (v : Fin (M + 1) → ℂ) :
    (opFh M *ᵥ v) 0 = (1 / 4 : ℂ) * v ⟨1, by omega⟩ := by
  let i1 : Fin (M + 1) := ⟨1, by omega⟩
  have hi1 : i1.val = 1 := rfl
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin (M + 1), opFh M 0 j * v j = opFh M 0 i1 * v i1 := by
    refine Finset.sum_eq_single i1 ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro j _ hne
    have h1 : j.val ≠ 1 := fun h ↦ hne (Fin.ext (by omega))
    have h0 : opFh M 0 j = 0 := by
      rw [opFh_apply]
      simp [h1]
    rw [h0, zero_mul]
  have hval : opFh M 0 i1 = (1 / 4 : ℂ) := by
    rw [opFh_apply, Fin.val_zero]
    split_ifs with c1
    · norm_num
    · omega
  rw [hsum, hval]

/-- Action of `F_h` at the right boundary `i = M` (`M ≥ 1`):
`(F_h v)_M = -((2M - 1) / 4) v_{M-1}` (`main.tex:669`). -/
theorem opFh_mulVec_last {M : ℕ} (hM : 0 < M) (v : Fin (M + 1) → ℂ) :
    (opFh M *ᵥ v) (Fin.last M) =
      -(((2 * (M : ℂ) - 1) / 4)) * v ⟨M - 1, by omega⟩ := by
  let im : Fin (M + 1) := ⟨M - 1, by omega⟩
  have him : im.val = M - 1 := rfl
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin (M + 1), opFh M (Fin.last M) j * v j =
      opFh M (Fin.last M) im * v im := by
    refine Finset.sum_eq_single im ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro j _ hne
    have hj : j.val ≤ M := Nat.le_of_lt_succ j.isLt
    have h2 : M ≠ j.val + 1 := fun h ↦ hne (Fin.ext (by omega))
    have h0 : opFh M (Fin.last M) j = 0 := by
      rw [opFh_apply, Fin.val_last]; split_ifs <;> first | omega | rfl
    rw [h0, zero_mul]
  have hval : opFh M (Fin.last M) im = -((2 * (im.val : ℂ) + 1) / 4) := by
    rw [opFh_apply, Fin.val_last]; split_ifs <;> first | omega | rfl
  rw [hsum, hval]
  have him_cast : (im.val : ℂ) = (M : ℂ) - 1 := by
    rw [him, Nat.cast_sub hM, Nat.cast_one]
  rw [him_cast]
  ring

/-- Row-sum `ℓ¹` bound for `F_h`: for every row `i`, `∑_j ‖(F_h)_{i, j}‖ ≤ M` (`M ≥ 1`). -/
theorem opFh_row_norm_sum_le {M : ℕ} (hM : 0 < M) (i : Fin (M + 1)) :
    ∑ j : Fin (M + 1), ‖opFh M i j‖ ≤ (M : ℝ) := by
  have hi : i.val ≤ M := Nat.le_of_lt_succ i.isLt
  by_cases hi0 : i.val = 0
  · let i1 : Fin (M + 1) := ⟨1, by omega⟩
    have hi1 : i1.val = 1 := rfl
    have hsum : ∑ j : Fin (M + 1), ‖opFh M i j‖ = ‖opFh M i i1‖ := by
      refine Finset.sum_eq_single i1 ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro j _ hne
      have h1 : ¬ (j.val = i.val + 1) := fun h ↦ hne (Fin.ext (by omega))
      have h2 : ¬ (i.val = j.val + 1) := by omega
      simp [opFh_apply, h1, h2]
    rw [hsum, opFh_apply]
    have h1 : i1.val = i.val + 1 := by omega
    simp only [h1, ↓reduceIte, hi0, Nat.cast_zero, mul_zero, zero_add]
    have hnorm : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    rw [hnorm]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  · by_cases hiM : i.val = M
    · let im : Fin (M + 1) := ⟨M - 1, by omega⟩
      have him : im.val = M - 1 := rfl
      have hsum : ∑ j : Fin (M + 1), ‖opFh M i j‖ = ‖opFh M i im‖ := by
        refine Finset.sum_eq_single im ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
        intro j _ hne
        have hj : j.val ≤ M := Nat.le_of_lt_succ j.isLt
        have h1 : ¬ (j.val = i.val + 1) := by omega
        have h2 : ¬ (i.val = j.val + 1) := fun h ↦ hne (Fin.ext (by omega))
        simp [opFh_apply, h1, h2]
      have hentry : opFh M i im = -((2 * (im.val : ℂ) + 1) / 4) := by
        rw [opFh_apply]
        split_ifs <;> first | omega | rfl
      rw [hsum, hentry, norm_neg]
      have hcast : ((2 * (im.val : ℂ) + 1) / 4) = (((2 * (im.val : ℝ) + 1) / 4 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have him_le : (im.val : ℝ) ≤ M - 1 := by
        rw [him, Nat.cast_sub hM, Nat.cast_one]
      linarith
    · let ip : Fin (M + 1) := ⟨i.val + 1, by omega⟩
      let im : Fin (M + 1) := ⟨i.val - 1, by omega⟩
      have hip : ip.val = i.val + 1 := rfl
      have him : im.val = i.val - 1 := rfl
      have hne : ip ≠ im := fun h ↦ by
        have := congrArg Fin.val h; omega
      have hsum : ∑ j : Fin (M + 1), ‖opFh M i j‖ = ‖opFh M i ip‖ + ‖opFh M i im‖ := by
        rw [← Finset.sum_subset (Finset.subset_univ ({ip, im} : Finset (Fin (M + 1))))]
        · rw [Finset.sum_pair hne]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h1 : ¬ (j.val = i.val + 1) := fun h ↦ hj.1 (Fin.ext (by omega))
          have h2 : ¬ (i.val = j.val + 1) := fun h ↦ hj.2 (Fin.ext (by omega))
          simp [opFh_apply, h1, h2]
      have hentry1 : opFh M i ip = (2 * (i.val : ℂ) + 1) / 4 := by
        rw [opFh_apply]
        simp [hip]
      have hentry2 : opFh M i im = -((2 * (im.val : ℂ) + 1) / 4) := by
        rw [opFh_apply]
        split_ifs <;> first | omega | rfl
      rw [hsum, hentry1, hentry2, norm_neg]
      have hc1 : ((2 * (i.val : ℂ) + 1) / 4) = (((2 * (i.val : ℝ) + 1) / 4 : ℝ) : ℂ) := by
        push_cast; rfl
      have hc2 : ((2 * (im.val : ℂ) + 1) / 4) = (((2 * (im.val : ℝ) + 1) / 4 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc1, hc2, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have him_eq : (im.val : ℝ) = (i.val : ℝ) - 1 := by
        rw [him, Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
      have hi_le : (i.val : ℝ) ≤ M - 1 := by
        have : i.val ≤ M - 1 := by omega
        have h' : (i.val : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub hM, Nat.cast_one] at h'
        exact h'
      linarith

end SBPOperators

end Papers.arxiv_2509_16777
