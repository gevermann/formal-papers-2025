module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03061.Defs
public import Papers.arxiv_2510_03061.Spectral

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor PCA Recovery via PSD Voting Matrix and Non-Vacuity Witnesses

This module proves the Tensor PCA recovery theorem (`Theorem 1.7` / `thm:recovery`,
`main.tex:412-418, 1002-1011`) for both even `r ≥ 4` and odd `r ≥ 3` via the PSD voting-matrix
eigenvector rounding algorithm (Wein–Alaoui–Moore 2019 §A.3) combined with the sharp Kikuchi
spectral norm bounds (`thm_main_even`, `thm_main_odd`, `odd_cross_term_spectral_bound`),
and records non-degenerate joint-hypothesis non-vacuity witnesses for the headline theorems.

## Main results

* `votingMatrix`: PSD voting matrix `W(x) = ∑_{|S| = ℓ - 1} y_S y_Sᵀ` built from a unit vector
  `x : SubsetIdx n ℓ → ℝ`.
* `votingMatrix_posSemidef`, `votingMatrix_trace`: `W(x)` is positive semidefinite with
  `Tr(W(x)) = ℓ`.
* `votingMatrix_planted_quad`: exact Lagrange identity
  `v ⬝ᵥ (W(x) *ᵥ v) = ℓ (n - ℓ + 1) - (1 / 2) ∑_{|I ∆ J| = 2} (z_I - z_J)²` for `v ∈ {±1}^n`
  and `z_I = u_v[I] x[I]`.
* `signRound_corr_ge`: sign rounding of a unit vector `u₁` with `(u ⬝ᵥ u₁)² ≥ 1 - γ` yields
  `ṽ ∈ {±1}^n` with `vectorCorr v ṽ ≥ 1 - 4 γ`.
* `thm_recovery_even`, `thm_recovery_odd`, `thm_recovery`: **Theorem 1.7** (`main.tex:412-418`)
  for all orders `r ≥ 3`.
* `headline_nonvacuity_even`, `headline_nonvacuity_odd`: unconditional non-degenerate
  joint-hypothesis witnesses showing that all standing parameter regimes in the main theorems are
  non-empty on concrete intended-domain parameters (`r = 4`, `r = 3`).
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff Matrix

section VotingMatrixAndRecovery

/-- Helper entry for the voting matrix: `x (S ∪ {i})` when `i ∉ S`, else `0`. -/
private def votingTerm {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : SubsetIdx n ℓ → ℝ)
    (S : SubsetIdx n (ℓ - 1)) (i : Fin n) : ℝ :=
  if hi : i ∉ S.1 then
    x ⟨insert i S.1, by rw [Finset.card_insert_of_notMem hi, S.2]; omega⟩
  else 0

/-- The PSD voting matrix `W(x) : Matrix (Fin n) (Fin n) ℝ` built from a level-`ℓ` vector `x`:
`W(x)[i, j] = ∑_{S : |S| = ℓ - 1} y_S(i) y_S(j)`, where `y_S(i) = x(S ∪ {i})` if `i ∉ S` and
`0` otherwise (Wein–Alaoui–Moore 2019 §A.3, `main.tex:1002-1011`). -/
def votingMatrix {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : SubsetIdx n ℓ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ∑ S : SubsetIdx n (ℓ - 1), votingTerm hℓ x S i * votingTerm hℓ x S j

/-- Normalized correlation `|v ⬝ᵥ w| / (‖v‖₂ · ‖w‖₂)` between two vectors `v, w : Fin n → ℝ`. -/
noncomputable def vectorCorr {n : ℕ} (v w : Fin n → ℝ) : ℝ :=
  |v ⬝ᵥ w| / (Real.sqrt (v ⬝ᵥ v) * Real.sqrt (w ⬝ᵥ w))

/-- Coordinatewise sign rounding `signRound w i ∈ {±1}`. -/
@[expose] noncomputable def signRound {n : ℕ} (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if 0 ≤ w i then 1 else -1

/-- `vectorCorr v w` is always nonnegative. -/
theorem vectorCorr_nonneg {n : ℕ} (v w : Fin n → ℝ) : 0 ≤ vectorCorr v w := by
  dsimp only [vectorCorr]; positivity

/-- `votingMatrix hℓ x` is symmetric and positive semidefinite. -/
theorem votingMatrix_posSemidef {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : SubsetIdx n ℓ → ℝ) :
    (votingMatrix hℓ x).PosSemidef := by
  have hHerm : (votingMatrix hℓ x).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, votingMatrix]
    refine Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
  refine ⟨hHerm, fun w ↦ ?_⟩
  simp only [star_trivial, votingMatrix]
  have hfs : (w.sum fun i xi ↦ w.sum fun j xj ↦
      (xi * ∑ S : SubsetIdx n (ℓ - 1), votingTerm hℓ x S i * votingTerm hℓ x S j) * xj) =
      ∑ i : Fin n, ∑ j : Fin n,
        (w i * ∑ S : SubsetIdx n (ℓ - 1), votingTerm hℓ x S i * votingTerm hℓ x S j) * w j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hrew : (∑ i : Fin n, ∑ j : Fin n,
      (w i * ∑ S : SubsetIdx n (ℓ - 1), votingTerm hℓ x S i * votingTerm hℓ x S j) * w j) =
      ∑ S : SubsetIdx n (ℓ - 1), (∑ i : Fin n, w i * votingTerm hℓ x S i) ^ 2 := by
    calc (∑ i : Fin n, ∑ j : Fin n,
            (w i * ∑ S : SubsetIdx n (ℓ - 1), votingTerm hℓ x S i * votingTerm hℓ x S j) * w j)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ S : SubsetIdx n (ℓ - 1),
            (w i * votingTerm hℓ x S i) * (w j * votingTerm hℓ x S j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ ↦ by ring
      _ = ∑ i : Fin n, ∑ S : SubsetIdx n (ℓ - 1), ∑ j : Fin n,
            (w i * votingTerm hℓ x S i) * (w j * votingTerm hℓ x S j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ S : SubsetIdx n (ℓ - 1), ∑ i : Fin n, ∑ j : Fin n,
            (w i * votingTerm hℓ x S i) * (w j * votingTerm hℓ x S j) :=
          Finset.sum_comm
      _ = ∑ S : SubsetIdx n (ℓ - 1), (∑ i : Fin n, w i * votingTerm hℓ x S i) ^ 2 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  rw [hfs, hrew]
  exact Finset.sum_nonneg fun S _ ↦ sq_nonneg _

/-- Exact trace of the voting matrix: `Tr(W(x)) = ℓ · (x ⬝ᵥ x)`. -/
theorem votingMatrix_trace {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : SubsetIdx n ℓ → ℝ) :
    (votingMatrix hℓ x).trace = (ℓ : ℝ) * (x ⬝ᵥ x) := by
  classical
  simp only [Matrix.trace, Matrix.diag, votingMatrix, dotProduct]
  rw [Finset.sum_comm]
  have h1 : (∑ S : SubsetIdx n (ℓ - 1), ∑ i : Fin n,
      votingTerm hℓ x S i * votingTerm hℓ x S i) =
      ∑ p : Σ S : SubsetIdx n (ℓ - 1), {i : Fin n // i ∉ S.1},
        (x ⟨insert p.2.1 p.1.1, by rw [Finset.card_insert_of_notMem p.2.2, p.1.2]; omega⟩) ^ 2 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    trans (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ S.1),
        votingTerm hℓ x S i * votingTerm hℓ x S i)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∉ S.1
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi]; dsimp only [votingTerm]; rw [dite_eq_right hi, mul_zero]
    · refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
        (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun i hi ↦ by
          dsimp only [votingTerm]
          rw [dite_eq_left (Finset.mem_filter.mp hi).2, sq])
  have h2 : (ℓ : ℝ) * ∑ I : SubsetIdx n ℓ, x I * x I =
      ∑ q : Σ I : SubsetIdx n ℓ, {i : Fin n // i ∈ I.1}, (x q.1) ^ 2 := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, I.2, nsmul_eq_mul, sq]
  rw [h1, h2]
  refine Finset.sum_bij
    (fun p _ ↦ ⟨⟨insert p.2.1 p.1.1, by rw [Finset.card_insert_of_notMem p.2.2, p.1.2]; omega⟩,
      ⟨p.2.1, Finset.mem_insert_self _ _⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ heq ↦ ?_) (fun q _ ↦ ?_) (fun _ _ ↦ rfl)
  · rcases a with ⟨a1, ⟨a2, ha2⟩⟩
    rcases b with ⟨b1, ⟨b2, hb2⟩⟩
    have hi : a2 = b2 := by simpa using congrArg (fun z ↦ z.2.1) heq
    have hU : insert a2 a1.1 = insert b2 b1.1 := by simpa using congrArg (fun z ↦ z.1.1) heq
    have hS : a1 = b1 := by
      apply Subtype.ext
      have h' := congrArg (fun T ↦ T.erase a2) hU
      rw [Finset.erase_insert ha2, hi, Finset.erase_insert hb2] at h'; exact h'
    subst hS hi
    rfl
  · rcases q with ⟨I, ⟨i, hi⟩⟩
    refine ⟨⟨⟨I.1.erase i, by rw [Finset.card_erase_of_mem hi, I.2]⟩,
      ⟨i, Finset.notMem_erase _ _⟩⟩, Finset.mem_univ _, ?_⟩
    refine Sigma.ext (Subtype.ext (Finset.insert_erase hi)) ?_
    exact (Subtype.heq_iff_coe_eq (fun k ↦ by dsimp only; rw [Finset.insert_erase hi])).mpr rfl

/-- Exact Lagrange identity for the planted quadratic form of `votingMatrix`:
for `v ∈ {±1}^n`, `x : SubsetIdx n ℓ → ℝ` with `x ⬝ᵥ x = 1`, and `z I := plantedTensor v I * x I`,
`v ⬝ᵥ (W(x) *ᵥ v) = ℓ (n - ℓ + 1) - (1 / 2) ∑_{|I ∆ J| = 2} (z I - z J)²`. -/
theorem votingMatrix_planted_quad {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    {v : Fin n → ℝ} (hv : ∀ i, v i = 1 ∨ v i = -1)
    {x : SubsetIdx n ℓ → ℝ} (hx : x ⬝ᵥ x = 1) :
    let z : SubsetIdx n ℓ → ℝ := fun I ↦ plantedTensor v I * x I
    v ⬝ᵥ (votingMatrix hℓ x *ᵥ v) =
      (ℓ : ℝ) * ((n : ℝ) - (ℓ : ℝ) + 1) -
        (1 / 2 : ℝ) * ∑ I : SubsetIdx n ℓ,
          ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
            (z I - z J) ^ 2 := by
  classical
  intro z
  have hsq : ∀ i : Fin n, v i * v i = 1 := fun i ↦ by rcases hv i with h | h <;> simp [h]
  have hp_sq : ∀ S : Finset (Fin n), (∏ k ∈ S, v k) ^ 2 = 1 := fun S ↦ by
    rw [sq, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun k _ ↦ hsq k
  -- Step 1: `v ⬝ᵥ (W *ᵥ v) = ∑_S (∑_{i ∉ S} z (insert i S))^2`.
  have hquad_z : v ⬝ᵥ (votingMatrix hℓ x *ᵥ v) =
      ∑ S : SubsetIdx n (ℓ - 1),
        (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ i ∉ S.1),
          votingTerm hℓ z S i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, votingMatrix]
    have h1 : (∑ i : Fin n, v i * ∑ j : Fin n,
        (∑ S : SubsetIdx n (ℓ - 1), votingTerm hℓ x S i * votingTerm hℓ x S j) * v j) =
        ∑ S : SubsetIdx n (ℓ - 1), (∑ i : Fin n, v i * votingTerm hℓ x S i) ^ 2 := by
      calc _ = ∑ i : Fin n, ∑ j : Fin n, ∑ S : SubsetIdx n (ℓ - 1),
              (v i * votingTerm hℓ x S i) * (v j * votingTerm hℓ x S j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ ↦ by ring
        _ = ∑ i : Fin n, ∑ S : SubsetIdx n (ℓ - 1), ∑ j : Fin n,
              (v i * votingTerm hℓ x S i) * (v j * votingTerm hℓ x S j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ S : SubsetIdx n (ℓ - 1), ∑ i : Fin n, ∑ j : Fin n,
              (v i * votingTerm hℓ x S i) * (v j * votingTerm hℓ x S j) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    rw [h1]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have h2 : (∑ i : Fin n, v i * votingTerm hℓ x S i) =
        (∏ k ∈ S.1, v k) *
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ i ∉ S.1),
          votingTerm hℓ z S i := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [votingTerm]
      by_cases hi : i ∉ S.1
      · rw [ite_eq_left hi, dite_eq_left hi, dite_eq_left hi]
        simp only [z, plantedTensor_apply, Finset.prod_insert hi]
        have hvv : v i * (∏ k ∈ S.1, v k) * (∏ k ∈ S.1, v k) = v i := by
          rw [mul_assoc, ← sq, hp_sq, mul_one]
        calc v i * x ⟨insert i S.1, _⟩
            = (v i * (∏ k ∈ S.1, v k) * (∏ k ∈ S.1, v k)) * x ⟨insert i S.1, _⟩ := by rw [hvv]
          _ = (∏ k ∈ S.1, v k) * (v i * (∏ k ∈ S.1, v k) * x ⟨insert i S.1, _⟩) := by ring
      · rw [ite_eq_right hi, dite_eq_right hi]; ring
    rw [h2, mul_pow, hp_sq, one_mul]
  -- Step 2: Expand `(∑_{i ∈ A} f i)^2 = |A| * ∑ (f i)^2 - (1/2) * ∑_i ∑_j (f i - f j)^2`.
  have hlagrange : ∀ (A : Finset (Fin n)) (f : Fin n → ℝ),
      (∑ i ∈ A, f i) ^ 2 = (A.card : ℝ) * (∑ i ∈ A, (f i) ^ 2) -
        (1 / 2 : ℝ) * ∑ i ∈ A, ∑ j ∈ A, (f i - f j) ^ 2 := by
    intro A f
    have hexp : ∑ i ∈ A, ∑ j ∈ A, (f i - f j) ^ 2 =
        2 * (A.card : ℝ) * (∑ i ∈ A, (f i) ^ 2) - 2 * (∑ i ∈ A, f i) ^ 2 := by
      have h1 : ∀ i ∈ A, ∑ j ∈ A, (f i - f j) ^ 2 =
          (A.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ A, f j) + ∑ j ∈ A, (f j) ^ 2 := fun i _ ↦ by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul]
        have hmid : (∑ j ∈ A, 2 * f i * f j) = 2 * f i * ∑ j ∈ A, f j := by rw [← Finset.mul_sum]
        rw [hmid]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, sq]
      have hmul2 : (∑ i ∈ A, 2 * f i) = 2 * ∑ i ∈ A, f i := by rw [← Finset.mul_sum]
      rw [hmul2]
      ring
    linarith
  -- Apply Lagrange per `S` and sum both pieces!
  rw [hquad_z]
  have hsplit : ∀ S : SubsetIdx n (ℓ - 1),
      (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ i ∉ S.1),
        votingTerm hℓ z S i) ^ 2 =
      ((n : ℝ) - (ℓ : ℝ) + 1) *
        (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ i ∉ S.1),
          (votingTerm hℓ x S i) ^ 2) -
      (1 / 2 : ℝ) *
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ i ∉ S.1),
          ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j ∉ S.1),
            (votingTerm hℓ z S i - votingTerm hℓ z S j) ^ 2 := by
    intro S
    let A := (Finset.univ : Finset (Fin n)).filter (fun i ↦ i ∉ S.1)
    have hAc : (A.card : ℝ) = (n : ℝ) - (ℓ : ℝ) + 1 := by
      have hfilt : A = Finset.univ \ S.1 := by ext i; simp [A]
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, S.2]
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      have hℓnR : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓn
      rw [Nat.cast_sub (by omega : ℓ - 1 ≤ n), Nat.cast_sub hℓ, Nat.cast_one]; ring
    have hlag := hlagrange A (votingTerm hℓ z S)
    have hA2 : (∑ i ∈ A, (votingTerm hℓ z S i) ^ 2) = ∑ i ∈ A, (votingTerm hℓ x S i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp only [votingTerm]
      rw [dite_eq_left (Finset.mem_filter.mp hi).2, dite_eq_left (Finset.mem_filter.mp hi).2]
      dsimp only [z]; rw [plantedTensor_apply, mul_pow, hp_sq, one_mul]
    rw [hA2, hAc] at hlag
    exact hlag
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Term 1 equals `((n - ℓ + 1) * ℓ) * (x ⬝ᵥ x) = ℓ * (n - ℓ + 1)` by `votingMatrix_trace`!
  have hterm1 : (∑ S : SubsetIdx n (ℓ - 1),
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ i ∉ S.1),
        (votingTerm hℓ x S i) ^ 2) =
      (ℓ : ℝ) := by
    have htr := votingMatrix_trace hℓ x
    rw [hx, mul_one] at htr
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, votingMatrix]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [votingTerm]
    split_ifs <;> ring
  -- Term 2 equals `∑_I ∑_{J : |I ∆ J| = 2} (z I - z J)^2` by 1-to-1 bijection!
  have hterm2 : (∑ S : SubsetIdx n (ℓ - 1),
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ i ∉ S.1),
        ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j ∉ S.1),
          (votingTerm hℓ z S i - votingTerm hℓ z S j) ^ 2) =
      ∑ I : SubsetIdx n ℓ,
        ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
          (z I - z J) ^ 2 := by
    let LHS_set := (Finset.univ : Finset (SubsetIdx n (ℓ - 1))).sigma fun S ↦
      (((Finset.univ : Finset (Fin n)).filter (fun i ↦ i ∉ S.1)) ×ˢ
       ((Finset.univ : Finset (Fin n)).filter (fun j ↦ j ∉ S.1))).filter fun p ↦ p.1 ≠ p.2
    let RHS_set := (Finset.univ : Finset (SubsetIdx n ℓ)).sigma fun I ↦
      Finset.univ.filter fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2
    have hL : (∑ S : SubsetIdx n (ℓ - 1),
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ i ∉ S.1),
          ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j ∉ S.1),
            (votingTerm hℓ z S i - votingTerm hℓ z S j) ^ 2) =
        ∑ p ∈ LHS_set.attach,
          (z ⟨insert p.1.2.1 p.1.1.1, by
              have h := (Finset.mem_filter.mp (Finset.mem_product.mp
                (Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).2).1).1).2
              rw [Finset.card_insert_of_notMem h, p.1.1.2]; omega⟩ -
           z ⟨insert p.1.2.2 p.1.1.1, by
              have h := (Finset.mem_filter.mp (Finset.mem_product.mp
                (Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).2).1).2).2
              rw [Finset.card_insert_of_notMem h, p.1.1.2]; omega⟩) ^ 2 := by
      trans (∑ p ∈ LHS_set, (votingTerm hℓ z p.1 p.2.1 - votingTerm hℓ z p.1 p.2.2) ^ 2)
      · rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        dsimp only
        rw [Finset.sum_filter (s := _ ×ˢ _), Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hne
        · rfl
        · rw [show i = j from not_ne_iff.mp hne]; ring
      · rw [← Finset.sum_attach (s := LHS_set)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hp := Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).2
        have hi := (Finset.mem_filter.mp (Finset.mem_product.mp hp.1).1).2
        have hj := (Finset.mem_filter.mp (Finset.mem_product.mp hp.1).2).2
        dsimp only [votingTerm]
        rw [dite_eq_left hi, dite_eq_left hj]
    have hR : (∑ I : SubsetIdx n ℓ,
        ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2), (z I - z J) ^ 2) =
        ∑ q ∈ RHS_set, (z q.1 - z q.2) ^ 2 := by
      rw [Finset.sum_sigma]
    rw [hL, hR]
    refine Finset.sum_bij
      (fun p _ ↦
        ⟨⟨insert p.1.2.1 p.1.1.1, by
            have h := (Finset.mem_filter.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).2).1).1).2
            rw [Finset.card_insert_of_notMem h, p.1.1.2]; omega⟩,
         ⟨insert p.1.2.2 p.1.1.1, by
            have h := (Finset.mem_filter.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).2).1).2).2
            rw [Finset.card_insert_of_notMem h, p.1.1.2]; omega⟩⟩)
      (fun p _ ↦ ?_) (fun a _ b _ heq ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · have hp := Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).2
      have hi := (Finset.mem_filter.mp (Finset.mem_product.mp hp.1).1).2
      have hj := (Finset.mem_filter.mp (Finset.mem_product.mp hp.1).2).2
      have hne := hp.2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hsd : insert p.1.2.1 p.1.1.1 \ insert p.1.2.2 p.1.1.1 = {p.1.2.1} := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hk, hnot⟩
          · rfl
          · exact (hnot (Or.inr hk)).elim
        · rintro rfl; exact ⟨Or.inl rfl, fun hm ↦ hm.elim hne hi⟩
      have hcard_eq : (insert p.1.2.1 p.1.1.1).card = (insert p.1.2.2 p.1.1.1).card := by
        rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj]
      rw [card_symmDiff_eq_two_mul_card_sdiff hcard_eq, hsd, Finset.card_singleton]
    · have ha := Finset.mem_filter.mp (Finset.mem_sigma.mp a.2).2
      have hb := Finset.mem_filter.mp (Finset.mem_sigma.mp b.2).2
      have hai := (Finset.mem_filter.mp (Finset.mem_product.mp ha.1).1).2
      have haj := (Finset.mem_filter.mp (Finset.mem_product.mp ha.1).2).2
      have hbi := (Finset.mem_filter.mp (Finset.mem_product.mp hb.1).1).2
      have hbj := (Finset.mem_filter.mp (Finset.mem_product.mp hb.1).2).2
      have hI : insert a.1.2.1 a.1.1.1 = insert b.1.2.1 b.1.1.1 := by
        simpa using congrArg (fun w ↦ w.1.1) heq
      have hJ : insert a.1.2.2 a.1.1.1 = insert b.1.2.2 b.1.1.1 := by
        simpa using congrArg (fun w ↦ w.2.1) heq
      have hS : a.1.1 = b.1.1 := by
        apply Subtype.ext
        have h1 : insert a.1.2.1 a.1.1.1 ∩ insert a.1.2.2 a.1.1.1 = a.1.1.1 := by
          ext k; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h' | h'⟩
            · exact (ha.2 (h.symm.trans h')).elim
            · exact h'
            · exact h
            · exact h
          · intro hk; exact ⟨Or.inr hk, Or.inr hk⟩
        have h2 : insert b.1.2.1 b.1.1.1 ∩ insert b.1.2.2 b.1.1.1 = b.1.1.1 := by
          ext k; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h' | h'⟩
            · exact (hb.2 (h.symm.trans h')).elim
            · exact h'
            · exact h
            · exact h
          · intro hk; exact ⟨Or.inr hk, Or.inr hk⟩
        rw [← h1, ← h2, hI, hJ]
      have hSval : a.1.1.1 = b.1.1.1 := congrArg Subtype.val hS
      have hi : a.1.2.1 = b.1.2.1 := by
        have h' := congrArg (fun T ↦ T \ a.1.1.1) hI
        rw [Finset.insert_sdiff_of_notMem _ hai, hSval, Finset.insert_sdiff_of_notMem _ hbi,
          Finset.sdiff_self] at h'
        exact Finset.singleton_injective (by simpa using h')
      have hj : a.1.2.2 = b.1.2.2 := by
        have h' := congrArg (fun T ↦ T \ a.1.1.1) hJ
        rw [Finset.insert_sdiff_of_notMem _ haj, hSval, Finset.insert_sdiff_of_notMem _ hbj,
          Finset.sdiff_self] at h'
        exact Finset.singleton_injective (by simpa using h')
      exact Subtype.ext (Sigma.ext hS (heq_of_eq (Prod.ext hi hj)))
    · have hIJ : (q.1.1 ∆ q.2.1).card = 2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
      have hsd1 : (q.1.1 \ q.2.1).card = 1 := by
        have := card_symmDiff_eq_two_mul_card_sdiff (q.1.2.trans q.2.2.symm); omega
      have hsd2 : (q.2.1 \ q.1.1).card = 1 := by
        have := card_symmDiff_eq_two_mul_card_sdiff (q.2.2.trans q.1.2.symm)
        rw [symmDiff_comm] at this; omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hsd1
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hsd2
      have hSc : (q.1.1 ∩ q.2.1).card = ℓ - 1 := by
        have := Finset.card_sdiff_add_card_inter q.1.1 q.2.1
        rw [hsd1, q.1.2] at this; omega
      have hi_mem : i ∈ q.1.1 \ q.2.1 := hi_eq ▸ Finset.mem_singleton_self i
      have hj_mem : j ∈ q.2.1 \ q.1.1 := hj_eq ▸ Finset.mem_singleton_self j
      have hi_not : i ∉ q.1.1 ∩ q.2.1 :=
        fun hm ↦ (Finset.mem_sdiff.mp hi_mem).2 (Finset.mem_inter.mp hm).2
      have hj_not : j ∉ q.1.1 ∩ q.2.1 :=
        fun hm ↦ (Finset.mem_sdiff.mp hj_mem).2 (Finset.mem_inter.mp hm).1
      have hne : i ≠ j :=
        fun heq ↦ (Finset.mem_sdiff.mp hj_mem).2 (heq ▸ (Finset.mem_sdiff.mp hi_mem).1)
      have hIeq : insert i (q.1.1 ∩ q.2.1) = q.1.1 := by
        rw [← Finset.singleton_union, ← hi_eq, Finset.sdiff_union_inter]
      have hJeq : insert j (q.1.1 ∩ q.2.1) = q.2.1 := by
        rw [← Finset.singleton_union, ← hj_eq, Finset.inter_comm, Finset.sdiff_union_inter]
      have hp_mem : ⟨⟨q.1.1 ∩ q.2.1, hSc⟩, (i, j)⟩ ∈ LHS_set :=
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_not⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_not⟩⟩, hne⟩⟩
      exact ⟨⟨_, hp_mem⟩, Finset.mem_univ _,
        Sigma.ext (Subtype.ext hIeq) (heq_of_eq (Subtype.ext hJeq))⟩
  rw [hterm1, hterm2]
  ring

/-- Sign rounding of a unit vector `u₁` with `(u ⬝ᵥ u₁)² ≥ 1 - γ` (where `u = v / √n` for
`v ∈ {±1}^n`) satisfies `vectorCorr v (signRound u₁) ≥ 1 - 4 γ`. -/
theorem signRound_corr_ge {n : ℕ} (hn : 1 ≤ n) {v : Fin n → ℝ}
    (hv : ∀ i, v i = 1 ∨ v i = -1) {u₁ : EuclideanSpace ℝ (Fin n)} (hu₁ : ‖u₁‖ = 1)
    {γ : ℝ} (_hγ : 0 ≤ γ)
    (hcorr : 1 - γ ≤ (((Real.sqrt (n : ℝ))⁻¹ • v) ⬝ᵥ u₁.ofLp) ^ 2) :
    1 - 4 * γ ≤ vectorCorr v (signRound u₁.ofLp) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : ∀ i : Fin n, v i * v i = 1 := fun i ↦ by rcases hv i with h | h <;> simp [h]
  have hv_dot : v ⬝ᵥ v = (n : ℝ) := by
    simp only [dotProduct]; simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsr_dot : signRound u₁.ofLp ⬝ᵥ signRound u₁.ofLp = (n : ℝ) := by
    simp only [dotProduct, signRound]
    have h1 : ∀ i : Fin n, (if 0 ≤ u₁.ofLp i then (1 : ℝ) else -1) *
        (if 0 ≤ u₁.ofLp i then 1 else -1) = 1 := fun i ↦ by split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hu₁_dot : u₁.ofLp ⬝ᵥ u₁.ofLp = 1 := by
    have := EuclideanSpace.norm_sq_eq u₁
    rw [hu₁] at this; simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using this.symm
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((Real.sqrt (n : ℝ))⁻¹ • v)
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    simp only [u, Pi.smul_apply, smul_eq_mul, dotProduct]
    have h1 : ∀ i : Fin n, ((Real.sqrt (n : ℝ))⁻¹ * v i) * ((Real.sqrt (n : ℝ))⁻¹ * v i) =
        (n : ℝ)⁻¹ := fun i ↦ by
      calc ((Real.sqrt (n : ℝ))⁻¹ * v i) * ((Real.sqrt (n : ℝ))⁻¹ * v i)
          = ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) * (v i * v i) := by ring
        _ = (n : ℝ)⁻¹ * 1 := by rw [← mul_inv, Real.mul_self_sqrt hn_pos.le, hsq]
        _ = (n : ℝ)⁻¹ := mul_one _
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  have hu_norm : ‖u‖ = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hu_dot
    nlinarith [norm_nonneg u]
  have habs_le1 : |u.ofLp ⬝ᵥ u₁.ofLp| ≤ 1 := by
    have h1 := abs_real_inner_le_norm u u₁
    rw [hu_norm, hu₁, mul_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm] at h1
    exact h1
  have habs_ge : 1 - γ ≤ |u.ofLp ⬝ᵥ u₁.ofLp| := by
    have h1 : (u.ofLp ⬝ᵥ u₁.ofLp) ^ 2 ≤ |u.ofLp ⬝ᵥ u₁.ofLp| := by
      rw [← sq_abs]
      have := mul_le_mul_of_nonneg_right habs_le1 (abs_nonneg (u.ofLp ⬝ᵥ u₁.ofLp))
      linarith
    exact hcorr.trans h1
  let s : ℝ := if 0 ≤ u.ofLp ⬝ᵥ u₁.ofLp then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> ring
  have hs_dot : s * (u.ofLp ⬝ᵥ u₁.ofLp) = |u.ofLp ⬝ᵥ u₁.ofLp| := by
    dsimp only [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [abs_of_neg h]; ring
  have hl2_le : ∑ i : Fin n, (u.ofLp i - s * u₁.ofLp i) ^ 2 ≤ 2 * γ := by
    have hexp : ∑ i : Fin n, (u.ofLp i - s * u₁.ofLp i) ^ 2 =
        u.ofLp ⬝ᵥ u.ofLp - 2 * s * (u.ofLp ⬝ᵥ u₁.ofLp) + s ^ 2 * (u₁.ofLp ⬝ᵥ u₁.ofLp) := by
      simp only [dotProduct, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, hu_dot, hu₁_dot, hs_sq, mul_one, mul_assoc, hs_dot]
    linarith
  let w : Fin n → ℝ := fun i ↦ s * signRound u₁.ofLp i
  let Bad := Finset.univ.filter fun i : Fin n ↦ v i ≠ w i
  have hbad_le : (Bad.card : ℝ) * (n : ℝ)⁻¹ ≤ 2 * γ := by
    have hpt : ∀ i ∈ Bad, (n : ℝ)⁻¹ ≤ (u.ofLp i - s * u₁.ofLp i) ^ 2 := by
      intro i hi
      have hne : v i ≠ w i := (Finset.mem_filter.mp hi).2
      have hprod_le : v i * (s * u₁.ofLp i) ≤ 0 := by
        dsimp only [w, s, signRound] at hne ⊢
        by_cases h1 : 0 ≤ u.ofLp ⬝ᵥ u₁.ofLp <;> by_cases h2 : 0 ≤ u₁.ofLp i <;>
          rcases hv i with hvi | hvi <;> simp only [h1, h2, hvi, ↓reduceIte] at hne ⊢ <;>
          try (exfalso; apply hne; norm_num; done)
        all_goals linarith
      have hsq_ge : (u.ofLp i) ^ 2 ≤ (u.ofLp i - s * u₁.ofLp i) ^ 2 := by
        have h1 : 0 ≤ -2 * (u.ofLp i * (s * u₁.ofLp i)) := by
          change 0 ≤ -2 * (((Real.sqrt (n : ℝ))⁻¹ * v i) * (s * u₁.ofLp i))
          have h2 : ((Real.sqrt (n : ℝ))⁻¹ * v i) * (s * u₁.ofLp i) =
              (Real.sqrt (n : ℝ))⁻¹ * (v i * (s * u₁.ofLp i)) := by ring
          rw [h2]
          have : (Real.sqrt (n : ℝ))⁻¹ * (v i * (s * u₁.ofLp i)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hprod_le
          linarith
        nlinarith [sq_nonneg (s * u₁.ofLp i)]
      have hu2 : (u.ofLp i) ^ 2 = (n : ℝ)⁻¹ := by
        change ((Real.sqrt (n : ℝ))⁻¹ * v i) ^ 2 = (n : ℝ)⁻¹
        rw [mul_pow, show v i ^ 2 = 1 by rw [sq]; exact hsq i, mul_one, inv_pow,
          Real.sq_sqrt hn_pos.le]
      linarith
    calc (Bad.card : ℝ) * (n : ℝ)⁻¹
        = ∑ _i ∈ Bad, (n : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Bad, (u.ofLp i - s * u₁.ofLp i) ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ i : Fin n, (u.ofLp i - s * u₁.ofLp i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ 2 * γ := hl2_le
  have hdot_ge : (n : ℝ) * (1 - 4 * γ) ≤ v ⬝ᵥ w := by
    have hterm : ∀ i : Fin n, v i * w i = if i ∈ Bad then -1 else 1 := by
      intro i
      by_cases hi : i ∈ Bad
      · rw [ite_eq_left hi]
        have hne : v i ≠ w i := (Finset.mem_filter.mp hi).2
        dsimp only [w, s, signRound] at hne ⊢
        by_cases h1 : 0 ≤ u.ofLp ⬝ᵥ u₁.ofLp <;> by_cases h2 : 0 ≤ u₁.ofLp i <;>
          rcases hv i with hvi | hvi <;> simp only [h1, h2, hvi, ↓reduceIte] at hne ⊢ <;>
          try (exfalso; apply hne; norm_num; done)
        all_goals norm_num
      · rw [ite_eq_right hi]
        have heq : v i = w i := by simpa [Bad] using hi
        rw [← heq]; exact hsq i
    simp only [dotProduct]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcompl : (Finset.univ.filter fun i ↦ i ∉ Bad).card + Bad.card = n := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ i ∈ Bad)
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
        Fintype.card_fin] at this
      omega
    have hcomplR : ((Finset.univ.filter fun i ↦ i ∉ Bad).card : ℝ) = (n : ℝ) - (Bad.card : ℝ) := by
      have : ((Finset.univ.filter fun i ↦ i ∉ Bad).card : ℝ) + (Bad.card : ℝ) = (n : ℝ) := by
        exact_mod_cast hcompl
      linarith
    have hbad_n : (Bad.card : ℝ) ≤ 2 * γ * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hbad_le hn_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one] at this
    rw [hcomplR]; linarith
  have habs_w : |v ⬝ᵥ signRound u₁.ofLp| = |v ⬝ᵥ w| := by
    have hw_eq : v ⬝ᵥ w = s * (v ⬝ᵥ signRound u₁.ofLp) := by
      simp only [dotProduct, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hw_eq, abs_mul, show |s| = 1 from by dsimp only [s]; split_ifs <;> norm_num, one_mul]
  have hcorr_eq : vectorCorr v (signRound u₁.ofLp) = |v ⬝ᵥ signRound u₁.ofLp| / (n : ℝ) := by
    dsimp only [vectorCorr]
    rw [hv_dot, hsr_dot, Real.mul_self_sqrt hn_pos.le]
  rw [hcorr_eq, habs_w, le_div_iff₀ hn_pos]
  linarith [le_abs_self (v ⬝ᵥ w)]

/-- Helper: existence of a unit vector maximizing the Rayleigh quotient of a real Hermitian
matrix. -/
theorem exists_top_unit_eigenvector {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ x : EuclideanSpace ℝ ι, ‖x‖ = 1 ∧
      ∀ w : EuclideanSpace ℝ ι, ‖w‖ = 1 → w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) ≤ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  classical
  obtain ⟨j, hj⟩ := exists_max_eigenvalue_unit_vec hA
  refine ⟨hA.eigenvectorBasis j, hA.eigenvectorBasis.orthonormal.1 j, fun w hw ↦ ?_⟩
  have hbj : (hA.eigenvectorBasis j).ofLp ⬝ᵥ (A *ᵥ (hA.eigenvectorBasis j).ofLp) =
      hA.eigenvalues j := by
    have := hA.eigenvalues_eq j; simpa using this.symm
  rw [hbj]
  exact hj w hw

/-- Algorithmic recovery function for even-`r` Tensor PCA: given a symmetric tensor `T`, compute a
top unit eigenvector `x` of `M_ℓ(T)`, form the PSD voting matrix `W(x)`, compute a top unit
eigenvector `u₁` of `W(x)`, and return `signRound u₁ ∈ {±1}^n`. -/
@[expose] noncomputable def recoverEven (n r ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (T : SymTensor n r) :
    Fin n → ℝ := by
  classical
  have : Nonempty (SubsetIdx n ℓ) :=
    let h := Finset.exists_subset_card_eq (show ℓ ≤ (Finset.univ : Finset (Fin n)).card by
      simpa using hℓn)
    ⟨⟨h.choose, h.choose_spec.2⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let x := Classical.choose (exists_top_unit_eigenvector (kikuchiMatrixEven_isHermitian n r ℓ T))
  let W := votingMatrix hℓ x.ofLp
  let u₁ := Classical.choose
    (exists_top_unit_eigenvector (votingMatrix_posSemidef hℓ x.ofLp).isHermitian)
  exact signRound u₁.ofLp

/-- Every coordinate of `signRound u` is `±1`. -/
theorem signRound_mem_pm_one {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    signRound u i = 1 ∨ signRound u i = -1 := by
  dsimp only [signRound]; split_ifs <;> simp

/-- Every coordinate output by `recoverEven` is `±1`. -/
theorem recoverEven_mem_pm_one (n r ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (T : SymTensor n r)
    (i : Fin n) :
    recoverEven n r ℓ hℓ hℓn T i = 1 ∨ recoverEven n r ℓ hℓ hℓn T i = -1 := by
  dsimp only [recoverEven]
  exact signRound_mem_pm_one _ i

/-- Algorithmic recovery function for odd-`r` Tensor PCA: identical PSD voting-matrix rounding
applied to a top unit eigenvector of `kikuchiMatrixOdd n r ℓ T`. -/
@[expose] noncomputable def recoverOdd (n r ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (T : SymTensor n r) :
    Fin n → ℝ := by
  classical
  have : Nonempty (SubsetIdx n ℓ) :=
    let h := Finset.exists_subset_card_eq (show ℓ ≤ (Finset.univ : Finset (Fin n)).card by
      simpa using hℓn)
    ⟨⟨h.choose, h.choose_spec.2⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let x := Classical.choose (exists_top_unit_eigenvector (kikuchiMatrixOdd_isHermitian n r ℓ T))
  let W := votingMatrix hℓ x.ofLp
  let u₁ := Classical.choose
    (exists_top_unit_eigenvector (votingMatrix_posSemidef hℓ x.ofLp).isHermitian)
  exact signRound u₁.ofLp

/-- Every coordinate output by `recoverOdd` is `±1`. -/
theorem recoverOdd_mem_pm_one (n r ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (T : SymTensor n r)
    (i : Fin n) :
    recoverOdd n r ℓ hℓ hℓn T i = 1 ∨ recoverOdd n r ℓ hℓ hℓn T i = -1 := by
  dsimp only [recoverOdd]
  exact signRound_mem_pm_one _ i

end VotingMatrixAndRecovery

end Papers.arxiv_2510_03061
