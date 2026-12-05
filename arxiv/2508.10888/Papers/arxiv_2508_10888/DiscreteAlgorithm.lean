module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import PaperLib.Optimization.FirstOrder.BlockCoordinateAscent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2508_10888.DiscreteCCOT

/-!
# Cyclic Block Coordinate Ascent Algorithm for Discrete `CCOT`

Formalizes the closed-form cyclic block coordinate ascent algorithm of Section 5.5 in
`CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`) under standard Lean
axioms: closed-form block updates (`blockUpdateA`, `blockUpdateB`, `blockUpdateA'`,
`blockUpdateB'`), row-wise Cauchy–Schwarz claim and uniqueness on `relint(Γ̄_d)`
(`blockUpdateA_unique_maximizer`, etc.), localized Tseng convergence and unconditional
envelope-limit stationarity (`ccotBCASeq_converges_to_coordMaximizer`,
`ccotBCASeq_isCoordMaximizer_of_tendsto`, `ccotBCASeq_isCoordMaximizer_of_pos_tensor`), and
discrete `CGW = CCOT` equivalence under positive-semidefinite kernels
(`cgwDist_sq_eq_ccotDist_sq_of_posSemidef_discrete`).

## Formalization Notes

- In Corollary 6 (`\label{corollary:stable_point}`, `CGW_arXiv_revised.tex`, line 1814,
  `arXiv:2508.10888v2`), the proof states that `F` restricted to all of `\overline{\Gamma}_d`
  attains a unique maximum in each coordinate block and invokes Tseng's theorem directly. In fact,
  Lemma 10 establishes uniqueness only on `\mathrm{relint}(\overline{\Gamma}_d)` (and on boundary
  points where a row or column of a fixed block vanishes, the complementary block maximizer is
  non-unique). For arbitrary nonnegative `Ω^δ ≥ 0`, we prove that every cluster point of the cyclic
  `BCA` iterates initialized in `\mathrm{relint}(\overline{\Gamma}_d)` is unconditionally a
  block-`A` and block-`B'` maximizer, that any cluster point in
  `\mathrm{relint}(\overline{\Gamma}_d)` is a full 4-block coordinatewise maximizer, and that any
  convergent limit (more generally, any subsequential limit with `x (φ r + 1) → zStar`) is
  unconditionally a full 4-block coordinatewise maximizer without positivity or relative-interior
  assumptions (`ccotBCASeq_isCoordMaximizer_of_tendsto`,
  `ccotBCASeq_converges_to_coordMaximizer`). Under strictly positive `Ω^δ > 0`, every cluster point
  is unconditionally a full 4-block coordinatewise maximizer
  (`ccotBCASeq_isCoordMaximizer_of_pos_tensor`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix NNReal Topology

universe u u' v v'

/-! ### 4. Closed-Form Block Updates, Localized Tseng Convergence, and `CGW = CCOT` -/

section Sec4Defs
variable {n m n' m' : ℕ} (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
  (a : Fin n → ℝ) (b : Fin m → ℝ) (a' : Fin n' → ℝ) (b' : Fin m' → ℝ)
  (A B : Matrix (Fin n) (Fin m) ℝ) (A' B' : Matrix (Fin n') (Fin m') ℝ)

/-- Auxiliary `n × m` affinity matrix `P_{ik} = ∑_{j,l} Ωd_{ijkl} √(A'_{jl} B'_{jl})`. -/
def matrixP : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i k ↦ ∑ j, ∑ l, Ωd i j k l * Real.sqrt (A' j l * B' j l)
theorem matrixP_def : matrixP Ωd A' B' =
    Matrix.of fun i k ↦ ∑ j, ∑ l, Ωd i j k l * Real.sqrt (A' j l * B' j l) := by rfl
@[grind =] theorem matrixP_apply (i : Fin n) (k : Fin m) : matrixP Ωd A' B' i k =
    ∑ j, ∑ l, Ωd i j k l * Real.sqrt (A' j l * B' j l) := by rfl

/-- Auxiliary `n' × m'` affinity matrix `Q_{jl} = ∑_{i,k} Ωd_{ijkl} √(A_{ik} B_{ik})`. -/
def matrixQ : Matrix (Fin n') (Fin m') ℝ :=
  Matrix.of fun j l ↦ ∑ i, ∑ k, Ωd i j k l * Real.sqrt (A i k * B i k)
theorem matrixQ_def : matrixQ Ωd A B =
    Matrix.of fun j l ↦ ∑ i, ∑ k, Ωd i j k l * Real.sqrt (A i k * B i k) := by rfl
@[grind =] theorem matrixQ_apply (j : Fin n') (l : Fin m') : matrixQ Ωd A B j l =
    ∑ i, ∑ k, Ωd i j k l * Real.sqrt (A i k * B i k) := by rfl

/-- Closed-form block update for `A` keeping `(B, A', B')` fixed. -/
def blockUpdateA : Matrix (Fin n) (Fin m) ℝ :=
  let P := matrixP Ωd A' B'
  Matrix.of fun i k ↦
    if 0 < ∑ r, B i r * P i r ^ 2 then a i * (B i k * P i k ^ 2) / ∑ r, B i r * P i r ^ 2 else 0
theorem blockUpdateA_def : blockUpdateA Ωd a B A' B' =
    Matrix.of fun i k ↦ if 0 < ∑ r, B i r * matrixP Ωd A' B' i r ^ 2 then
      a i * (B i k * matrixP Ωd A' B' i k ^ 2) / ∑ r, B i r * matrixP Ωd A' B' i r ^ 2
    else 0 := by rfl
@[grind =] theorem blockUpdateA_apply (i : Fin n) (k : Fin m) :
    blockUpdateA Ωd a B A' B' i k = if 0 < ∑ r, B i r * matrixP Ωd A' B' i r ^ 2 then
      a i * (B i k * matrixP Ωd A' B' i k ^ 2) / ∑ r, B i r * matrixP Ωd A' B' i r ^ 2
    else 0 := by rfl

/-- Closed-form block update for `B` keeping `(A, A', B')` fixed. -/
def blockUpdateB : Matrix (Fin n) (Fin m) ℝ :=
  let P := matrixP Ωd A' B'
  Matrix.of fun i k ↦
    if 0 < ∑ r, A r k * P r k ^ 2 then b k * (A i k * P i k ^ 2) / ∑ r, A r k * P r k ^ 2 else 0
theorem blockUpdateB_def : blockUpdateB Ωd b A A' B' =
    Matrix.of fun i k ↦ if 0 < ∑ r, A r k * matrixP Ωd A' B' r k ^ 2 then
      b k * (A i k * matrixP Ωd A' B' i k ^ 2) / ∑ r, A r k * matrixP Ωd A' B' r k ^ 2
    else 0 := by rfl
@[grind =] theorem blockUpdateB_apply (i : Fin n) (k : Fin m) :
    blockUpdateB Ωd b A A' B' i k = if 0 < ∑ r, A r k * matrixP Ωd A' B' r k ^ 2 then
      b k * (A i k * matrixP Ωd A' B' i k ^ 2) / ∑ r, A r k * matrixP Ωd A' B' r k ^ 2
    else 0 := by rfl

/-- Closed-form block update for `A'` keeping `(A, B, B')` fixed. -/
def blockUpdateA' : Matrix (Fin n') (Fin m') ℝ :=
  let Q := matrixQ Ωd A B
  Matrix.of fun j l ↦
    if 0 < ∑ r, B' j r * Q j r ^ 2 then a' j * (B' j l * Q j l ^ 2) / ∑ r, B' j r * Q j r ^ 2
    else 0
theorem blockUpdateA'_def : blockUpdateA' Ωd a' A B B' =
    Matrix.of fun j l ↦ if 0 < ∑ r, B' j r * matrixQ Ωd A B j r ^ 2 then
      a' j * (B' j l * matrixQ Ωd A B j l ^ 2) / ∑ r, B' j r * matrixQ Ωd A B j r ^ 2
    else 0 := by rfl
@[grind =] theorem blockUpdateA'_apply (j : Fin n') (l : Fin m') :
    blockUpdateA' Ωd a' A B B' j l = if 0 < ∑ r, B' j r * matrixQ Ωd A B j r ^ 2 then
      a' j * (B' j l * matrixQ Ωd A B j l ^ 2) / ∑ r, B' j r * matrixQ Ωd A B j r ^ 2
    else 0 := by rfl

/-- Closed-form block update for `B'` keeping `(A, B, A')` fixed (using `A' j l * Q j l ^ 2`). -/
def blockUpdateB' : Matrix (Fin n') (Fin m') ℝ :=
  let Q := matrixQ Ωd A B
  Matrix.of fun j l ↦
    if 0 < ∑ r, A' r l * Q r l ^ 2 then b' l * (A' j l * Q j l ^ 2) / ∑ r, A' r l * Q r l ^ 2
    else 0
theorem blockUpdateB'_def : blockUpdateB' Ωd b' A B A' =
    Matrix.of fun j l ↦ if 0 < ∑ r, A' r l * matrixQ Ωd A B r l ^ 2 then
      b' l * (A' j l * matrixQ Ωd A B j l ^ 2) / ∑ r, A' r l * matrixQ Ωd A B r l ^ 2
    else 0 := by rfl
@[grind =] theorem blockUpdateB'_apply (j : Fin n') (l : Fin m') :
    blockUpdateB' Ωd b' A B A' j l = if 0 < ∑ r, A' r l * matrixQ Ωd A B r l ^ 2 then
      b' l * (A' j l * matrixQ Ωd A B j l ^ 2) / ∑ r, A' r l * matrixQ Ωd A B r l ^ 2
    else 0 := by rfl
end Sec4Defs

private lemma discreteCCOTObjective_eq_sum_P {n m n' m' : ℕ}
    (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ) {A B : Matrix (Fin n) (Fin m) ℝ}
    {A' B' : Matrix (Fin n') (Fin m') ℝ} (hAB : ∀ i k, 0 ≤ A i k * B i k) :
    discreteCCOTObjective Ωd A B A' B' =
      ∑ i, ∑ k, Real.sqrt (A i k * B i k) * matrixP Ωd A' B' i k := by
  simp only [discreteCCOTObjective_def, matrixP_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ by rw [Real.sqrt_mul (hAB i k)]; ring

private lemma discreteCCOTObjective_eq_sum_Q {n m n' m' : ℕ}
    (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ) {A B : Matrix (Fin n) (Fin m) ℝ}
    {A' B' : Matrix (Fin n') (Fin m') ℝ} (hAB : ∀ i k, 0 ≤ A i k * B i k) :
    discreteCCOTObjective Ωd A B A' B' =
      ∑ j, ∑ l, Real.sqrt (A' j l * B' j l) * matrixQ Ωd A B j l := by
  simp only [discreteCCOTObjective_def, matrixQ_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [Real.sqrt_mul (hAB i k)]; ring

private lemma row_cauchy_schwarz_identity {q : ℕ} {α : ℝ} (hα : 0 ≤ α) {u d p : Fin q → ℝ}
    (hu : ∀ v, 0 ≤ u v) (hd : ∀ v, 0 ≤ d v) (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, u v ≤ α) :
    let S := ∑ v, d v * p v ^ 2
    let e : Fin q → ℝ := fun v ↦ if 0 < S then α * (d v * p v ^ 2) / S else 0
    (∑ v, Real.sqrt (u v * d v) * p v) ≤ ∑ v, Real.sqrt (e v * d v) * p v ∧
      (0 < α → 0 < S → (∑ v, Real.sqrt (e v * d v) * p v) ≤ ∑ v, Real.sqrt (u v * d v) * p v →
        u = e) := by
  intro S e; have hS : 0 ≤ S := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hd v) (sq_nonneg _)
  rcases hS.eq_or_lt with hS0 | hSpos
  · have hL0 : ∀ w : Fin q → ℝ, ∑ v, Real.sqrt (w v * d v) * p v = 0 := fun w ↦
      Finset.sum_eq_zero fun v _ ↦ by
        rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
          mul_nonneg (hd r) (sq_nonneg _)).1 hS0.symm v (Finset.mem_univ v)) with h0 | h0 <;>
          [simp [h0]; simp [sq_eq_zero_iff.1 h0]]
    exact ⟨by simp [hL0], fun _ hpos _ ↦ absurd hpos (by linarith)⟩
  · have he_sum : ∑ v, Real.sqrt (e v * d v) * p v = Real.sqrt (α * S) := by
      have ht : ∀ v, Real.sqrt (e v * d v) * p v = Real.sqrt (α / S) * (d v * p v ^ 2) := fun v ↦ by
        rw [show e v * d v = (α / S) * (d v * p v) ^ 2 by dsimp [e]; simp [hSpos]; ring,
          Real.sqrt_mul (div_nonneg hα hSpos.le), Real.sqrt_sq (mul_nonneg (hd v) (hp v))]; ring
      simp_rw [ht, ← Finset.mul_sum]
      rw [show α * S = (α / S) * S ^ 2 by field_simp [hSpos.ne'],
        Real.sqrt_mul (div_nonneg hα hSpos.le), Real.sqrt_sq hSpos.le]
    rcases hα.eq_or_lt with rfl | hαpos
    · simp [(Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hu r).1
        (le_antisymm hsum (Finset.sum_nonneg fun r _ ↦ hu r)), he_sum]
    · have hid : (S / α) * (α - ∑ v, u v) +
          ∑ v, (Real.sqrt (S / α) * Real.sqrt (u v) - Real.sqrt (d v) * p v) ^ 2 =
          2 * Real.sqrt (S / α) * (Real.sqrt (α * S) - ∑ v, Real.sqrt (u v * d v) * p v) := by
        have hsq : ∀ v, (Real.sqrt (S / α) * Real.sqrt (u v) - Real.sqrt (d v) * p v) ^ 2 =
            (S / α) * u v - 2 * Real.sqrt (S / α) * (Real.sqrt (u v * d v) * p v) +
              d v * p v ^ 2 := fun v ↦ by
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hSpos.le hαpos.le),
            Real.sq_sqrt (hu v), Real.sq_sqrt (hd v), Real.sqrt_mul (hu v)]; ring
        have hrt : Real.sqrt (S / α) * Real.sqrt (α * S) = S := by
          rw [← Real.sqrt_mul (div_nonneg hSpos.le hαpos.le),
            show (S / α) * (α * S) = S ^ 2 by field_simp [hαpos.ne'], Real.sqrt_sq hSpos.le]
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change (S / α) * (α - ∑ v, u v) + _ = _
        linear_combination (div_mul_cancel₀ S hαpos.ne') - 2 * hrt
      have h0 : 0 ≤ (S / α) * (α - ∑ v, u v) :=
        mul_nonneg (div_nonneg hSpos.le hαpos.le) (sub_nonneg.2 hsum)
      have hpos : 0 < 2 * Real.sqrt (S / α) := by positivity
      have hnn : 0 ≤ 2 * Real.sqrt (S / α) *
          (Real.sqrt (α * S) - ∑ v, Real.sqrt (u v * d v) * p v) :=
        hid ▸ add_nonneg h0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      refine ⟨by rw [he_sum]; nlinarith, fun _ _ hge ↦ funext fun v ↦ ?_⟩
      rw [he_sum] at hge
      have hz := ((add_eq_zero_iff_of_nonneg h0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).1
        (hid ▸ by nlinarith : (S / α) * (α - ∑ r, u r) +
          ∑ r, (Real.sqrt (S / α) * Real.sqrt (u r) - Real.sqrt (d r) * p r) ^ 2 = 0)).2
      have hsq_eq := congrArg (· ^ 2) (sub_eq_zero.1 (sq_eq_zero_iff.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).1 hz v (Finset.mem_univ v))))
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hSpos.le hαpos.le), Real.sq_sqrt (hu v),
        Real.sq_sqrt (hd v)] at hsq_eq
      dsimp only [e]; simp only [hSpos, ↓reduceIte]
      have h1 : S ≠ 0 := hSpos.ne'; have h2 : α ≠ 0 := hαpos.ne'
      field_simp [h1, h2] at hsq_eq ⊢; linarith

/-- Row-wise Cauchy–Schwarz claim for `blockUpdateA`. -/
theorem row_sum_sqrt_mul_le_blockUpdateA {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) {A B : Matrix (Fin n) (Fin m) ℝ}
    {A' B' : Matrix (Fin n') (Fin m') ℝ} (hA : ∀ i k, 0 ≤ A i k) (hB : ∀ i k, 0 ≤ B i k)
    (hsum : ∀ i, ∑ k, A i k ≤ a i) (i : Fin n) :
    ∑ k, Real.sqrt (A i k * B i k) * matrixP Ωd A' B' i k ≤
      ∑ k, Real.sqrt (blockUpdateA Ωd a B A' B' i k * B i k) * matrixP Ωd A' B' i k :=
  (row_cauchy_schwarz_identity (ha i) (hA i) (hB i) (fun k ↦ by
    rw [matrixP_apply]; exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hΩd i j k l) (Real.sqrt_nonneg _)) (hsum i)).1

private lemma blockUpdateA_unique_aux {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (hB : B ∈ blockSetB Ωd b)
    (hS : ∀ i, (0 < ∑ k, B i k * matrixP Ωd A' B' i k ^ 2) ↔ (∑ k, ∑ j, ∑ l, Ωd i j k l ≠ 0)) :
    let E := blockUpdateA Ωd a B A' B'
    E ∈ blockSetA Ωd a ∧
      (∀ C ∈ blockSetA Ωd a,
        discreteCCOTObjective Ωd C B A' B' ≤ discreteCCOTObjective Ωd E B A' B') ∧
      (∀ C ∈ blockSetA Ωd a,
        discreteCCOTObjective Ωd E B A' B' ≤ discreteCCOTObjective Ωd C B A' B' → C = E) := by
  intro E; set P := matrixP Ωd A' B'
  have hP_nn : ∀ i k, 0 ≤ P i k := fun i k ↦ by
    change 0 ≤ ∑ j, ∑ l, Ωd i j k l * Real.sqrt (A' j l * B' j l)
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hΩd i j k l) (Real.sqrt_nonneg _)
  have hE_mem : E ∈ blockSetA Ωd a := ⟨fun i k ↦ by
      dsimp [E]; rw [blockUpdateA_apply]; split_ifs with h1
      · exact div_nonneg (mul_nonneg (ha i).le (mul_nonneg (hB.1 i k) (sq_nonneg _))) h1.le
      · exact le_rfl,
    fun i k h0 ↦ by dsimp [E]; rw [blockUpdateA_apply, hB.2.1 i k h0]; simp,
    fun i ↦ by
      dsimp [E]; simp_rw [blockUpdateA_apply]; by_cases hrow : ∑ k, ∑ j, ∑ l, Ωd i j k l = 0
      · have hS0 : ¬ 0 < ∑ r, B i r * matrixP Ωd A' B' i r ^ 2 := fun h ↦ (hS i).1 h hrow
        simp only [hrow, ↓reduceIte, hS0, Finset.sum_const_zero]
      · have hSpos := (hS i).2 hrow
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hrow),
          Finset.sum_congr rfl fun x _ ↦ ite_eq_left_iff.2 (fun h ↦ absurd hSpos h),
          ← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ (a i) hSpos.ne']⟩
  have hrow : ∀ i (C : Matrix (Fin n) (Fin m) ℝ), C ∈ blockSetA Ωd a →
      (∑ k, Real.sqrt (C i k * B i k) * P i k ≤ ∑ k, Real.sqrt (E i k * B i k) * P i k) ∧
      ((∑ k, Real.sqrt (E i k * B i k) * P i k ≤ ∑ k, Real.sqrt (C i k * B i k) * P i k) →
        ∀ k, C i k = E i k) := fun i C hC ↦ by
    have hcs := row_cauchy_schwarz_identity (ha i).le (hC.1 i) (hB.1 i) (hP_nn i) (by
      rw [hC.2.2 i]; split_ifs <;> [exact (ha i).le; exact le_rfl])
    dsimp only at hcs
    rw [show (fun k ↦ if 0 < ∑ r, B i r * P i r ^ 2 then
      a i * (B i k * P i k ^ 2) / ∑ r, B i r * P i r ^ 2 else 0) = fun k ↦ E i k from
      funext fun k ↦ (blockUpdateA_apply ..).symm] at hcs
    refine ⟨hcs.1, fun hge k ↦ ?_⟩
    by_cases h0 : ∑ r, ∑ j, ∑ l, Ωd i j r l = 0
    · have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ Finset.sum_nonneg fun j _ ↦
        Finset.sum_nonneg fun l _ ↦ hΩd i j r l).1 h0 k (Finset.mem_univ k)
      rw [hC.2.1 i k hk0, hE_mem.2.1 i k hk0]
    · exact congrFun (hcs.2 (ha i) ((hS i).2 h0) hge) k
  refine ⟨hE_mem, fun C hC ↦ ?_, fun C hC hge ↦ ?_⟩
  · rw [discreteCCOTObjective_eq_sum_P Ωd (fun i k ↦ mul_nonneg (hC.1 i k) (hB.1 i k)),
      discreteCCOTObjective_eq_sum_P Ωd (fun i k ↦ mul_nonneg (hE_mem.1 i k) (hB.1 i k))]
    exact Finset.sum_le_sum fun i _ ↦ (hrow i C hC).1
  · rw [discreteCCOTObjective_eq_sum_P Ωd (fun i k ↦ mul_nonneg (hC.1 i k) (hB.1 i k)),
      discreteCCOTObjective_eq_sum_P Ωd (fun i k ↦ mul_nonneg (hE_mem.1 i k) (hB.1 i k))] at hge
    have hle : ∀ i' ∈ Finset.univ, ∑ k', Real.sqrt (C i' k' * B i' k') * P i' k' ≤
        ∑ k', Real.sqrt (E i' k' * B i' k') * P i' k' := fun i' _ ↦ (hrow i' C hC).1
    ext i k; exact (hrow i C hC).2
      ((Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) hge) i
        (Finset.mem_univ i)).symm.le k

/-- Unique block maximizer and relative-interior preservation for `blockUpdateA`. -/
theorem blockUpdateA_unique_maximizer {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ} (hb : ∀ k, 0 < b k)
    {a' : Fin n' → ℝ} (ha' : ∀ j, 0 < a' j) {b' : Fin m' → ℝ} (hb' : ∀ l, 0 < b' l)
    {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (hrel : IsRelInteriorConstrainedTuple Ωd a b a' b' A B A' B') :
    let E := blockUpdateA Ωd a B A' B'
    IsRelInteriorConstrainedTuple Ωd a b a' b' E B A' B' ∧
      (∀ C ∈ blockSetA Ωd a,
        discreteCCOTObjective Ωd C B A' B' ≤ discreteCCOTObjective Ωd E B A' B') ∧
      (∀ C ∈ blockSetA Ωd a,
        discreteCCOTObjective Ωd E B A' B' ≤ discreteCCOTObjective Ωd C B A' B' → C = E) := by
  have hm := (isConstrainedDiscreteTuple_iff_mem_blockSets
    (fun i ↦ (ha i).le) (fun k ↦ (hb k).le) (fun j ↦ (ha' j).le) (fun l ↦ (hb' l).le)).1 hrel.1
  have hP : ∀ i k, 0 < ∑ j, ∑ l, Ωd i j k l → 0 < matrixP Ωd A' B' i k := fun i k hpos ↦ by
    by_contra hle
    have hP0 := le_antisymm (not_lt.1 (by simpa [matrixP_apply] using hle))
      (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
        mul_nonneg (hΩd i j k l) (Real.sqrt_nonneg _))
    refine hpos.ne' (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_)
    rcases (hΩd i j k l).eq_or_lt with h0 | hω
    · exact h0.symm
    · have hjl : 0 < ∑ i', ∑ k', Ωd i' j k' l := lt_of_lt_of_le hω <|
        (Finset.single_le_sum (fun k' _ ↦ hΩd i j k' l) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k' _ ↦ hΩd i' j k' l)
            (Finset.mem_univ i))
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ mul_nonneg (hΩd i j k l')
        (Real.sqrt_nonneg _)).1 ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
          Finset.sum_nonneg fun l' _ ↦ mul_nonneg (hΩd i j' k l') (Real.sqrt_nonneg _)).1
            hP0 j (Finset.mem_univ j)) l (Finset.mem_univ l)
      exact absurd h0 (mul_pos hω (Real.sqrt_pos.2 (mul_pos (hrel.2.2.2.1 j l hjl (ha' j))
        (hrel.2.2.2.2 j l hjl (hb' l))))).ne'
  have hS : ∀ i, (0 < ∑ k, B i k * matrixP Ωd A' B' i k ^ 2) ↔ (∑ k, ∑ j, ∑ l, Ωd i j k l ≠ 0) :=
    fun i ↦ ⟨fun hpos h0 ↦ hpos.ne' <| Finset.sum_eq_zero fun k _ ↦ by
        simp [hm.2.1.2.1 i k ((Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ Finset.sum_nonneg
          fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hΩd i j k' l).1 h0 k (Finset.mem_univ k))],
      fun hne ↦ by
        obtain ⟨k, hk⟩ : ∃ k, 0 < ∑ j, ∑ l, Ωd i j k l := by
          by_contra hnot; push Not at hnot
          exact hne (le_antisymm (Finset.sum_nonpos (s := Finset.univ) fun k _ ↦ hnot k)
            (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
              Finset.sum_nonneg fun l _ ↦ hΩd i j k l))
        exact lt_of_lt_of_le (mul_pos (hrel.2.2.1 i k hk (hb k)) (sq_pos_of_pos (hP i k hk)))
          (Finset.single_le_sum (fun r _ ↦ mul_nonneg (hm.2.1.1 i r) (sq_nonneg _))
            (Finset.mem_univ k))⟩
  have hu := blockUpdateA_unique_aux hΩd ha hm.2.1 hS
  refine ⟨⟨(isConstrainedDiscreteTuple_iff_mem_blockSets (fun i ↦ (ha i).le) (fun k ↦ (hb k).le)
      (fun j ↦ (ha' j).le) (fun l ↦ (hb' l).le)).2 ⟨hu.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩,
    fun i k hk _ ↦ ?_, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2⟩, hu.2.1, hu.2.2⟩
  have hSpos := (hS i).2 (lt_of_lt_of_le hk (Finset.single_le_sum (fun r _ ↦
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hΩd i j r l) (Finset.mem_univ k))).ne'
  rw [blockUpdateA_apply]; simp only [hSpos, ↓reduceIte]
  exact div_pos (mul_pos (ha i) (mul_pos (hrel.2.2.1 i k hk (hb k)) (sq_pos_of_pos (hP i k hk))))
    hSpos

private lemma transposed_relInterior {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ}
    {a : Fin n → ℝ} {b : Fin m → ℝ} {a' : Fin n' → ℝ} {b' : Fin m' → ℝ}
    {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (h : IsRelInteriorConstrainedTuple Ωd a b a' b' A B A' B') :
    IsRelInteriorConstrainedTuple (fun k j i l ↦ Ωd i j k l) b a a' b' Bᵀ Aᵀ A' B' := by
  rcases h with ⟨⟨hAB, hAB', h0AB, h0AB', hsA, hsB, hsA', hsB'⟩, hAp, hBp, hA'p, hB'p⟩
  have h3 : ∀ j l, (∑ k, ∑ i, Ωd i j k l) = ∑ i, ∑ k, Ωd i j k l := fun _ _ ↦ Finset.sum_comm
  refine ⟨⟨hAB.transpose_swap, hAB', fun k i h0 ↦ (h0AB i k h0).symm,
      fun j l h0 ↦ h0AB' j l (h3 j l ▸ h0), hsB, hsA,
      fun j ↦ by simpa only [h3] using hsA' j, fun l ↦ by simpa only [h3] using hsB' l⟩,
    fun k i ↦ hBp i k, fun k i ↦ hAp i k,
    fun j l hjl ↦ hA'p j l (h3 j l ▸ hjl), fun j l hjl ↦ hB'p j l (h3 j l ▸ hjl)⟩

private lemma swapped_sides_relInterior {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ}
    {a : Fin n → ℝ} {b : Fin m → ℝ} {a' : Fin n' → ℝ} {b' : Fin m' → ℝ}
    {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (h : IsRelInteriorConstrainedTuple Ωd a b a' b' A B A' B') :
    IsRelInteriorConstrainedTuple (fun j i l k ↦ Ωd i j k l) a' b' a b A' B' A B := by
  rcases h with ⟨⟨hAB, hAB', h0AB, h0AB', hsA, hsB, hsA', hsB'⟩, hAp, hBp, hA'p, hB'p⟩
  have h2 : ∀ i k, (∑ l, ∑ j, Ωd i j k l) = ∑ j, ∑ l, Ωd i j k l := fun _ _ ↦ Finset.sum_comm
  refine ⟨⟨hAB', hAB, h0AB', fun i k h0 ↦ h0AB i k (h2 i k ▸ h0), hsA', hsB',
      fun i ↦ by simpa only [h2] using hsA i, fun k ↦ by simpa only [h2] using hsB k⟩,
    hA'p, hB'p, fun i k hpos ↦ hAp i k (h2 i k ▸ hpos), fun i k hpos ↦ hBp i k (h2 i k ▸ hpos)⟩

private lemma objective_transpose_left {n m n' m' : ℕ}
    (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ) (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) :
    discreteCCOTObjective (fun k j i l ↦ Ωd i j k l) Bᵀ Aᵀ A' B' =
      discreteCCOTObjective Ωd A B A' B' := by
  simp only [discreteCCOTObjective_def, Matrix.transpose_apply]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm (B i k)]

private lemma objective_swap_sides {n m n' m' : ℕ}
    (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ) (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) :
    discreteCCOTObjective (fun j i l k ↦ Ωd i j k l) A' B' A B =
      discreteCCOTObjective Ωd A B A' B' := by
  simp only [discreteCCOTObjective_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm (A' j l * _)]

/-- Unique block maximizer and relative-interior preservation for `blockUpdateB`. -/
theorem blockUpdateB_unique_maximizer {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ} (hb : ∀ k, 0 < b k)
    {a' : Fin n' → ℝ} (ha' : ∀ j, 0 < a' j) {b' : Fin m' → ℝ} (hb' : ∀ l, 0 < b' l)
    {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (hrel : IsRelInteriorConstrainedTuple Ωd a b a' b' A B A' B') :
    let E := blockUpdateB Ωd b A A' B'
    IsRelInteriorConstrainedTuple Ωd a b a' b' A E A' B' ∧
      (∀ D ∈ blockSetB Ωd b,
        discreteCCOTObjective Ωd A D A' B' ≤ discreteCCOTObjective Ωd A E A' B') ∧
      (∀ D ∈ blockSetB Ωd b,
        discreteCCOTObjective Ωd A E A' B' ≤ discreteCCOTObjective Ωd A D A' B' → D = E) := by
  have hu := blockUpdateA_unique_maximizer (fun k j i l ↦ hΩd i j k l) hb ha ha' hb'
    (transposed_relInterior hrel)
  have hE : blockUpdateA (fun k j i l ↦ Ωd i j k l) b Aᵀ A' B' = (blockUpdateB Ωd b A A' B')ᵀ := by
    ext k i; simp [blockUpdateA_apply, blockUpdateB_apply, matrixP_apply]
  refine ⟨by simpa only [hE, Matrix.transpose_transpose] using transposed_relInterior hu.1,
    fun D hD ↦ ?_, fun D hD hge ↦ ?_⟩
  · have hle := hu.2.1 Dᵀ ⟨fun k i ↦ hD.1 i k, fun k i h0 ↦ hD.2.1 i k h0, hD.2.2⟩
    rwa [hE, objective_transpose_left, objective_transpose_left] at hle
  · exact Matrix.transpose_injective (hE ▸ hu.2.2 Dᵀ
      ⟨fun k i ↦ hD.1 i k, fun k i h0 ↦ hD.2.1 i k h0, hD.2.2⟩
      (by rwa [hE, objective_transpose_left, objective_transpose_left]))

/-- Unique block maximizer and relative-interior preservation for `blockUpdateA'`. -/
theorem blockUpdateA'_unique_maximizer {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ} (hb : ∀ k, 0 < b k)
    {a' : Fin n' → ℝ} (ha' : ∀ j, 0 < a' j) {b' : Fin m' → ℝ} (hb' : ∀ l, 0 < b' l)
    {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (hrel : IsRelInteriorConstrainedTuple Ωd a b a' b' A B A' B') :
    let E := blockUpdateA' Ωd a' A B B'
    IsRelInteriorConstrainedTuple Ωd a b a' b' A B E B' ∧
      (∀ C' ∈ blockSetA' Ωd a',
        discreteCCOTObjective Ωd A B C' B' ≤ discreteCCOTObjective Ωd A B E B') ∧
      (∀ C' ∈ blockSetA' Ωd a',
        discreteCCOTObjective Ωd A B E B' ≤ discreteCCOTObjective Ωd A B C' B' → C' = E) := by
  have hu := blockUpdateA_unique_maximizer (fun j i l k ↦ hΩd i j k l) ha' hb' ha hb
    (swapped_sides_relInterior hrel)
  have hE : blockUpdateA (fun j i l k ↦ Ωd i j k l) a' B' A B = blockUpdateA' Ωd a' A B B' := by
    ext j l; simp [blockUpdateA_apply, blockUpdateA'_apply, matrixP_apply, matrixQ_apply]
  rw [hE] at hu
  exact ⟨swapped_sides_relInterior hu.1,
    fun C' hC' ↦ by simpa only [objective_swap_sides] using hu.2.1 C' hC',
    fun C' hC' hge ↦ hu.2.2 C' hC' (by simpa only [objective_swap_sides] using hge)⟩

/-- Unique block maximizer and relative-interior preservation for `blockUpdateB'`. -/
theorem blockUpdateB'_unique_maximizer {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ} (hb : ∀ k, 0 < b k)
    {a' : Fin n' → ℝ} (ha' : ∀ j, 0 < a' j) {b' : Fin m' → ℝ} (hb' : ∀ l, 0 < b' l)
    {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (hrel : IsRelInteriorConstrainedTuple Ωd a b a' b' A B A' B') :
    let E := blockUpdateB' Ωd b' A B A'
    IsRelInteriorConstrainedTuple Ωd a b a' b' A B A' E ∧
      (∀ D' ∈ blockSetB' Ωd b',
        discreteCCOTObjective Ωd A B A' D' ≤ discreteCCOTObjective Ωd A B A' E) ∧
      (∀ D' ∈ blockSetB' Ωd b',
        discreteCCOTObjective Ωd A B A' E ≤ discreteCCOTObjective Ωd A B A' D' → D' = E) := by
  have hu := blockUpdateB_unique_maximizer (fun j i l k ↦ hΩd i j k l) ha' hb' ha hb
    (swapped_sides_relInterior hrel)
  have hE : blockUpdateB (fun j i l k ↦ Ωd i j k l) b' A' A B = blockUpdateB' Ωd b' A B A' := by
    ext j l; simp [blockUpdateB_apply, blockUpdateB'_apply, matrixP_apply, matrixQ_apply]
  rw [hE] at hu
  exact ⟨swapped_sides_relInterior hu.1,
    fun D' hD' ↦ by simpa only [objective_swap_sides] using hu.2.1 D' hD',
    fun D' hD' hge ↦ hu.2.2 D' hD' (by simpa only [objective_swap_sides] using hge)⟩

/-- Block carrier family for 4-block cyclic `BCA` on `(A, B, A', B')`. -/
abbrev CCOTBlockSpace (n m n' m' : ℕ) (j : Fin 4) : Type :=
  Matrix (Fin (if j.val < 2 then n else n')) (Fin (if j.val < 2 then m else m')) ℝ

/-- Packs `(A, B, A', B')` into `∀ j : Fin 4, CCOTBlockSpace n m n' m' j`. -/
def mkCCOTBlocks {n m n' m' : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j
  | 0 => A | 1 => B | 2 => A' | 3 => B'
@[simp, grind =] theorem mkCCOTBlocks_0 {n m n' m' : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) : mkCCOTBlocks A B A' B' 0 = A := by rfl
@[simp, grind =] theorem mkCCOTBlocks_1 {n m n' m' : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) : mkCCOTBlocks A B A' B' 1 = B := by rfl
@[simp, grind =] theorem mkCCOTBlocks_2 {n m n' m' : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) : mkCCOTBlocks A B A' B' 2 = A' := by rfl
@[simp, grind =] theorem mkCCOTBlocks_3 {n m n' m' : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) : mkCCOTBlocks A B A' B' 3 = B' := by rfl

/-- Discrete `CCOT` objective viewed on `∀ j : Fin 4, CCOTBlockSpace n m n' m' j`. -/
def ccotBlockObjective {n m n' m' : ℕ} (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
    (z : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j) : ℝ :=
  discreteCCOTObjective Ωd (z 0) (z 1) (z 2) (z 3)
@[simp, grind =] theorem ccotBlockObjective_mk {n m n' m' : ℕ}
    (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ) (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) :
    ccotBlockObjective Ωd (mkCCOTBlocks A B A' B') = discreteCCOTObjective Ωd A B A' B' := by rfl

/-- Constrained polytope family `C : ∀ j : Fin 4, Set (CCOTBlockSpace n m n' m' j)` for `Γ̄_d`. -/
def ccotBlockConstraint {n m n' m' : ℕ} (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (a' : Fin n' → ℝ) (b' : Fin m' → ℝ) :
    ∀ j : Fin 4, Set (CCOTBlockSpace n m n' m' j)
  | 0 => blockSetA Ωd a | 1 => blockSetB Ωd b | 2 => blockSetA' Ωd a' | 3 => blockSetB' Ωd b'

section BlockConstraintSimp
variable {n m n' m' : ℕ} (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
  (a : Fin n → ℝ) (b : Fin m → ℝ) (a' : Fin n' → ℝ) (b' : Fin m' → ℝ)
@[simp, grind =] theorem ccotBlockConstraint_0 :
    ccotBlockConstraint Ωd a b a' b' 0 = blockSetA Ωd a := by rfl
@[simp, grind =] theorem ccotBlockConstraint_1 :
    ccotBlockConstraint Ωd a b a' b' 1 = blockSetB Ωd b := by rfl
@[simp, grind =] theorem ccotBlockConstraint_2 :
    ccotBlockConstraint Ωd a b a' b' 2 = blockSetA' Ωd a' := by rfl
@[simp, grind =] theorem ccotBlockConstraint_3 :
    ccotBlockConstraint Ωd a b a' b' 3 = blockSetB' Ωd b' := by rfl
/-- Relative-interior invariant set in `∀ j : Fin 4, CCOTBlockSpace n m n' m' j`. -/
def ccotRelInteriorSet : Set (∀ j : Fin 4, CCOTBlockSpace n m n' m' j) :=
  {z | IsRelInteriorConstrainedTuple Ωd a b a' b' (z 0) (z 1) (z 2) (z 3)}
@[simp, grind =] theorem mem_ccotRelInteriorSet_iff {Ωd a b a' b'}
    {z : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j} : z ∈ ccotRelInteriorSet Ωd a b a' b' ↔
    IsRelInteriorConstrainedTuple Ωd a b a' b' (z 0) (z 1) (z 2) (z 3) := by rfl
/-- Closed-form single-block update map on `∀ j : Fin 4, CCOTBlockSpace n m n' m' j`. -/
def ccotBlockUpdate :
    (j : Fin 4) → (∀ i : Fin 4, CCOTBlockSpace n m n' m' i) → CCOTBlockSpace n m n' m' j
  | 0, z => blockUpdateA Ωd a (z 1) (z 2) (z 3) | 1, z => blockUpdateB Ωd b (z 0) (z 2) (z 3)
  | 2, z => blockUpdateA' Ωd a' (z 0) (z 1) (z 3) | 3, z => blockUpdateB' Ωd b' (z 0) (z 1) (z 2)
/-- Deterministic cyclic `BCA` outer iterate sequence for discrete `CCOT`. -/
def ccotBCASeq (z₀ : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j) :
    ℕ → ∀ j : Fin 4, CCOTBlockSpace n m n' m' j :=
  Optimization.cyclicBCASeq (ccotBlockUpdate Ωd a b a' b') z₀
/-- Deterministic within-cycle `BCA` stage trajectory for discrete `CCOT`. -/
def ccotBCAStage (z₀ : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j) :
    ℕ → Fin 5 → ∀ j : Fin 4, CCOTBlockSpace n m n' m' j :=
  Optimization.cyclicBCAStage (ccotBlockUpdate Ωd a b a' b') z₀
end BlockConstraintSimp

private lemma ccotBlockSpace_eq_eta {n m n' m' : ℕ} (z : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j) :
    z = mkCCOTBlocks (z 0) (z 1) (z 2) (z 3) := by ext j; fin_cases j <;> rfl

private lemma eq_mkCCOTBlocks {n m n' m' : ℕ} {z : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j}
    {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (h0 : z 0 = A) (h1 : z 1 = B) (h2 : z 2 = A') (h3 : z 3 = B') :
    z = mkCCOTBlocks A B A' B' := by rw [ccotBlockSpace_eq_eta z, h0, h1, h2, h3]

private lemma update_mkCCOT_0 {n m n' m' : ℕ} (A B A0 : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) :
    Function.update (mkCCOTBlocks A B A' B') 0 A0 = mkCCOTBlocks A0 B A' B' :=
  funext fun r ↦ match r with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

private lemma update_mkCCOT_1 {n m n' m' : ℕ} (A B B0 : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) :
    Function.update (mkCCOTBlocks A B A' B') 1 B0 = mkCCOTBlocks A B0 A' B' :=
  funext fun r ↦ match r with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

private lemma update_mkCCOT_2 {n m n' m' : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' A'0 : Matrix (Fin n') (Fin m') ℝ) :
    Function.update (mkCCOTBlocks A B A' B') 2 A'0 = mkCCOTBlocks A B A'0 B' :=
  funext fun r ↦ match r with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

private lemma update_mkCCOT_3 {n m n' m' : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' B'0 : Matrix (Fin n') (Fin m') ℝ) :
    Function.update (mkCCOTBlocks A B A' B') 3 B'0 = mkCCOTBlocks A B A' B'0 :=
  funext fun r ↦ match r with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

private lemma isCompact_ccotBlockConstraint {n m n' m' : ℕ}
    (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (a' : Fin n' → ℝ) (b' : Fin m' → ℝ) (j : Fin 4) :
    IsCompact (ccotBlockConstraint Ωd a b a' b' j) := by
  fin_cases j <;> [exact isCompact_blockSetA _ _; exact isCompact_blockSetB _ _;
    exact isCompact_blockSetA' _ _; exact isCompact_blockSetB' _ _]

private lemma continuousOn_ccotBlockObjective {n m n' m' : ℕ}
    (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
    (C : ∀ j : Fin 4, Set (CCOTBlockSpace n m n' m' j)) :
    ContinuousOn (ccotBlockObjective Ωd) (Set.pi Set.univ C) :=
  Continuous.continuousOn (by
    change Continuous fun z : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j ↦
      ∑ i, ∑ j, ∑ k, ∑ l, Ωd i j k l * Real.sqrt (z 0 i k * z 1 i k * (z 2 j l * z 3 j l))
    fun_prop)

private local instance instFirstCountableCCOTBlockSpace (n m n' m' : ℕ) (j : Fin 4) :
    FirstCountableTopology (CCOTBlockSpace n m n' m' j) := by
  fin_cases j <;> exact inferInstanceAs (FirstCountableTopology (Fin _ → Fin _ → ℝ))

private lemma hasUnique_mkCCOT_of_slice {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} {a : Fin n → ℝ} {b : Fin m → ℝ}
    {a' : Fin n' → ℝ} {b' : Fin m' → ℝ} (z : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j)
    (j : Fin 4) {u : CCOTBlockSpace n m n' m' j} {φ : CCOTBlockSpace n m n' m' j → ℝ}
    (hu : u ∈ ccotBlockConstraint Ωd a b a' b' j)
    (hupd : ∀ w, ccotBlockObjective Ωd (Function.update z j w) = φ w)
    (hmax : ∀ w ∈ ccotBlockConstraint Ωd a b a' b' j, φ w ≤ φ u)
    (huniq : ∀ w ∈ ccotBlockConstraint Ωd a b a' b' j, φ u ≤ φ w → w = u) :
    Optimization.HasUniqueBlockMaximizerAt (ccotBlockObjective Ωd)
      (ccotBlockConstraint Ωd a b a' b') j z :=
  Optimization.hasUniqueBlockMaximizerAt_iff.2 ⟨u, hu,
    fun w hw ↦ by rw [hupd, hupd]; exact hmax w hw,
    fun w hw hge ↦ huniq w hw (by rwa [← hupd, ← hupd])⟩

private lemma ccotUpdate_block_spec {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ} (hb : ∀ k, 0 < b k)
    {a' : Fin n' → ℝ} (ha' : ∀ j, 0 < a' j) {b' : Fin m' → ℝ} (hb' : ∀ l, 0 < b' l)
    {z : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j}
    (hz : z ∈ ccotRelInteriorSet Ωd a b a' b') (j : Fin 4) :
    Function.update z j (ccotBlockUpdate Ωd a b a' b' j z) ∈ ccotRelInteriorSet Ωd a b a' b' ∧
      Optimization.HasUniqueBlockMaximizerAt (ccotBlockObjective Ωd)
        (ccotBlockConstraint Ωd a b a' b') j z ∧
      Optimization.IsBlockMaximizer (ccotBlockObjective Ωd) (ccotBlockConstraint Ωd a b a' b') j
        (Function.update z j (ccotBlockUpdate Ωd a b a' b' j z)) := by
  have hm := fun {A B A' B'} (h : IsConstrainedDiscreteTuple Ωd a b a' b' A B A' B') ↦
    (isConstrainedDiscreteTuple_iff_mem_blockSets (fun i ↦ (ha i).le) (fun k ↦ (hb k).le)
      (fun j ↦ (ha' j).le) (fun l ↦ (hb' l).le)).1 h
  have hmk : ∀ {j : Fin 4} {u : CCOTBlockSpace n m n' m' j} {φ : CCOTBlockSpace n m n' m' j → ℝ},
      Function.update z j u ∈ ccotRelInteriorSet Ωd a b a' b' →
      u ∈ ccotBlockConstraint Ωd a b a' b' j →
      (∀ w, ccotBlockObjective Ωd (Function.update z j w) = φ w) →
      (∀ y ∈ ccotBlockConstraint Ωd a b a' b' j, φ y ≤ φ u) →
      (∀ y ∈ ccotBlockConstraint Ωd a b a' b' j, φ u ≤ φ y → y = u) →
      Function.update z j u ∈ ccotRelInteriorSet Ωd a b a' b' ∧
        Optimization.HasUniqueBlockMaximizerAt (ccotBlockObjective Ωd)
          (ccotBlockConstraint Ωd a b a' b') j z ∧
        Optimization.IsBlockMaximizer (ccotBlockObjective Ωd) (ccotBlockConstraint Ωd a b a' b') j
          (Function.update z j u) := fun hr hu hupd hmax huniq ↦
    ⟨hr, hasUnique_mkCCOT_of_slice z _ hu hupd hmax huniq, Optimization.isBlockMaximizer_iff.2
      ⟨by simpa using hu, fun y hy ↦ by rw [Function.update_idem, hupd, hupd]; exact hmax y hy⟩⟩
  match j with
  | 0 =>
    have hu := blockUpdateA_unique_maximizer hΩd ha hb ha' hb' hz
    have hupd := fun w ↦ (congrArg (Function.update · 0 w) (ccotBlockSpace_eq_eta z)).trans
      (update_mkCCOT_0 _ _ w _ _)
    exact hmk ((hupd _).symm ▸ hu.1) (hm hu.1.1).1 (fun w ↦ by rw [hupd, ccotBlockObjective_mk])
      hu.2.1 hu.2.2
  | 1 =>
    have hu := blockUpdateB_unique_maximizer hΩd ha hb ha' hb' hz
    have hupd := fun w ↦ (congrArg (Function.update · 1 w) (ccotBlockSpace_eq_eta z)).trans
      (update_mkCCOT_1 _ _ w _ _)
    exact hmk ((hupd _).symm ▸ hu.1) (hm hu.1.1).2.1 (fun w ↦ by rw [hupd, ccotBlockObjective_mk])
      hu.2.1 hu.2.2
  | 2 =>
    have hu := blockUpdateA'_unique_maximizer hΩd ha hb ha' hb' hz
    have hupd := fun w ↦ (congrArg (Function.update · 2 w) (ccotBlockSpace_eq_eta z)).trans
      (update_mkCCOT_2 _ _ _ _ w)
    exact hmk ((hupd _).symm ▸ hu.1) (hm hu.1.1).2.2.1
      (fun w ↦ by rw [hupd, ccotBlockObjective_mk]) hu.2.1 hu.2.2
  | 3 =>
    have hu := blockUpdateB'_unique_maximizer hΩd ha hb ha' hb' hz
    have hupd := fun w ↦ (congrArg (Function.update · 3 w) (ccotBlockSpace_eq_eta z)).trans
      (update_mkCCOT_3 _ _ _ _ w)
    exact hmk ((hupd _).symm ▸ hu.1) (hm hu.1.1).2.2.2
      (fun w ↦ by rw [hupd, ccotBlockObjective_mk]) hu.2.1 hu.2.2

/-- Unique block maximizers at every relative-interior tuple on all four blocks `Fin 4`. -/
theorem hasUniqueBlockMaximizerAt_ccotBlockObjective {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ} (hb : ∀ k, 0 < b k)
    {a' : Fin n' → ℝ} (ha' : ∀ j, 0 < a' j) {b' : Fin m' → ℝ} (hb' : ∀ l, 0 < b' l)
    {z : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j}
    (hz : z ∈ ccotRelInteriorSet Ωd a b a' b') (j : Fin 4) :
    Optimization.HasUniqueBlockMaximizerAt (ccotBlockObjective Ωd)
      (ccotBlockConstraint Ωd a b a' b') j z :=
  (ccotUpdate_block_spec hΩd ha hb ha' hb' hz j).2.1

private lemma isCyclicBCASeq_ccotBCASeq {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ} (hb : ∀ k, 0 < b k)
    {a' : Fin n' → ℝ} (ha' : ∀ j, 0 < a' j) {b' : Fin m' → ℝ} (hb' : ∀ l, 0 < b' l)
    {z₀ : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j}
    (hz₀ : z₀ ∈ ccotRelInteriorSet Ωd a b a' b') :
    Optimization.IsCyclicBCASeq (ccotBlockObjective Ωd) (ccotBlockConstraint Ωd a b a' b')
      (ccotBCASeq Ωd a b a' b' z₀) (ccotBCAStage Ωd a b a' b' z₀) :=
  Optimization.isCyclicBCASeq_cyclicBCASeq (fun z hz j _ ↦ by
    have hm := (isConstrainedDiscreteTuple_iff_mem_blockSets
      (fun i ↦ (ha i).le) (fun k ↦ (hb k).le) (fun j ↦ (ha' j).le)
      (fun l ↦ (hb' l).le)).1 hz.1
    fin_cases j <;> [exact hm.1; exact hm.2.1; exact hm.2.2.1; exact hm.2.2.2]) hz₀
    (fun _ hz j ↦ (ccotUpdate_block_spec hΩd ha hb ha' hb' hz j).1)
    (fun _ hz j ↦ (ccotUpdate_block_spec hΩd ha hb ha' hb' hz j).2.2)

private lemma row_cauchy_schwarz_le_sqrt {q : ℕ} {α : ℝ} (hα : 0 ≤ α) {u d p : Fin q → ℝ}
    (hu : ∀ v, 0 ≤ u v) (hd : ∀ v, 0 ≤ d v) (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, u v ≤ α) :
    let S := ∑ v, d v * p v ^ 2
    let e : Fin q → ℝ := fun v ↦ if 0 < S then α * (d v * p v ^ 2) / S else 0
    (∑ v, Real.sqrt (u v * d v) * p v) ≤ Real.sqrt (α * S) ∧
      (∑ v, Real.sqrt (e v * d v) * p v) = Real.sqrt (α * S) := by
  intro S e
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hd v) (sq_nonneg _)
  have heq : ∑ v, Real.sqrt (e v * d v) * p v = Real.sqrt (α * S) := by
    rcases hS.eq_or_lt with hS0 | hSpos
    · rw [← hS0, mul_zero, Real.sqrt_zero]
      exact Finset.sum_eq_zero fun v _ ↦ by
        rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
          mul_nonneg (hd r) (sq_nonneg _)).1 hS0.symm v (Finset.mem_univ v)) with h0 | h0 <;>
          [simp [h0]; simp [sq_eq_zero_iff.1 h0]]
    · have ht : ∀ v, Real.sqrt (e v * d v) * p v = Real.sqrt (α / S) * (d v * p v ^ 2) :=
        fun v ↦ by
          rw [show e v * d v = (α / S) * (d v * p v) ^ 2 by dsimp [e]; simp [hSpos]; ring,
            Real.sqrt_mul (div_nonneg hα hSpos.le), Real.sqrt_sq (mul_nonneg (hd v) (hp v))]; ring
      simp_rw [ht, ← Finset.mul_sum]
      rw [show α * S = (α / S) * S ^ 2 by field_simp [hSpos.ne'],
        Real.sqrt_mul (div_nonneg hα hSpos.le), Real.sqrt_sq hSpos.le]
  exact ⟨(row_cauchy_schwarz_identity hα hu hd hp hsum).1.trans_eq heq, heq⟩

private def blockEnvA {n m n' m' : ℕ} (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ) (a : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A' B' : Matrix (Fin n') (Fin m') ℝ) : ℝ :=
  ∑ i, Real.sqrt (a i * ∑ k, B i k * matrixP Ωd A' B' i k ^ 2)

private def blockEnvB {n m n' m' : ℕ} (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ) (b : Fin m → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (A' B' : Matrix (Fin n') (Fin m') ℝ) : ℝ :=
  ∑ k, Real.sqrt (b k * ∑ i, A i k * matrixP Ωd A' B' i k ^ 2)

private def blockEnvA' {n m n' m' : ℕ} (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
    (a' : Fin n' → ℝ) (A B : Matrix (Fin n) (Fin m) ℝ) (B' : Matrix (Fin n') (Fin m') ℝ) : ℝ :=
  ∑ j, Real.sqrt (a' j * ∑ l, B' j l * matrixQ Ωd A B j l ^ 2)

private lemma blockEnvA_spec {n m n' m' : ℕ} {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ}
    (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ} (hB : ∀ i k, 0 ≤ B i k) :
    (∀ C ∈ blockSetA Ωd a, discreteCCOTObjective Ωd C B A' B' ≤ blockEnvA Ωd a B A' B') ∧
      discreteCCOTObjective Ωd (blockUpdateA Ωd a B A' B') B A' B' = blockEnvA Ωd a B A' B' := by
  have hP_nn : ∀ i k, 0 ≤ matrixP Ωd A' B' i k := fun i k ↦ by
    rw [matrixP_apply]; exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hΩd i j k l) (Real.sqrt_nonneg _)
  have hE_nn : ∀ i k, 0 ≤ blockUpdateA Ωd a B A' B' i k := fun i k ↦ by
    rw [blockUpdateA_apply]; split_ifs with h
    · exact div_nonneg (mul_nonneg (ha i) (mul_nonneg (hB i k) (sq_nonneg _))) h.le
    · exact le_rfl
  refine ⟨fun C hC ↦ ?_, ?_⟩
  · rw [discreteCCOTObjective_eq_sum_P Ωd (fun i k ↦ mul_nonneg (hC.1 i k) (hB i k))]
    exact Finset.sum_le_sum fun i _ ↦ (row_cauchy_schwarz_le_sqrt (ha i) (hC.1 i) (hB i) (hP_nn i)
      (by rw [hC.2.2 i]; split_ifs <;> [exact ha i; exact le_rfl])).1
  · rw [discreteCCOTObjective_eq_sum_P Ωd (fun i k ↦ mul_nonneg (hE_nn i k) (hB i k))]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simpa only [blockUpdateA_apply] using (row_cauchy_schwarz_le_sqrt (ha i) (fun _ ↦ le_rfl)
        (hB i) (hP_nn i) (by simpa using ha i)).2

private lemma blockEnvB_spec {n m n' m' : ℕ} {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ}
    (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l) {b : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k)
    {A : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ} (hA : ∀ i k, 0 ≤ A i k) :
    (∀ D ∈ blockSetB Ωd b, discreteCCOTObjective Ωd A D A' B' ≤ blockEnvB Ωd b A A' B') ∧
      discreteCCOTObjective Ωd A (blockUpdateB Ωd b A A' B') A' B' = blockEnvB Ωd b A A' B' := by
  have hs := blockEnvA_spec (fun k j i l ↦ hΩd i j k l) hb (B := Aᵀ) (A' := A') (B' := B')
    fun k i ↦ hA i k
  have hEnv : blockEnvA (fun k j i l ↦ Ωd i j k l) b Aᵀ A' B' = blockEnvB Ωd b A A' B' := rfl
  have hE : blockUpdateA (fun k j i l ↦ Ωd i j k l) b Aᵀ A' B' = (blockUpdateB Ωd b A A' B')ᵀ := by
    ext k i; simp [blockUpdateA_apply, blockUpdateB_apply, matrixP_apply]
  refine ⟨fun D hD ↦ ?_, by have heq := hs.2; rwa [hE, objective_transpose_left, hEnv] at heq⟩
  have hle := hs.1 Dᵀ ⟨fun k i ↦ hD.1 i k, fun k i h0 ↦ hD.2.1 i k h0, hD.2.2⟩
  rwa [objective_transpose_left, hEnv] at hle

private lemma blockEnvA'_spec {n m n' m' : ℕ} {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ}
    (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l) {a' : Fin n' → ℝ} (ha' : ∀ j, 0 ≤ a' j)
    {A B : Matrix (Fin n) (Fin m) ℝ} {B' : Matrix (Fin n') (Fin m') ℝ} (hB' : ∀ j l, 0 ≤ B' j l) :
    (∀ C' ∈ blockSetA' Ωd a', discreteCCOTObjective Ωd A B C' B' ≤ blockEnvA' Ωd a' A B B') ∧
      discreteCCOTObjective Ωd A B (blockUpdateA' Ωd a' A B B') B' = blockEnvA' Ωd a' A B B' := by
  have hs := blockEnvA_spec (fun j i l k ↦ hΩd i j k l) ha' (B := B') (A' := A) (B' := B) hB'
  have hEnv : blockEnvA (fun j i l k ↦ Ωd i j k l) a' B' A B = blockEnvA' Ωd a' A B B' := rfl
  have hE : blockUpdateA (fun j i l k ↦ Ωd i j k l) a' B' A B = blockUpdateA' Ωd a' A B B' := by
    ext j l; simp [blockUpdateA_apply, blockUpdateA'_apply, matrixP_apply, matrixQ_apply]
  refine ⟨fun C' hC' ↦ ?_, by have heq := hs.2; rwa [hE, objective_swap_sides, hEnv] at heq⟩
  have hle := hs.1 C' ⟨hC'.1, hC'.2.1, hC'.2.2⟩
  rwa [objective_swap_sides, hEnv] at hle

/-- Unconditional coordinatewise optimality for discrete `CCOT` cyclic `BCA` under arbitrary
nonnegative distortion tensor `0 ≤ Ωd` initialized in `ccotRelInteriorSet`, without requiring
`0 < Ωd` or `zStar ∈ ccotRelInteriorSet`:
(a) every cluster point `zStar` is unconditionally a block-`0` (`A`) and block-`3` (`B'`)
maximizer;
(b) any subsequential limit `zStar` along `φ` with `x (φ r + 1) → zStar` (and in particular any
full convergent limit `Tendsto x atTop (nhds zStar)`) is unconditionally a full 4-block
coordinatewise maximizer. -/
theorem ccotBCASeq_isCoordMaximizer_of_tendsto {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ} (hb : ∀ k, 0 < b k)
    {a' : Fin n' → ℝ} (ha' : ∀ j, 0 < a' j) {b' : Fin m' → ℝ} (hb' : ∀ l, 0 < b' l)
    {z₀ : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j}
    (hz₀ : z₀ ∈ ccotRelInteriorSet Ωd a b a' b') :
    let x := ccotBCASeq Ωd a b a' b' z₀
    let C := ccotBlockConstraint Ωd a b a' b'
    let F := ccotBlockObjective Ωd
    (∀ zStar, MapClusterPt zStar atTop x →
      Optimization.IsBlockMaximizer F C 0 zStar ∧ Optimization.IsBlockMaximizer F C 3 zStar) ∧
    (∀ zStar (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (x ∘ φ) atTop (nhds zStar) →
      Tendsto (fun r ↦ x (φ r + 1)) atTop (nhds zStar) →
      Optimization.IsCoordMaximizer F C zStar) ∧
    (∀ zStar, Tendsto x atTop (nhds zStar) → Optimization.IsCoordMaximizer F C zStar) := by
  intro x C F
  let stage := ccotBCAStage Ωd a b a' b' z₀
  have hBCA : Optimization.IsCyclicBCASeq F C x stage :=
    isCyclicBCASeq_ccotBCASeq hΩd ha hb ha' hb' hz₀
  have hC : ∀ j, IsCompact (C j) := isCompact_ccotBlockConstraint Ωd a b a' b'
  have hF : ContinuousOn F (Set.pi Set.univ C) := continuousOn_ccotBlockObjective Ωd C
  obtain ⟨fStar, hf_iter, hf_stage⟩ :=
    Optimization.exists_tendsto_objective_of_isCyclicBCASeq hC hF hBCA
  have hF_cont : Continuous F := by
    change Continuous fun z : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j ↦
      ∑ i, ∑ j, ∑ k, ∑ l, Ωd i j k l * Real.sqrt (z 0 i k * z 1 i k * (z 2 j l * z 3 j l))
    fun_prop
  have hs1 : ∀ r, stage r 1 =
      mkCCOTBlocks (blockUpdateA Ωd a (x r 1) (x r 2) (x r 3)) (x r 1) (x r 2) (x r 3) := fun r ↦ by
    have h1 : stage r 1 =
        Function.update (stage r 0) 0 (ccotBlockUpdate Ωd a b a' b' 0 (stage r 0)) :=
      Optimization.cyclicBCAStage_succ (ccotBlockUpdate Ωd a b a' b') z₀ r 0
    rw [h1, hBCA.stage_zero r, ccotBlockSpace_eq_eta (x r), update_mkCCOT_0]; rfl
  have hs1_0 : ∀ r, stage r 1 0 = x (r + 1) 0 := fun r ↦
    (hBCA.stage_last r ▸ (hBCA.stage_succ_eq_of_ne r 3 0 (by decide)).trans
      ((hBCA.stage_succ_eq_of_ne r 2 0 (by decide)).trans
        (hBCA.stage_succ_eq_of_ne r 1 0 (by decide)))).symm
  have hs2 : ∀ r, stage r 2 =
      mkCCOTBlocks (x (r + 1) 0) (blockUpdateB Ωd b (x (r + 1) 0) (x r 2) (x r 3))
        (x r 2) (x r 3) := fun r ↦ by
    have h2 : stage r 2 =
        Function.update (stage r 1) 1 (ccotBlockUpdate Ωd a b a' b' 1 (stage r 1)) :=
      Optimization.cyclicBCAStage_succ (ccotBlockUpdate Ωd a b a' b') z₀ r 1
    have h0' := hs1_0 r; have h2' : stage r 1 2 = x r 2 := by rw [hs1 r]; rfl
    have h3' : stage r 1 3 = x r 3 := by rw [hs1 r]; rfl
    rw [h2, ccotBlockSpace_eq_eta (stage r 1), update_mkCCOT_1]
    exact eq_mkCCOTBlocks h0' (by simp [ccotBlockUpdate, h0', h2', h3']) h2' h3'
  have hs3 : ∀ r, stage r 3 =
      mkCCOTBlocks (x (r + 1) 0) (x (r + 1) 1)
        (blockUpdateA' Ωd a' (x (r + 1) 0) (x (r + 1) 1) (x r 3)) (x r 3) := fun r ↦ by
    have h3 : stage r 3 =
        Function.update (stage r 2) 2 (ccotBlockUpdate Ωd a b a' b' 2 (stage r 2)) :=
      Optimization.cyclicBCAStage_succ (ccotBlockUpdate Ωd a b a' b') z₀ r 2
    have h0' : stage r 2 0 = x (r + 1) 0 := by rw [hs2 r]; rfl
    have h1' : stage r 2 1 = x (r + 1) 1 := (hBCA.stage_last r ▸
      (hBCA.stage_succ_eq_of_ne r 3 1 (by decide)).trans
        (hBCA.stage_succ_eq_of_ne r 2 1 (by decide))).symm
    have h3' : stage r 2 3 = x r 3 := by rw [hs2 r]; rfl
    rw [h3, ccotBlockSpace_eq_eta (stage r 2), update_mkCCOT_2]
    exact eq_mkCCOTBlocks h0' h1' (by simp [ccotBlockUpdate, h0', h1', h3']) h3'
  have hF1 : ∀ r, F (stage r 1) = blockEnvA Ωd a (x r 1) (x r 2) (x r 3) := fun r ↦ by
    rw [hs1 r]; exact (blockEnvA_spec hΩd (fun i ↦ (ha i).le)
      (hBCA.iter_mem_pi r 1 (Set.mem_univ 1)).1).2
  have hF2 : ∀ r, F (stage r 2) = blockEnvB Ωd b (x (r + 1) 0) (x r 2) (x r 3) := fun r ↦ by
    rw [hs2 r]; exact (blockEnvB_spec hΩd (fun k ↦ (hb k).le)
      (hBCA.iter_mem_pi (r + 1) 0 (Set.mem_univ 0)).1).2
  have hF3 : ∀ r, F (stage r 3) = blockEnvA' Ωd a' (x (r + 1) 0) (x (r + 1) 1) (x r 3) := fun r ↦ by
    rw [hs3 r]; exact (blockEnvA'_spec hΩd (fun j ↦ (ha' j).le)
      (hBCA.iter_mem_pi r 3 (Set.mem_univ 3)).1).2
  have hcontA : Continuous fun z : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j ↦
      blockEnvA Ωd a (z 1) (z 2) (z 3) := by simp only [blockEnvA, matrixP_apply]; fun_prop
  have hcontB : Continuous fun p : (∀ j : Fin 4, CCOTBlockSpace n m n' m' j) ×
      (∀ j : Fin 4, CCOTBlockSpace n m n' m' j) ↦ blockEnvB Ωd b (p.2 0) (p.1 2) (p.1 3) := by
    simp only [blockEnvB, matrixP_apply]; fun_prop
  have hcontA' : Continuous fun p : (∀ j : Fin 4, CCOTBlockSpace n m n' m' j) ×
      (∀ j : Fin 4, CCOTBlockSpace n m n' m' j) ↦ blockEnvA' Ωd a' (p.2 0) (p.2 1) (p.1 3) := by
    simp only [blockEnvA', matrixQ_apply]; fun_prop
  have hblock03 : ∀ zStar (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (nhds zStar) →
      zStar ∈ Set.pi Set.univ C ∧ fStar = F zStar ∧
        Optimization.IsBlockMaximizer F C 0 zStar ∧ Optimization.IsBlockMaximizer F C 3 zStar := by
    intro zStar φ hφ hxStar
    have hzStar_mem : zStar ∈ Set.pi Set.univ C := (isCompact_univ_pi hC).isClosed.mem_of_tendsto
      hxStar (Eventually.of_forall fun r ↦ hBCA.iter_mem_pi (φ r))
    have hfStar_eq : fStar = F zStar := tendsto_nhds_unique
      (hf_iter.comp hφ.tendsto_atTop) ((hF_cont.tendsto zStar).comp hxStar)
    have hEq0 : F zStar = blockEnvA Ωd a (zStar 1) (zStar 2) (zStar 3) :=
      hfStar_eq.symm.trans (tendsto_nhds_unique
        (by simpa only [Function.comp_def, hF1] using (hf_stage 1).comp hφ.tendsto_atTop)
        ((hcontA.tendsto zStar).comp hxStar))
    refine ⟨hzStar_mem, hfStar_eq, Optimization.isBlockMaximizer_iff.2
        ⟨hzStar_mem 0 (Set.mem_univ 0), fun w hw ↦ by
          rw [hEq0, show F (Function.update zStar 0 w) =
            discreteCCOTObjective Ωd w (zStar 1) (zStar 2) (zStar 3) by
              (conv_lhs => rw [ccotBlockSpace_eq_eta zStar, update_mkCCOT_0]); rfl]
          exact (blockEnvA_spec hΩd (fun i ↦ (ha i).le)
            (hzStar_mem 1 (Set.mem_univ 1)).1).1 w hw⟩,
      Optimization.isBlockMaximizer_iff.2 ⟨hzStar_mem 3 (Set.mem_univ 3), fun w hw ↦ ?_⟩⟩
    have hxS : Tendsto (fun t ↦ x (φ (t + 1))) atTop (nhds zStar) :=
      hxStar.comp (tendsto_add_atTop_nat 1)
    have hupd_cont : Continuous (fun z : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j ↦
        Function.update z 3 w) := continuous_pi fun i ↦ by
      by_cases hi : i = 3
      · subst hi; simpa using continuous_const
      · simpa [hi] using continuous_apply i
    refine le_of_tendsto_of_tendsto' (((hF_cont.comp hupd_cont).tendsto zStar).comp hxS)
      ((hF_cont.tendsto zStar).comp hxS) fun t ↦ ?_
    have hpos : 1 ≤ φ (t + 1) := lt_of_le_of_lt (Nat.zero_le (φ 0)) (hφ (Nat.succ_pos t))
    have hmax3 := (hBCA.isBlockMaximizer_stage_succ (φ (t + 1) - 1) 3).le_update hw
    rwa [show stage (φ (t + 1) - 1) (3 : Fin 4).succ = x (φ (t + 1)) from
      (hBCA.stage_last (φ (t + 1) - 1)).trans (by rw [Nat.sub_add_cancel hpos])] at hmax3
  have hsubseq : ∀ zStar (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (x ∘ φ) atTop (nhds zStar) →
      Tendsto (fun r ↦ x (φ r + 1)) atTop (nhds zStar) →
      Optimization.IsCoordMaximizer F C zStar := by
    intro zStar φ hφ hxStar hxSucc
    obtain ⟨hzStar_mem, hfStar_eq, hmax0, hmax3⟩ := hblock03 zStar φ hφ hxStar
    have hpair := hxStar.prodMk_nhds hxSucc
    have hEq1 : F zStar = blockEnvB Ωd b (zStar 0) (zStar 2) (zStar 3) :=
      hfStar_eq.symm.trans (tendsto_nhds_unique
        (by simpa only [Function.comp_def, hF2] using (hf_stage 2).comp hφ.tendsto_atTop)
        ((hcontB.tendsto (zStar, zStar)).comp hpair))
    have hEq2 : F zStar = blockEnvA' Ωd a' (zStar 0) (zStar 1) (zStar 3) :=
      hfStar_eq.symm.trans (tendsto_nhds_unique
        (by simpa only [Function.comp_def, hF3] using (hf_stage 3).comp hφ.tendsto_atTop)
        ((hcontA'.tendsto (zStar, zStar)).comp hpair))
    rw [Optimization.isCoordMaximizer_iff]
    intro j
    match j with
    | 0 => exact hmax0
    | 1 =>
      exact Optimization.isBlockMaximizer_iff.2 ⟨hzStar_mem 1 (Set.mem_univ 1), fun w hw ↦ by
        rw [hEq1, show F (Function.update zStar 1 w) =
          discreteCCOTObjective Ωd (zStar 0) w (zStar 2) (zStar 3) by
            (conv_lhs => rw [ccotBlockSpace_eq_eta zStar, update_mkCCOT_1]); rfl]
        exact (blockEnvB_spec hΩd (fun k ↦ (hb k).le) (hzStar_mem 0 (Set.mem_univ 0)).1).1 w hw⟩
    | 2 =>
      exact Optimization.isBlockMaximizer_iff.2 ⟨hzStar_mem 2 (Set.mem_univ 2), fun w hw ↦ by
        rw [hEq2, show F (Function.update zStar 2 w) =
          discreteCCOTObjective Ωd (zStar 0) (zStar 1) w (zStar 3) by
            (conv_lhs => rw [ccotBlockSpace_eq_eta zStar, update_mkCCOT_2]); rfl]
        exact (blockEnvA'_spec hΩd (fun j ↦ (ha' j).le) (hzStar_mem 3 (Set.mem_univ 3)).1).1 w hw⟩
    | 3 => exact hmax3
  refine ⟨fun zStar hzCl ↦ ?_, hsubseq, fun zStar hxLim ↦
      hsubseq zStar id strictMono_id hxLim (hxLim.comp (tendsto_add_atTop_nat 1))⟩
  obtain ⟨φ, hφ, hxStar⟩ := hzCl.tendsto_subseq
  obtain ⟨_, _, h0, h3⟩ := hblock03 zStar φ hφ hxStar
  exact ⟨h0, h3⟩

/-- Localized Tseng convergence and unconditional envelope-limit stationarity for discrete `CCOT`
cyclic `BCA` initialized in `IsRelInteriorConstrainedTuple`. -/
theorem ccotBCASeq_converges_to_coordMaximizer {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ} (hb : ∀ k, 0 < b k)
    {a' : Fin n' → ℝ} (ha' : ∀ j, 0 < a' j) {b' : Fin m' → ℝ} (hb' : ∀ l, 0 < b' l)
    {z₀ : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j}
    (hz₀ : z₀ ∈ ccotRelInteriorSet Ωd a b a' b') :
    let x := ccotBCASeq Ωd a b a' b' z₀
    let stage := ccotBCAStage Ωd a b a' b' z₀
    let C := ccotBlockConstraint Ωd a b a' b'
    let F := ccotBlockObjective Ωd
    Optimization.IsCyclicBCASeq F C x stage ∧ Monotone (fun r ↦ F (x r)) ∧
      (∃ fStar : ℝ, Tendsto (fun r ↦ F (x r)) atTop (nhds fStar) ∧
        ∀ s : Fin 5, Tendsto (fun r ↦ F (stage r s)) atTop (nhds fStar)) ∧
      (∃ zStar ∈ Set.pi Set.univ C, MapClusterPt zStar atTop x) ∧
      (∀ zStar, MapClusterPt zStar atTop x → zStar ∈ ccotRelInteriorSet Ωd a b a' b' →
        Optimization.IsCoordMaximizer F C zStar) ∧
      (∀ zStar, MapClusterPt zStar atTop x →
        Optimization.IsBlockMaximizer F C 0 zStar ∧ Optimization.IsBlockMaximizer F C 3 zStar) ∧
      (∀ zStar (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (x ∘ φ) atTop (nhds zStar) →
        Tendsto (fun r ↦ x (φ r + 1)) atTop (nhds zStar) →
        Optimization.IsCoordMaximizer F C zStar) ∧
      (∀ zStar, Tendsto x atTop (nhds zStar) → Optimization.IsCoordMaximizer F C zStar) := by
  intro x stage C F
  have hBCA := isCyclicBCASeq_ccotBCASeq hΩd ha hb ha' hb' hz₀
  have hC := isCompact_ccotBlockConstraint Ωd a b a' b'
  have hF := continuousOn_ccotBlockObjective Ωd C
  obtain ⟨h03, hsub, hlim⟩ := ccotBCASeq_isCoordMaximizer_of_tendsto hΩd ha hb ha' hb' hz₀
  exact ⟨hBCA, hBCA.monotone_objective,
    Optimization.exists_tendsto_objective_of_isCyclicBCASeq hC hF hBCA,
    Optimization.exists_mapClusterPt_of_isCyclicBCASeq hC hBCA, fun zStar hzCl hzRel ↦
      Optimization.isCoordMaximizer_of_mapClusterPt hC hF hBCA hzCl
        (fun j _ ↦ hasUniqueBlockMaximizerAt_ccotBlockObjective hΩd ha hb ha' hb' hzRel j),
    h03, hsub, hlim⟩

private lemma sum2_pos {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ)
    (hf : ∀ a b, 0 ≤ f a b) (a : α) (b : β) (hp : 0 < f a b) : 0 < ∑ a', ∑ b', f a' b' :=
  lt_of_lt_of_le hp ((Finset.single_le_sum (fun b' _ ↦ hf a b') (Finset.mem_univ b)).trans
    (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hf a' b') (Finset.mem_univ a)))

private lemma row_nonzero_of_blockMaximizer_col {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} {b : Fin m → ℝ} {A B : Matrix (Fin n) (Fin m) ℝ}
    {A' B' : Matrix (Fin n') (Fin m') ℝ} (hA : A ∈ blockSetA Ωd a) (hB : B ∈ blockSetB Ωd b)
    (hb : ∀ k, 0 < b k) (hP : ∀ i k, 0 < matrixP Ωd A' B' i k)
    (hmax : ∀ D ∈ blockSetB Ωd b,
      discreteCCOTObjective Ωd A D A' B' ≤ discreteCCOTObjective Ωd A B A' B')
    {i₀ : Fin n} {k₀ : Fin m} (hi₀ : 0 < A i₀ k₀) : 0 < B i₀ k₀ := by
  set P := matrixP Ωd A' B'; set S : ℝ := ∑ r, A r k₀ * P r k₀ ^ 2
  have hSpos : 0 < S := lt_of_lt_of_le (mul_pos hi₀ (sq_pos_of_pos (hP i₀ k₀)))
    (Finset.single_le_sum (f := fun r ↦ A r k₀ * P r k₀ ^ 2)
      (fun r _ ↦ mul_nonneg (hA.1 r k₀) (sq_nonneg _)) (Finset.mem_univ i₀))
  let e : Fin n → ℝ := fun r ↦ b k₀ * (A r k₀ * P r k₀ ^ 2) / S
  let D' : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r c ↦ if c = k₀ then e r else B r c
  have hD' : D' ∈ blockSetB Ωd b := ⟨fun r c ↦ by
      dsimp [D']; split_ifs
      · exact div_nonneg (mul_nonneg (hb k₀).le (mul_nonneg (hA.1 r k₀) (sq_nonneg _))) hSpos.le
      · exact hB.1 r c,
    fun r c h0 ↦ by
      dsimp [D']; split_ifs with hc
      · simp [e, hA.2.1 r k₀ (hc ▸ h0)]
      · exact hB.2.1 r c h0,
    fun c ↦ by
      dsimp [D']; rcases eq_or_ne c k₀ with rfl | hc
      · have hcol : ∑ r, ∑ j, ∑ l, Ωd r j c l ≠ 0 := fun h0 ↦ hSpos.ne' <|
          Finset.sum_eq_zero fun r _ ↦ by
            simp [hA.2.1 r c ((Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ Finset.sum_nonneg
              fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hΩd r' j c l).1 h0 r (Finset.mem_univ r))]
        simp [e, ← Finset.sum_div, ← Finset.mul_sum, show ∑ x, A x c * P x c ^ 2 = S from rfl,
          mul_div_cancel_right₀ (b c) hSpos.ne', hcol]
      · simp [hc, hB.2.2 c]⟩
  have hle := hmax D' hD'
  rw [discreteCCOTObjective_eq_sum_P Ωd (fun i k ↦ mul_nonneg (hA.1 i k) (hD'.1 i k)),
    discreteCCOTObjective_eq_sum_P Ωd (fun i k ↦ mul_nonneg (hA.1 i k) (hB.1 i k)),
    Finset.sum_comm (f := fun i k ↦ Real.sqrt (A i k * D' i k) * P i k),
    Finset.sum_comm (f := fun i k ↦ Real.sqrt (A i k * B i k) * P i k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at hle
  have hrest : ∑ c ∈ Finset.univ.erase k₀, ∑ r, Real.sqrt (A r c * D' r c) * P r c =
      ∑ c ∈ Finset.univ.erase k₀, ∑ r, Real.sqrt (A r c * B r c) * P r c :=
    Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun r _ ↦ by
      simp [D', Finset.ne_of_mem_erase hc]
  have hcol_le : ∑ r, Real.sqrt (A r k₀ * e r) * P r k₀ ≤
      ∑ r, Real.sqrt (A r k₀ * B r k₀) * P r k₀ := by
    have h1 : ∑ r, Real.sqrt (A r k₀ * D' r k₀) * P r k₀ =
        ∑ r, Real.sqrt (A r k₀ * e r) * P r k₀ := Finset.sum_congr rfl fun r _ ↦ by simp [D']
    linarith
  have hcs := row_cauchy_schwarz_identity (hb k₀).le (fun r ↦ hB.1 r k₀) (fun r ↦ hA.1 r k₀)
    (fun r ↦ (hP r k₀).le) (by rw [hB.2.2 k₀]; split_ifs <;> [exact (hb k₀).le; exact le_rfl])
  have heq : ∀ r, (if 0 < ∑ v, A v k₀ * P v k₀ ^ 2 then
      b k₀ * (A r k₀ * P r k₀ ^ 2) / ∑ v, A v k₀ * P v k₀ ^ 2 else 0) = e r :=
    fun r ↦ ite_eq_left_iff.2 fun h ↦ absurd hSpos h
  have hi₀_eq := congrFun (hcs.2 (hb k₀) hSpos (by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ ↦ ?_)
      (le_of_le_of_eq hcol_le (Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm (A r k₀)]))
    dsimp only; rw [heq r, mul_comm (e r)])) i₀
  rw [heq i₀] at hi₀_eq; rw [hi₀_eq]
  exact div_pos (mul_pos (hb k₀) (mul_pos hi₀ (sq_pos_of_pos (hP i₀ k₀)))) hSpos

private lemma pos_tensor_col_unique {n m n' m' : ℕ} (hm : 0 < m) (hn' : 0 < n') (hm' : 0 < m')
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 < Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ} (hb : ∀ k, 0 < b k)
    {A Bstar : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (hA : A ∈ blockSetA Ωd a) (hBstar : Bstar ∈ blockSetB Ωd b)
    (hP : ∀ i k, 0 < matrixP Ωd A' B' i k)
    (hmax : ∀ D ∈ blockSetB Ωd b,
      discreteCCOTObjective Ωd A D A' B' ≤ discreteCCOTObjective Ωd A Bstar A' B') :
    ∃ E ∈ blockSetA Ωd a,
      (∀ C ∈ blockSetA Ωd a,
        discreteCCOTObjective Ωd C Bstar A' B' ≤ discreteCCOTObjective Ωd E Bstar A' B') ∧
      (∀ C ∈ blockSetA Ωd a,
        discreteCCOTObjective Ωd E Bstar A' B' ≤ discreteCCOTObjective Ωd C Bstar A' B' →
          C = E) := by
  have hBrow : ∀ i : Fin n, ∃ k : Fin m, 0 < Bstar i k := fun i ↦ by
    have hrow : 0 < ∑ k : Fin m, ∑ j : Fin n', ∑ l : Fin m', Ωd i j k l := sum2_pos
      (fun k j ↦ ∑ l, Ωd i j k l) (fun k j ↦ Finset.sum_nonneg fun l _ ↦ (hΩd i j k l).le)
      ⟨0, hm⟩ ⟨0, hn'⟩ (lt_of_lt_of_le (hΩd i ⟨0, hn'⟩ ⟨0, hm⟩ ⟨0, hm'⟩)
        (Finset.single_le_sum (fun l _ ↦ (hΩd i ⟨0, hn'⟩ ⟨0, hm⟩ l).le)
          (Finset.mem_univ (⟨0, hm'⟩ : Fin m'))))
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin m, 0 < A i k := by
      have hsum : ∑ k, A i k = a i := by rw [hA.2.2 i]; simp [hrow.ne']
      by_contra hnot; push Not at hnot
      linarith [ha i, Finset.sum_nonpos (s := Finset.univ) fun k _ ↦ hnot k]
    exact ⟨k₀, row_nonzero_of_blockMaximizer_col (fun _ _ _ _ ↦ (hΩd _ _ _ _).le) hA hBstar hb
      hP hmax hk₀⟩
  have hS : ∀ i,
      (0 < ∑ k, Bstar i k * matrixP Ωd A' B' i k ^ 2) ↔ (∑ k, ∑ j, ∑ l, Ωd i j k l ≠ 0) :=
    fun i ↦ ⟨fun hpos h0 ↦ hpos.ne' <| Finset.sum_eq_zero fun k _ ↦ by
        simp [hBstar.2.1 i k ((Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
          Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦ (hΩd i j k' l).le).1 h0 k
          (Finset.mem_univ k))],
      fun _ ↦ by
        obtain ⟨k, hk⟩ := hBrow i
        exact lt_of_lt_of_le (mul_pos hk (sq_pos_of_pos (hP i k)))
          (Finset.single_le_sum (f := fun r ↦ Bstar i r * matrixP Ωd A' B' i r ^ 2)
            (fun r _ ↦ mul_nonneg (hBstar.1 i r) (sq_nonneg _)) (Finset.mem_univ k))⟩
  exact ⟨blockUpdateA Ωd a Bstar A' B',
    blockUpdateA_unique_aux (fun _ _ _ _ ↦ (hΩd _ _ _ _).le) ha hBstar hS⟩

private lemma ccotBCAStage_cluster_witness {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} {a : Fin n → ℝ} {b : Fin m → ℝ} {a' : Fin n' → ℝ}
    {b' : Fin m' → ℝ} {z₀ zStar : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j}
    (hBCA : Optimization.IsCyclicBCASeq (ccotBlockObjective Ωd) (ccotBlockConstraint Ωd a b a' b')
      (ccotBCASeq Ωd a b a' b' z₀) (ccotBCAStage Ωd a b a' b' z₀))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hxStar : Tendsto (ccotBCASeq Ωd a b a' b' z₀ ∘ φ) atTop (nhds zStar)) :
    ∃ y : Fin 5 → ∀ j : Fin 4, CCOTBlockSpace n m n' m' j,
      (∀ s, y s ∈ Set.pi Set.univ (ccotBlockConstraint Ωd a b a' b')) ∧
      (∀ s, ccotBlockObjective Ωd (y s) = ccotBlockObjective Ωd zStar) ∧
      y 0 = zStar ∧ (∀ j i : Fin 4, i ≠ j → y j.succ i = y j.castSucc i) ∧
      ∀ j : Fin 4, Optimization.IsBlockMaximizer (ccotBlockObjective Ωd)
        (ccotBlockConstraint Ωd a b a' b') j (y j.succ) := by
  let C := ccotBlockConstraint Ωd a b a' b'; let st := ccotBCAStage Ωd a b a' b' z₀
  have hC := isCompact_ccotBlockConstraint Ωd a b a' b'; have hK := isCompact_univ_pi hC
  have hF := continuousOn_ccotBlockObjective Ωd C
  have hzStar_mem : zStar ∈ Set.pi Set.univ C :=
    hK.isClosed.mem_of_tendsto hxStar (Eventually.of_forall fun r ↦ hBCA.iter_mem_pi (φ r))
  obtain ⟨fStar, hf_iter, hf_stage⟩ :=
    Optimization.exists_tendsto_objective_of_isCyclicBCASeq hC hF hBCA
  have hF_lim : ∀ {g : ℕ → ∀ j : Fin 4, CCOTBlockSpace n m n' m' j} {w},
      (∀ r, g r ∈ Set.pi Set.univ C) → w ∈ Set.pi Set.univ C → Tendsto g atTop (nhds w) →
      Tendsto (fun r ↦ ccotBlockObjective Ωd (g r)) atTop (nhds (ccotBlockObjective Ωd w)) :=
    fun hg hw hlim ↦ (hF.continuousWithinAt hw).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hg))
  have hfStar_eq : fStar = ccotBlockObjective Ωd zStar := tendsto_nhds_unique
    (hf_iter.comp hφ.tendsto_atTop) (hF_lim (fun r ↦ hBCA.iter_mem_pi (φ r)) hzStar_mem hxStar)
  obtain ⟨y, hy_mem_all, ψ, hψ, hy_lim⟩ := (isCompact_univ_pi fun _ : Fin 5 ↦ hK).tendsto_subseq
    (x := fun r ↦ st (φ r)) (fun r s _ ↦ hBCA.stage_mem_pi (φ r) s)
  have hy_mem : ∀ s : Fin 5, y s ∈ Set.pi Set.univ C := fun s ↦ hy_mem_all s (Set.mem_univ s)
  have hy_t : ∀ s : Fin 5, Tendsto (fun r ↦ st (φ (ψ r)) s) atTop (nhds (y s)) :=
    fun s ↦ (continuous_apply s).tendsto y |>.comp hy_lim
  refine ⟨y, hy_mem, fun s ↦ tendsto_nhds_unique
      (hF_lim (fun r ↦ hBCA.stage_mem_pi (φ (ψ r)) s) (hy_mem s) (hy_t s))
      (hfStar_eq ▸ (hf_stage s).comp (hφ.comp hψ).tendsto_atTop),
    tendsto_nhds_unique ((show (fun r ↦ st (φ (ψ r)) 0) = (ccotBCASeq Ωd a b a' b' z₀ ∘ φ) ∘ ψ
      from funext fun r ↦ hBCA.stage_zero (φ (ψ r))) ▸ hy_t 0) (hxStar.comp hψ.tendsto_atTop),
    fun j i hne ↦ tendsto_nhds_unique ((show ((fun p ↦ p i) ∘ fun r ↦ st (φ (ψ r)) j.succ) =
        (fun p ↦ p i) ∘ fun r ↦ st (φ (ψ r)) j.castSucc from
        funext fun r ↦ hBCA.stage_succ_eq_of_ne (φ (ψ r)) j i hne) ▸
      ((continuous_apply i).tendsto _).comp (hy_t j.succ))
      (((continuous_apply i).tendsto _).comp (hy_t j.castSucc)), fun j ↦ ?_⟩
  rw [Optimization.isBlockMaximizer_iff]
  refine ⟨hy_mem j.succ j (Set.mem_univ j), fun z hzC ↦ ?_⟩
  have hupd_mem : ∀ w ∈ Set.pi Set.univ C, Function.update w j z ∈ Set.pi Set.univ C :=
    fun w hw i _ ↦ by
      by_cases hij : i = j
      · subst hij; simpa
      · simp [hij, hw i (Set.mem_univ i)]
  have hupd_cont : Continuous (fun w : ∀ i : Fin 4, CCOTBlockSpace n m n' m' i ↦
      Function.update w j z) := continuous_pi fun i ↦ by
    by_cases hij : i = j
    · subst hij; simpa using continuous_const
    · simpa [hij] using continuous_apply i
  exact le_of_tendsto_of_tendsto'
    (hF_lim (fun r ↦ hupd_mem _ (hBCA.stage_mem_pi (φ (ψ r)) j.succ)) (hupd_mem _ (hy_mem j.succ))
      ((hupd_cont.tendsto _).comp (hy_t j.succ)))
    (hF_lim (fun r ↦ hBCA.stage_mem_pi (φ (ψ r)) j.succ) (hy_mem j.succ) (hy_t j.succ))
    fun r ↦ (hBCA.isBlockMaximizer_stage_succ (φ (ψ r)) j).le_update hzC

private lemma pos_tensor_P_of_pos_obj {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 < Ωd i j k l)
    {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (hAB : ∀ i k, 0 ≤ A i k * B i k) (hpos : 0 < discreteCCOTObjective Ωd A B A' B')
    (i : Fin n) (k : Fin m) : 0 < matrixP Ωd A' B' i k := by
  obtain ⟨j₀, l₀, hjl⟩ : ∃ j l, 0 < Real.sqrt (A' j l * B' j l) := by
    by_contra hnot; push Not at hnot
    have he0 : ∀ j l, Real.sqrt (A' j l * B' j l) = 0 :=
      fun j l ↦ le_antisymm (hnot j l) (Real.sqrt_nonneg _)
    rw [discreteCCOTObjective_eq_sum_Q Ωd hAB] at hpos
    simp_rw [he0, zero_mul, Finset.sum_const_zero] at hpos; linarith
  rw [matrixP_apply]; exact sum2_pos (fun j l ↦ Ωd i j k l * Real.sqrt (A' j l * B' j l))
    (fun j l ↦ mul_nonneg (hΩd i j k l).le (Real.sqrt_nonneg _)) j₀ l₀ (mul_pos (hΩd i j₀ k l₀) hjl)

/-- Unconditional cluster-point stationarity when `Ωd > 0` on nonempty index sets and
positive marginals. -/
theorem ccotBCASeq_isCoordMaximizer_of_pos_tensor {n m n' m' : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hn' : 0 < n') (hm' : 0 < m')
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 < Ωd i j k l)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin m → ℝ} (hb : ∀ k, 0 < b k)
    {a' : Fin n' → ℝ} (ha' : ∀ j, 0 < a' j) {b' : Fin m' → ℝ} (hb' : ∀ l, 0 < b' l)
    {z₀ : ∀ j : Fin 4, CCOTBlockSpace n m n' m' j}
    (hz₀ : z₀ ∈ ccotRelInteriorSet Ωd a b a' b') :
    let x := ccotBCASeq Ωd a b a' b' z₀
    let C := ccotBlockConstraint Ωd a b a' b'
    let F := ccotBlockObjective Ωd
    ∀ zStar, MapClusterPt zStar atTop x → Optimization.IsCoordMaximizer F C zStar := by
  intro x C F zStar hzCl
  have hBCA := isCyclicBCASeq_ccotBCASeq (fun _ _ _ _ ↦ (hΩd _ _ _ _).le) ha hb ha' hb' hz₀
  have hC := isCompact_ccotBlockConstraint Ωd a b a' b'
  have hF := continuousOn_ccotBlockObjective Ωd C
  obtain ⟨φ, hφ, hxStar⟩ := hzCl.tendsto_subseq
  have hzStar_mem : zStar ∈ Set.pi Set.univ C := (isCompact_univ_pi hC).isClosed.mem_of_tendsto
    hxStar (Eventually.of_forall fun r ↦ hBCA.iter_mem_pi (φ r))
  obtain ⟨y, hy_mem, hy_F, hy_zero, hy_other, hy_max⟩ := ccotBCAStage_cluster_witness hBCA hφ hxStar
  have hzStar_pos : 0 < ccotBlockObjective Ωd zStar := by
    let i0 : Fin n := ⟨0, hn⟩; let k0 : Fin m := ⟨0, hm⟩
    let j0 : Fin n' := ⟨0, hn'⟩; let l0 : Fin m' := ⟨0, hm'⟩
    have hz₀_pos : 0 < ccotBlockObjective Ωd z₀ := sum2_pos
      (fun i j ↦ ∑ k, ∑ l, Ωd i j k l * Real.sqrt (z₀ 0 i k * z₀ 1 i k * (z₀ 2 j l * z₀ 3 j l)))
      (fun i j ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
        mul_nonneg (hΩd i j k l).le (Real.sqrt_nonneg _)) i0 j0 <| sum2_pos
      (fun k l ↦ Ωd i0 j0 k l * Real.sqrt (z₀ 0 i0 k * z₀ 1 i0 k * (z₀ 2 j0 l * z₀ 3 j0 l)))
      (fun k l ↦ mul_nonneg (hΩd i0 j0 k l).le (Real.sqrt_nonneg _)) k0 l0
      (mul_pos (hΩd i0 j0 k0 l0) (Real.sqrt_pos.2 (mul_pos
        (mul_pos
          (hz₀.2.1 i0 k0 (sum2_pos _ (fun _ _ ↦ (hΩd _ _ _ _).le) j0 l0 (hΩd _ _ _ _)) (ha i0))
          (hz₀.2.2.1 i0 k0 (sum2_pos _ (fun _ _ ↦ (hΩd _ _ _ _).le) j0 l0 (hΩd _ _ _ _))
            (hb k0)))
        (mul_pos
          (hz₀.2.2.2.1 j0 l0 (sum2_pos _ (fun _ _ ↦ (hΩd _ _ _ _).le) i0 k0 (hΩd _ _ _ _))
            (ha' j0))
          (hz₀.2.2.2.2 j0 l0 (sum2_pos _ (fun _ _ ↦ (hΩd _ _ _ _).le) i0 k0 (hΩd _ _ _ _))
            (hb' l0))))))
    exact lt_of_lt_of_le hz₀_pos (ge_of_tendsto ((hF.continuousWithinAt hzStar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxStar
        (Eventually.of_forall fun r ↦ hBCA.iter_mem_pi (φ r))))
      (Eventually.of_forall fun r ↦ (Optimization.cyclicBCASeq_zero
        (ccotBlockUpdate Ωd a b a' b') z₀) ▸ hBCA.monotone_objective (Nat.zero_le (φ r))))
  have hP_pos := pos_tensor_P_of_pos_obj hΩd (fun i k ↦ mul_nonneg
    ((hzStar_mem 0 (Set.mem_univ 0)).1 i k) ((hzStar_mem 1 (Set.mem_univ 1)).1 i k)) hzStar_pos
  have hQ_pos : ∀ j l, 0 < matrixQ Ωd (zStar 0) (zStar 1) j l := fun j l ↦ by
    have hsw : 0 < discreteCCOTObjective (fun j' i l' k ↦ Ωd i j' k l')
        (zStar 2) (zStar 3) (zStar 0) (zStar 1) := by
      rw [objective_swap_sides]; exact hzStar_pos
    simpa [matrixP_apply, matrixQ_apply] using pos_tensor_P_of_pos_obj
      (fun j' i l' k ↦ hΩd i j' k l') (fun j' l' ↦ mul_nonneg
        ((hzStar_mem 2 (Set.mem_univ 2)).1 j' l') ((hzStar_mem 3 (Set.mem_univ 3)).1 j' l'))
      hsw j l
  have hy10 := hy_mem 1 0 (Set.mem_univ 0); have hz0 := hzStar_mem 0 (Set.mem_univ 0)
  have hz1 := hzStar_mem 1 (Set.mem_univ 1); have hz3 := hzStar_mem 3 (Set.mem_univ 3)
  have hy1_ne : ∀ i : Fin 4, i ≠ 0 → y 1 i = zStar i := fun i hi ↦
    (hy_other 0 i hi).trans (congrFun hy_zero i)
  have hmax_of : ∀ (j : Fin 4), (∀ i ≠ j, y j.succ i = zStar i) →
      Optimization.IsBlockMaximizer F C j zStar := fun j hu ↦
    Optimization.isBlockMaximizer_iff.2 ⟨hzStar_mem j (Set.mem_univ j), fun w hw ↦ by
      have hupd : Function.update (y j.succ) j w = Function.update zStar j w := funext fun i ↦
        if hij : i = j then by subst hij; simp else by simp [hij, hu i hij]
      change ccotBlockObjective Ωd (Function.update zStar j w) ≤ ccotBlockObjective Ωd zStar
      rw [← hupd, ← hy_F j.succ]; exact (hy_max j).le_update hw⟩
  have huniq0 : Optimization.HasUniqueBlockMaximizerAt F C 0 zStar := by
    have hy1_mk := eq_mkCCOTBlocks rfl (hy1_ne 1 (by decide)) (hy1_ne 2 (by decide))
      (hy1_ne 3 (by decide))
    obtain ⟨E, hE_mem, hE_max, hE_uniq⟩ := pos_tensor_col_unique hm hn' hm' hΩd ha hb hy10 hz1
      hP_pos fun D hD ↦ by
        have hupd : Function.update (y 2) 1 D = mkCCOTBlocks (y 1 0) D (zStar 2) (zStar 3) :=
          eq_mkCCOTBlocks (by simpa using hy_other 1 0 (by decide)) (by simp)
            (by simpa using (hy_other 1 2 (by decide)).trans (hy1_ne 2 (by decide)))
            (by simpa using (hy_other 1 3 (by decide)).trans (hy1_ne 3 (by decide)))
        have hle := (hy_max 1).le_update hD
        change ccotBlockObjective Ωd (Function.update (y 2) 1 D) ≤
          ccotBlockObjective Ωd (y 2) at hle
        rw [hupd, ccotBlockObjective_mk] at hle
        exact hle.trans_eq ((hy_F 2).trans (hy_F 1).symm |>.trans <| by
          rw [hy1_mk]; rfl)
    exact hasUnique_mkCCOT_of_slice zStar 0 hE_mem
      (fun w ↦ by
        conv_lhs => rw [ccotBlockSpace_eq_eta zStar, update_mkCCOT_0, ccotBlockObjective_mk])
      hE_max hE_uniq
  have hzmax0 := hmax_of 0 hy1_ne
  have hy1_eq : y 1 = zStar := huniq0.eq_of_isBlockMaximizer hzmax0 hy10 hy1_ne (hy_F 1).ge
  let Ωt : Fin m → Fin n' → Fin n → Fin m' → ℝ := fun k' j i l ↦ Ωd i j k' l
  have huniq1 : Optimization.HasUniqueBlockMaximizerAt F C 1 zStar := by
    have htrans := fun M₁ M₂ ↦ objective_transpose_left Ωd M₁ M₂ (zStar 2) (zStar 3)
    obtain ⟨Et, hEt_m, hEt_max, hEt_u⟩ := pos_tensor_col_unique hn hn' hm'
      (fun k' j i l ↦ hΩd i j k' l) hb ha
      ⟨fun k' i ↦ hz1.1 i k', fun k' i h0 ↦ hz1.2.1 i k' h0, hz1.2.2⟩
      ⟨fun k' i ↦ hz0.1 i k', fun k' i h0 ↦ hz0.2.1 i k' h0, hz0.2.2⟩
      (fun k' i ↦ by simpa [matrixP_apply, Ωt] using hP_pos i k') fun M hM ↦ by
        have hle := hzmax0.le_update ⟨fun i k' ↦ hM.1 k' i, fun i k' h0 ↦ hM.2.1 k' i h0, hM.2.2⟩
        change ccotBlockObjective Ωd (Function.update zStar 0 Mᵀ) ≤
          ccotBlockObjective Ωd zStar at hle
        rw [ccotBlockSpace_eq_eta zStar, update_mkCCOT_0, ccotBlockObjective_mk,
          ccotBlockObjective_mk] at hle
        rw [← htrans Mᵀ (zStar 1), ← htrans (zStar 0) (zStar 1), Matrix.transpose_transpose] at hle
        exact hle
    exact hasUnique_mkCCOT_of_slice zStar 1
      ⟨fun i k ↦ hEt_m.1 k i, fun i k h0 ↦ hEt_m.2.1 k i h0, hEt_m.2.2⟩
      (fun w ↦ by
        conv_lhs => rw [ccotBlockSpace_eq_eta zStar, update_mkCCOT_1, ccotBlockObjective_mk]
        exact (htrans (zStar 0) w).symm)
      (fun D hD ↦ hEt_max Dᵀ ⟨fun k i ↦ hD.1 i k, fun k i h0 ↦ hD.2.1 i k h0, hD.2.2⟩)
      (fun D hD hge ↦ Matrix.transpose_injective
        (hEt_u Dᵀ ⟨fun k i ↦ hD.1 i k, fun k i h0 ↦ hD.2.1 i k h0, hD.2.2⟩ hge))
  have hy2_ne : ∀ i : Fin 4, i ≠ 1 → y 2 i = zStar i := fun i hi ↦
    (hy_other 1 i hi).trans (congrFun hy1_eq i)
  have hy2_eq : y 2 = zStar := huniq1.eq_of_isBlockMaximizer (hmax_of 1 hy2_ne)
    (hy_mem 2 1 (Set.mem_univ 1)) hy2_ne (hy_F 2).ge
  have hy3_ne : ∀ i : Fin 4, i ≠ 2 → y 3 i = zStar i := fun i hi ↦
    (hy_other 2 i hi).trans (congrFun hy2_eq i)
  have huniq2 : Optimization.HasUniqueBlockMaximizerAt F C 2 zStar := by
    have hy32m := hy_mem 3 2 (Set.mem_univ 2)
    have hy3_eq := eq_mkCCOTBlocks (hy3_ne 0 (by decide)) (hy3_ne 1 (by decide)) rfl
      (hy3_ne 3 (by decide))
    obtain ⟨Es, hEs_m, hEs_max, hEs_u⟩ := pos_tensor_col_unique hm' hn hm
      (fun j' i l k ↦ hΩd i j' k l) ha' hb'
      ⟨hy32m.1, hy32m.2.1, hy32m.2.2⟩ ⟨hz3.1, hz3.2.1, hz3.2.2⟩
      (fun j' l ↦ by simpa [matrixP_apply, matrixQ_apply] using hQ_pos j' l) fun D' hD' ↦ by
        have hupd : Function.update (y 4) 3 D' =
            mkCCOTBlocks (zStar 0) (zStar 1) (y 3 2) D' :=
          eq_mkCCOTBlocks (by simpa using (hy_other 3 0 (by decide)).trans (hy3_ne 0 (by decide)))
            (by simpa using (hy_other 3 1 (by decide)).trans (hy3_ne 1 (by decide)))
            (by simpa using hy_other 3 2 (by decide)) (by simp)
        have hle := (hy_max 3).le_update (⟨hD'.1, hD'.2.1, hD'.2.2⟩ : D' ∈ blockSetB' Ωd b')
        change ccotBlockObjective Ωd (Function.update (y 4) 3 D') ≤
          ccotBlockObjective Ωd (y 4) at hle
        rw [hupd, ccotBlockObjective_mk] at hle
        rw [objective_swap_sides Ωd (zStar 0) (zStar 1) (y 3 2) D',
          objective_swap_sides Ωd (zStar 0) (zStar 1) (y 3 2) (zStar 3)]
        exact hle.trans_eq ((hy_F 4).trans (hy_F 3).symm |>.trans <| by
          rw [hy3_eq]; rfl)
    exact hasUnique_mkCCOT_of_slice zStar 2 ⟨hEs_m.1, hEs_m.2.1, hEs_m.2.2⟩
      (fun w ↦ by
        conv_lhs => rw [ccotBlockSpace_eq_eta zStar, update_mkCCOT_2, ccotBlockObjective_mk]
        exact (objective_swap_sides Ωd (zStar 0) (zStar 1) w (zStar 3)).symm)
      (fun C' hC' ↦ hEs_max C' ⟨hC'.1, hC'.2.1, hC'.2.2⟩)
      (fun C' hC' hge ↦ hEs_u C' ⟨hC'.1, hC'.2.1, hC'.2.2⟩ hge)
  exact Optimization.isCoordMaximizer_of_mapClusterPt hC hF hBCA hzCl fun j hj ↦ match j with
    | 0 => huniq0 | 1 => huniq1 | 2 => huniq2 | 3 => absurd hj (by decide)

/-- Discrete `CGW` distortion kernel matrix on `Fin n × Fin m`. -/
def discreteCGWKernelMatrix {n m : ℕ} (δ : ℝ) (Ω : ℝ → ℝ)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (x : Fin n → NX.Carrier) (y : Fin m → NY.Carrier) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.of fun p q ↦ Ω (|NX.ω (x p.1, x q.1) - NY.ω (y p.2, y q.2)| / (2 * δ))
theorem discreteCGWKernelMatrix_def {n m : ℕ} (δ : ℝ) (Ω : ℝ → ℝ)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (x : Fin n → NX.Carrier) (y : Fin m → NY.Carrier) :
    discreteCGWKernelMatrix δ Ω NX NY x y =
      Matrix.of fun p q ↦ Ω (|NX.ω (x p.1, x q.1) - NY.ω (y p.2, y q.2)| / (2 * δ)) := by rfl
@[grind =] theorem discreteCGWKernelMatrix_apply {n m : ℕ} (δ : ℝ) (Ω : ℝ → ℝ)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (x : Fin n → NX.Carrier) (y : Fin m → NY.Carrier) (p q : Fin n × Fin m) :
    discreteCGWKernelMatrix δ Ω NX NY x y p q =
      Ω (|NX.ω (x p.1, x q.1) - NY.ω (y p.2, y q.2)| / (2 * δ)) := by rfl

/-- Discrete equivalence between `CCOT` and `CGW` under positive-semidefiniteness of
`discreteCGWKernelMatrix`. -/
theorem cgwDist_sq_eq_ccotDist_sq_of_posSemidef_discrete {n m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    {x : Fin n → NX.Carrier} {y : Fin m → NY.Carrier}
    (hx : Function.Injective x) (hy : Function.Injective y)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (hμX : NX.μ = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i))
    (hμY : NY.μ = ∑ k, ENNReal.ofReal (b k) • Measure.dirac (y k))
    (hPSD : (discreteCGWKernelMatrix δ Ω NX NY x y).PosSemidef) :
    let Ωd := discreteCostTensor δ Ω NX.toHypernetwork NY.toHypernetwork x y x y
    ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork = cgwDist δ Ω NX NY ∧
      ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ^ 2 = cgwDist δ Ω NX NY ^ 2 ∧
      ∀ {A B A' B' : Matrix (Fin n) (Fin m) ℝ},
        IsDiscreteSemiCoupling a b A B → IsDiscreteSemiCoupling a b A' B' →
        (∀ C D C' D', IsDiscreteSemiCoupling a b C D → IsDiscreteSemiCoupling a b C' D' →
          discreteCCOTObjective Ωd C D C' D' ≤ discreteCCOTObjective Ωd A B A' B') →
        discreteCCOTObjective Ωd A B A B = discreteCCOTObjective Ωd A B A' B' ∧
          discreteCCOTObjective Ωd A' B' A' B' = discreteCCOTObjective Ωd A B A' B' ∧
          cgwDist δ Ω NX NY ^ 2 = discreteCCOTLoss δ Ωd a b a b A B A B := by
  intro Ωd
  by_cases hemp : IsEmpty NX.Carrier ∨ IsEmpty NY.Carrier
  · have hobj0 : ∀ M₁ M₂ N₁ N₂, discreteCCOTObjective Ωd M₁ M₂ N₁ N₂ = 0 := fun _ _ _ _ ↦ by
      rw [discreteCCOTObjective_def]
      rcases hemp with h | h
      · have : IsEmpty (Fin n) := Function.isEmpty x; simp
      · have : IsEmpty (Fin m) := Function.isEmpty y; simp
    have hmX : NX.μ.real Set.univ = ∑ i, a i := hμX ▸ real_univ_dirac_sum x a ha
    have hmY : NY.μ.real Set.univ = ∑ k, b k := hμY ▸ real_univ_dirac_sum y b hb
    have hdist_eq : ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork = cgwDist δ Ω NX NY ∧
        cgwDist δ Ω NX NY ^ 2 = 4 * δ ^ 2 *
          ((∑ i, a i) * (∑ i, a i) + (∑ k, b k) * (∑ k, b k)) := by
      rcases hemp with h | h
      · have hμ0 : NX.μ = 0 := Subsingleton.elim NX.μ 0
        have ha0 : ∑ i, a i = 0 := by rw [← hmX, hμ0]; simp [Measure.real]
        have hc1 : ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork =
            2 * |δ| * NY.μ.real Set.univ := by
          rw [ccotDist_eq_of_prod_zero_left δ hΩ (Or.inl hμ0)]
          change 2 * |δ| * Real.sqrt (NY.μ.real Set.univ * NY.μ.real Set.univ) = _
          rw [Real.sqrt_mul_self measureReal_nonneg]
        have hc2 : cgwDist δ Ω NX NY = 2 * |δ| * NY.μ.real Set.univ :=
          cgwDist_eq_of_isEmpty_left δ hΩ
        refine ⟨hc1.trans hc2.symm, ?_⟩
        rw [hc2, ha0, ← hmY, mul_pow, mul_pow, sq_abs]; ring
      · have hμ0 : NY.μ = 0 := Subsingleton.elim NY.μ 0
        have hb0 : ∑ k, b k = 0 := by rw [← hmY, hμ0]; simp [Measure.real]
        have hc1 : ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork =
            2 * |δ| * NX.μ.real Set.univ := by
          rw [ccotDist_eq_of_prod_zero_right δ hΩ (Or.inl hμ0)]
          change 2 * |δ| * Real.sqrt (NX.μ.real Set.univ * NX.μ.real Set.univ) = _
          rw [Real.sqrt_mul_self measureReal_nonneg]
        have hc2 : cgwDist δ Ω NX NY = 2 * |δ| * NX.μ.real Set.univ :=
          cgwDist_eq_of_isEmpty_right δ hΩ
        refine ⟨hc1.trans hc2.symm, ?_⟩
        rw [hc2, hb0, ← hmX, mul_pow, mul_pow, sq_abs]; ring
    refine ⟨hdist_eq.1, congrArg (· ^ 2) hdist_eq.1, fun _ _ _ ↦
      ⟨by rw [hobj0, hobj0], by rw [hobj0, hobj0], ?_⟩⟩
    rw [hdist_eq.2, discreteCCOTLoss_def, hobj0]; ring
  push Not at hemp
  obtain ⟨hX, hY⟩ := hemp
  have : Nonempty NX.Carrier := hX; have : Nonempty NY.Carrier := hY
  obtain ⟨x₀⟩ := hX; obtain ⟨y₀⟩ := hY
  have hle_sq : ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ^ 2 ≤ cgwDist δ Ω NX NY ^ 2 :=
    le_cgwDist_sq_of_forall δ Ω NX NY fun _ _ hγ ↦ by
      simpa only [ccotLoss_toHypernetwork_diag] using
        ccotDist_sq_le_ccotLoss δ Ω (HX := NX.toHypernetwork) (HY := NY.toHypernetwork) hγ hγ
  have hopt_diag : ∀ {A B A' B' : Matrix (Fin n) (Fin m) ℝ},
      IsDiscreteSemiCoupling a b A B → IsDiscreteSemiCoupling a b A' B' →
      (∀ C D C' D', IsDiscreteSemiCoupling a b C D → IsDiscreteSemiCoupling a b C' D' →
        discreteCCOTObjective Ωd C D C' D' ≤ discreteCCOTObjective Ωd A B A' B') →
      discreteCCOTObjective Ωd A B A B = discreteCCOTObjective Ωd A B A' B' ∧
        discreteCCOTObjective Ωd A' B' A' B' = discreteCCOTObjective Ωd A B A' B' := by
    intro A B A' B' hAB hAB' hmax
    let u : Fin n × Fin m → ℝ := fun p ↦ Real.sqrt (A p.1 p.2 * B p.1 p.2)
    let w : Fin n × Fin m → ℝ := fun p ↦ Real.sqrt (A' p.1 p.2 * B' p.1 p.2)
    let K := discreteCGWKernelMatrix δ Ω NX NY x y
    have hprod_eq : ∀ {M₁ M₂ N₁ N₂ : Matrix (Fin n) (Fin m) ℝ},
        (∀ i k, 0 ≤ M₁ i k * M₂ i k) →
        (fun p : Fin n × Fin m ↦ Real.sqrt (M₁ p.1 p.2 * M₂ p.1 p.2)) ⬝ᵥ
          K.mulVec (fun q : Fin n × Fin m ↦ Real.sqrt (N₁ q.1 q.2 * N₂ q.1 q.2)) =
          discreteCCOTObjective Ωd M₁ M₂ N₁ N₂ := fun {M₁ M₂ N₁ N₂} hM ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type,
        discreteCCOTObjective_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by
          rw [Real.sqrt_mul (hM i k), show K (i, k) (j, l) = Ωd i j k l from rfl]; ring
    have hAB_nn : ∀ i k, 0 ≤ A i k * B i k := fun i k ↦
      mul_nonneg (hAB.nonneg_left i k) (hAB.nonneg_right i k)
    have hAB'_nn : ∀ i k, 0 ≤ A' i k * B' i k := fun i k ↦
      mul_nonneg (hAB'.nonneg_left i k) (hAB'.nonneg_right i k)
    have hnn : 0 ≤ (u - w) ⬝ᵥ K.mulVec (u - w) := by
      simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg (u - w)
    have hsym : Kᵀ = K := by ext p q; exact hPSD.isHermitian.apply p q
    have h11 : u ⬝ᵥ K.mulVec u = discreteCCOTObjective Ωd A B A B := hprod_eq hAB_nn
    have h22 : w ⬝ᵥ K.mulVec w = discreteCCOTObjective Ωd A' B' A' B' := hprod_eq hAB'_nn
    have h12 : u ⬝ᵥ K.mulVec w = discreteCCOTObjective Ωd A B A' B' := hprod_eq hAB_nn
    have h21 : w ⬝ᵥ K.mulVec u = discreteCCOTObjective Ωd A B A' B' := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsym]
      exact h12
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, h11, h22, h12, h21]
      at hnn
    have h1 := hmax A B A B hAB hAB; have h2 := hmax A' B' A' B' hAB' hAB'
    exact ⟨by linarith, by linarith⟩
  obtain ⟨_, A₀, B₀, A₀', B₀', hAB₀, hAB₀', hmax₀, _, hform₀, _⟩ :=
    ccotDist_sq_eq_min_discrete hδ hΩ NX.toHypernetwork NY.toHypernetwork hx hy hx hy ha hb ha hb
      hμX hμY hμX hμY
  have hdiag₀ := hopt_diag hAB₀ hAB₀' hmax₀
  obtain ⟨hg₀, _, hobj_le⟩ := discreteCCOTObjective_le_prodHellinger hx hy hx hy a b a b
    hμX hμY hμX hμY x₀ y₀ x₀ y₀ hAB₀ hAB₀ (measurable_cgwDistortionKernel δ NX NY hΩ)
    (fun q ↦ by rw [cgwDistortionKernel_apply]; exact hΩ.nonneg _)
  have hΩd_eq : (fun i j k l ↦ cgwDistortionKernel δ Ω NX NY ((x i, y k), (x j, y l))) = Ωd := by
    ext i j k l; rw [cgwDistortionKernel_apply]; rfl
  have hcgw_le : cgwDist δ Ω NX NY ^ 2 ≤ ccotDist δ Ω NX.toHypernetwork NY.toHypernetwork ^ 2 := by
    refine (cgwDist_sq_le_cgwLoss δ Ω hg₀).trans ?_
    rw [cgwLoss_eq_prodHellingerPairing δ hΩ hg₀, hform₀]
    change 4 * δ ^ 2 * (NX.μ.real Set.univ ^ 2 + NY.μ.real Set.univ ^ 2) -
        8 * δ ^ 2 * prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) _ _ _ _ ≤
      4 * δ ^ 2 * (NX.μ.real Set.univ * NX.μ.real Set.univ +
        NY.μ.real Set.univ * NY.μ.real Set.univ - 2 * discreteCCOTObjective Ωd A₀ B₀ A₀' B₀')
    rw [← sq, ← sq, ← hdiag₀.1]; have h4 : 0 ≤ 4 * δ ^ 2 := by positivity
    rw [hΩd_eq] at hobj_le; nlinarith
  have heq_sq := le_antisymm hle_sq hcgw_le
  refine ⟨by rw [← Real.sqrt_sq (ccotDist_nonneg δ Ω _ _),
      ← Real.sqrt_sq (cgwDist_nonneg δ Ω NX NY), heq_sq], heq_sq,
    fun {A B A' B'} hAB hAB' hmax ↦ ?_⟩
  have hd := hopt_diag hAB hAB' hmax
  have heq_obj : discreteCCOTObjective Ωd A B A' B' = discreteCCOTObjective Ωd A₀ B₀ A₀' B₀' :=
    le_antisymm (hmax₀ A B A' B' hAB hAB') (hmax A₀ B₀ A₀' B₀' hAB₀ hAB₀')
  have hmX : NX.μ.real Set.univ = ∑ i, a i := hμX ▸ real_univ_dirac_sum x a ha
  have hmY : NY.μ.real Set.univ = ∑ k, b k := hμY ▸ real_univ_dirac_sum y b hb
  refine ⟨hd.1, hd.2, ?_⟩
  rw [← heq_sq, hform₀, discreteCCOTLoss_def, ← hmX, ← hmY, ← heq_obj, hd.1]; rfl

end Papers.arxiv_2508_10888
