module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions of inhomogeneous
   linear difference equations using Green's functions", arXiv:2503.19231v1,
   https://arxiv.org/abs/2503.19231v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19231.ConstantCoefficients

/-!
# Sections 5–7: Worked Examples of Discrete Green's Functions

This module formalizes Sections 5, 6, and 7 (Examples #1, #2, and #3, lines 495–706) of
S. R. Mane, "Solutions of inhomogeneous linear difference equations using Green's functions"
(`arXiv:2503.19231v1`), verifying the particular solutions both by direct substitution and via the
retarded and advanced discrete Green's functions under standard Lean axioms.

## Main declarations

* Section 5 (Example #1, repeated root with resonant forcing $r(n) = n$): `ex1Coeffs`,
  `ex1Forcing`, `ex1_charPoly`, `ex1_homSol_linear_iff`, `ex1_canonBasis_eq`,
  `ex1_forcing_resonant`, `ex1PartSol`, `ex1PartSol_direct_sol`, `ex1_retarded_derivation`,
  `ex1_advanced_derivation`, `ex1_green_full_sol`.
* Section 6 (Example #2, repeated root with nonresonant forcing $r(n) = 2^n$): `ex2Forcing`,
  `ex2_forcing_nonresonant`, `ex2PartSol`, `ex2PartSol_closed_form`, `ex2PartSol_direct_sol`,
  `ex2_retarded_derivation`, `ex2_advanced_derivation`, `ex2_green_full_sol`.
* Section 7 (Example #3, variable coefficients with noncanonical basis and $r(n) = 3$):
  `ex3_basis_not_canon`, `ex3_forcing_resonant`, `ex3PartSol`, `ex3PartSol_direct_sol`,
  `retardedGreen_ex3Basis`, `ex3S1`, `ex3_S1_eval`, `ex3S2`, `ex3_S2_eval`,
  `ex3_retarded_derivation`, `advancedGreen_ex3Basis`, `ex3S3`, `ex3_S3_eval`, `ex3S4`,
  `ex3_S4_eval`, `ex3_advanced_derivation`, `ex3_green_full_sol`, `ex3_charZero_field`.

## Source correspondence

All declarations live in `Papers.arxiv_2503_19231` and map 1-to-1 to `arXiv:2503.19231v1`:
* Section 5 (`\label{sec:ex1}`, L495–540):
  `ex1Coeffs`, `ex1Forcing`, `ex1_charPoly`, `ex1_homSol_linear_iff`, `ex1_canonBasis_eq`,
  `ex1_forcing_resonant`, `ex1PartSol`, `ex1PartSol_direct_sol`,
  `ex1_retarded_derivation` (L523–526), `ex1_advanced_derivation` (L533–537),
  `ex1_green_full_sol`.
* Section 6 (`\label{sec:ex2}`, L544–584):
  `ex2Forcing`, `ex2_forcing_nonresonant`, `ex2PartSol`, `ex2PartSol_closed_form`,
  `ex2PartSol_direct_sol`, `ex2_retarded_derivation` (L567–570),
  `ex2_advanced_derivation` (L577–582), `ex2_green_full_sol`.
* Section 7 (`\label{sec:ex3}`, L588–706):
  `ex3_basis_not_canon`, `ex3_forcing_resonant`, `ex3PartSol`, `ex3PartSol_direct_sol`,
  `retardedGreen_ex3Basis` (L622–628), `ex3S1`/`ex3_S1_eval` (L632–635),
  `ex3S2`/`ex3_S2_eval` (L641–645), `ex3_retarded_derivation` (L616–654),
  `advancedGreen_ex3Basis` (L662–667), `ex3S3`/`ex3_S3_eval` (L679–682),
  `ex3S4`/`ex3_S4_eval` (L688–693), `ex3_advanced_derivation` (L661–702),
  `ex3_green_full_sol`, `ex3_charZero_field`.

## Formalization Notes

Four prose notation slips in `arXiv:2503.19231v1` Sections 6–7 are handled silently in the
formal statements by using the equations' actual definitions:
* Line 551 (Section 6): writes $r(n) = 1/n$ in prose where `\label{eq:ex2}` (L548) and
  L545, L560–570 use $r(n) = 2^n$ (`ex2Forcing`).
* Line 577 (Section 6): writes $B_d(-i)$ instead of $B_1(-i)$ ($B_{d - 1}(-i)$ for $d = 2$;
  line 578 evaluates $B_1(-i) = -i$).
* Line 669 (Section 7): writes $P_a(n) = \sum_{m=n}^{-1} G_r(n, m) r(m)$ instead of
  $P_a(n) = \sum_{m=n}^{-1} G_a(n, m) r(m + 2)$ (line 671 evaluates $G_a(n, m) \cdot 3$).
* Line 699 (Section 7): writes $P_r(n)$ on the left-hand side instead of $P_a(n)$ for the
  advanced particular solution when $n \le -1$.
-/

public section

namespace Papers.arxiv_2503_19231

open LinearDifference

/-! ### Section 5: Example #1 (`f(n) = 2f(n - 1) - f(n - 2) + n`) -/

section Example1

/-- Coefficient vector `![-1, 2]` for the constant-coefficient recurrence
$f(n) = 2 f(n - 1) - f(n - 2) + r(n)$. -/
def ex1Coeffs (K : Type*) [CommRing K] : Fin 2 → K := ![-1, 2]

theorem ex1Coeffs_def (K : Type*) [CommRing K] : ex1Coeffs K = ![-1, 2] := by rfl

@[simp, grind =] theorem ex1Coeffs_apply_zero (K : Type*) [CommRing K] :
    ex1Coeffs K 0 = -1 := by rfl

@[simp, grind =] theorem ex1Coeffs_apply_one (K : Type*) [CommRing K] :
    ex1Coeffs K 1 = 2 := by rfl

/-- The trailing coefficient $a_0 = -1$ of `ex1Coeffs K` is nonzero over any field `K`. -/
theorem ex1Coeffs_zero_ne_zero {K : Type*} [Field K] : ex1Coeffs K ⟨0, by omega⟩ ≠ 0 := by
  simp

/-- Inhomogeneous forcing term $r(n) = n$ for Example #1. -/
def ex1Forcing (K : Type*) [CommRing K] (n : ℤ) : K := (n : K)

theorem ex1Forcing_def (K : Type*) [CommRing K] : ex1Forcing K = fun n : ℤ ↦ (n : K) := by rfl

@[simp, grind =] theorem ex1Forcing_apply (K : Type*) [CommRing K] (n : ℤ) :
    ex1Forcing K n = (n : K) := by rfl

/-- Characteristic polynomial $z^2 - 2z + 1 = (z - 1)^2$ for Example #1. -/
theorem ex1_charPoly {K : Type*} [CommRing K] :
    (⟨2, ex1Coeffs K⟩ : LinearRecurrence K).charPoly = (Polynomial.X - 1) ^ 2 := by
  rw [LinearRecurrence.charPoly, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, ex1Coeffs_apply_zero, ex1Coeffs_apply_one,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_neg, map_one, map_ofNat]
  ring

private lemma evalOp_ex1Coeffs_eq {K : Type*} [Field K] (f : ℤ → K) (k : ℤ) :
    evalOp 2 (constCoeffs 2 (ex1Coeffs K)) f k = f k - 2 * f (k - 1) + f (k - 2) := by
  rw [evalOp_constCoeffs_eq, Fin.sum_univ_two]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, Fin.val_one, Nat.cast_one]
  change f k - (ex1Coeffs K 1 * f (k - 1) + ex1Coeffs K 0 * f (k - 2)) = _
  rw [ex1Coeffs_apply_one, ex1Coeffs_apply_zero]; ring

/-- General homogeneous solution $f(n) = u + v n$ of $f(n) - 2 f(n - 1) + f(n - 2) = 0$. -/
theorem ex1_homSol_linear_iff {K : Type*} [Field K] (f : ℤ → K) :
    IsHomSol 2 (constCoeffs 2 (ex1Coeffs K)) f ↔
      ∃ u v : K, ∀ n : ℤ, f n = u + v * (n : K) := by
  constructor
  · intro hf
    refine ⟨f 0, f 1 - f 0, fun n ↦ ?_⟩
    let g : ℤ → K := fun k ↦ f 0 + (f 1 - f 0) * (k : K)
    have hg : IsHomSol 2 (constCoeffs 2 (ex1Coeffs K)) g := fun k ↦ by
      rw [evalOp_ex1Coeffs_eq]; dsimp only [g]; push_cast; ring
    have hc0 := constCoeffs_zero_ne_zero 2 (ex1Coeffs K)
    have hcd := constCoeffs_last_ne_zero (by omega : 0 < 2) (ex1Coeffs_zero_ne_zero (K := K))
    exact congrFun (eq_of_isInhomSol_eqOn hc0 hcd hf hg 0 fun i ↦ by
      rw [zero_add]; fin_cases i <;> simp [g]) n
  · rintro ⟨u, v, hfv⟩ k
    rw [evalOp_ex1Coeffs_eq, hfv k, hfv (k - 1), hfv (k - 2)]; push_cast; ring

/-- Explicit formulas $B_0(n) = 1 - n$ and $B_1(n) = n$ for the canonical basis solutions in
Examples #1 and #2. -/
theorem ex1_canonBasis_eq {K : Type*} [Field K] (n : ℤ) :
    canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨0, by omega⟩ n = 1 - (n : K) ∧
      canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨1, by omega⟩ n = (n : K) := by
  have hc0 := constCoeffs_zero_ne_zero 2 (ex1Coeffs K)
  have hcd := constCoeffs_last_ne_zero (by omega : 0 < 2) (ex1Coeffs_zero_ne_zero (K := K))
  have hB0 := (ex1_homSol_linear_iff (fun k : ℤ ↦ 1 - (k : K))).mpr ⟨1, -1, fun k ↦ by ring⟩
  have hB1 := (ex1_homSol_linear_iff (fun k : ℤ ↦ (k : K))).mpr ⟨0, 1, fun k ↦ by ring⟩
  have heq0 := eq_of_isInhomSol_eqOn hc0 hcd (isHomSol_canonBasis hc0 hcd ⟨0, by omega⟩) hB0 0
    fun i ↦ by rw [zero_add, canonBasis_apply_fin]; fin_cases i <;> simp
  have heq1 := eq_of_isInhomSol_eqOn hc0 hcd (isHomSol_canonBasis hc0 hcd ⟨1, by omega⟩) hB1 0
    fun i ↦ by rw [zero_add, canonBasis_apply_fin]; fin_cases i <;> simp
  exact ⟨congrFun heq0 n, congrFun heq1 n⟩

/-- Resonance in Example #1: the forcing term $r(n) = n$ coincides with the canonical homogeneous
basis solution $B_1(n)$. -/
theorem ex1_forcing_resonant {K : Type*} [Field K] :
    ex1Forcing K = canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨1, by omega⟩ :=
  funext fun n ↦ by rw [ex1Forcing_apply, (ex1_canonBasis_eq n).2]

/-- Closed-form driven particular solution $P(n) = \frac{1}{6} n(n - 1)(n + 4)$ for Example #1. -/
def ex1PartSol (K : Type*) [Field K] (n : ℤ) : K :=
  (n : K) * ((n : K) - 1) * ((n : K) + 4) / 6

theorem ex1PartSol_def (K : Type*) [Field K] :
    ex1PartSol K = fun n : ℤ ↦ (n : K) * ((n : K) - 1) * ((n : K) + 4) / 6 := by rfl

@[simp, grind =] theorem ex1PartSol_apply (K : Type*) [Field K] (n : ℤ) :
    ex1PartSol K n = (n : K) * ((n : K) - 1) * ((n : K) + 4) / 6 := by rfl

/-- Direct substitution verification of `ex1PartSol` for `\label{eq:ex1}` and
`\label{eq:sol_ex1}`: $P(0) = P(1) = 0$ and $P(n) - 2 P(n - 1) + P(n - 2) = n$ everywhere on
`ℤ`. -/
theorem ex1PartSol_direct_sol {K : Type*} [Field K] [CharZero K] :
    ex1PartSol K 0 = 0 ∧ ex1PartSol K 1 = 0 ∧
      (∀ n : ℤ, ex1PartSol K n - 2 * ex1PartSol K (n - 1) + ex1PartSol K (n - 2) = (n : K)) ∧
      IsInhomSol 2 (constCoeffs 2 (ex1Coeffs K)) (ex1Forcing K) (ex1PartSol K) := by
  have hsub : ∀ n : ℤ,
      ex1PartSol K n - 2 * ex1PartSol K (n - 1) + ex1PartSol K (n - 2) = (n : K) := fun n ↦ by
    simp only [ex1PartSol_apply, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
    have h6 : (6 : K) ≠ 0 := by norm_num
    field_simp; ring
  exact ⟨by simp, by simp, hsub, fun n ↦ by rw [evalOp_ex1Coeffs_eq, ex1Forcing_apply, hsub n]⟩

private lemma sum_Icc_int_step {K : Type*} [Field K] {a m : ℤ} (ham : a ≤ m) (g : ℤ → K) :
    ∑ i ∈ Finset.Icc a (m + 1), g i = (∑ i ∈ Finset.Icc a m, g i) + g (m + 1) := by
  have hins : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_zero_add_one {K : Type*} [Field K] [CharZero K] {m : ℤ} (hm : 0 ≤ m) :
    ∑ i ∈ Finset.Icc (0 : ℤ) m, ((i : K) + 1) = ((m : K) + 1) * ((m : K) + 2) / 2 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = (d : ℤ) := ⟨m.toNat, by omega⟩
  clear hm; induction d with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
      sum_Icc_int_step (by omega : (0 : ℤ) ≤ (k : ℤ)), ih]; push_cast; ring

private lemma sum_Icc_zero_mul_add_one {K : Type*} [Field K] [CharZero K] {m : ℤ} (hm : 0 ≤ m) :
    ∑ i ∈ Finset.Icc (0 : ℤ) m, (i : K) * ((i : K) + 1) =
      (m : K) * ((m : K) + 1) * ((m : K) + 2) / 3 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = (d : ℤ) := ⟨m.toNat, by omega⟩
  clear hm; induction d with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
      sum_Icc_int_step (by omega : (0 : ℤ) ≤ (k : ℤ)), ih]; push_cast; ring

private lemma sum_Icc_one_id {K : Type*} [Field K] [CharZero K] {m : ℤ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc (1 : ℤ) m, (i : K) = (m : K) * ((m : K) + 1) / 2 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = 1 + (d : ℤ) := ⟨(m - 1).toNat, by omega⟩
  clear hm; induction d with
  | zero => simp
  | succ k ih =>
    rw [show 1 + ((k + 1 : ℕ) : ℤ) = (1 + (k : ℤ)) + 1 by omega,
      sum_Icc_int_step (by omega : (1 : ℤ) ≤ 1 + (k : ℤ)), ih]; push_cast; ring

private lemma sum_Icc_one_mul_add_one {K : Type*} [Field K] [CharZero K] {m : ℤ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc (1 : ℤ) m, (i : K) * ((i : K) + 1) =
      (m : K) * ((m : K) + 1) * ((m : K) + 2) / 3 := by
  have hins : Finset.Icc (0 : ℤ) m = insert 0 (Finset.Icc (1 : ℤ) m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hs := sum_Icc_zero_mul_add_one (K := K) (by omega : 0 ≤ m)
  rw [hins, Finset.sum_insert (by simp), Int.cast_zero, zero_mul, zero_add] at hs
  exact hs

/-- Step-by-step retarded Green's function derivation of Example #1 for `2 ≤ n` (L523–526). -/
theorem ex1_retarded_derivation {K : Type*} [Field K] [CharZero K] (n : ℤ) (hn : 2 ≤ n) :
    let B₁ := canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨1, by omega⟩
    retardedParticular 2 (canonBasis 2 (constCoeffs 2 (ex1Coeffs K)))
        (constCoeffs 2 (ex1Coeffs K) 0) (ex1Forcing K) n =
      ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), ex1Forcing K (n - i) * B₁ (1 + i) ∧
    ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), ex1Forcing K (n - i) * B₁ (1 + i) =
      ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), ((n : K) - (i : K)) * ((i : K) + 1) ∧
    ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), ((n : K) - (i : K)) * ((i : K) + 1) =
      (n : K) ^ 2 * ((n : K) - 1) / 2 - (n : K) * ((n : K) - 1) * ((n : K) - 2) / 3 ∧
    (n : K) ^ 2 * ((n : K) - 1) / 2 - (n : K) * ((n : K) - 1) * ((n : K) - 2) / 3 =
      ex1PartSol K n := by
  intro B₁
  have hc0 := constCoeffs_zero_ne_zero 2 (ex1Coeffs K)
  have hcd := constCoeffs_last_ne_zero (by omega : 0 < 2) (ex1Coeffs_zero_ne_zero (K := K))
  refine ⟨?_, ?_, ?_, by rw [ex1PartSol_apply]; ring⟩
  · rw [retardedParticular_eq_wolfram_sum le_rfl ex1Coeffs_zero_ne_zero
      (isHomSol_canonBasis hc0 hcd) (linearIndependent_canonBasis hc0 hcd)]; rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBi : B₁ (1 + i) = (i : K) + 1 := by
      dsimp only [B₁]; rw [(ex1_canonBasis_eq (1 + i)).2]; push_cast; ring
    rw [ex1Forcing_apply, Int.cast_sub, hBi]
  · have hsplit : ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), ((n : K) - (i : K)) * ((i : K) + 1) =
        (n : K) * ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), ((i : K) + 1) -
          ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), (i : K) * ((i : K) + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hsplit, sum_Icc_zero_add_one (by omega), sum_Icc_zero_mul_add_one (by omega)]
    push_cast; ring

/-- Step-by-step advanced Green's function derivation of Example #1 for `n < 0` (L533–537). -/
theorem ex1_advanced_derivation {K : Type*} [Field K] [CharZero K] (n : ℤ) (hn : n < 0) :
    let B₁ := canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨1, by omega⟩
    advancedParticular 2 (canonBasis 2 (constCoeffs 2 (ex1Coeffs K)))
        (constCoeffs 2 (ex1Coeffs K) (Fin.last 2)) (ex1Forcing K) n =
      -∑ i ∈ Finset.Icc (1 : ℤ) (-n), ex1Forcing K (n + 1 + i) * B₁ (-i) ∧
    -∑ i ∈ Finset.Icc (1 : ℤ) (-n), ex1Forcing K (n + 1 + i) * B₁ (-i) =
      ∑ i ∈ Finset.Icc (1 : ℤ) (-n), ((n : K) + 1 + (i : K)) * (i : K) ∧
    ∑ i ∈ Finset.Icc (1 : ℤ) (-n), ((n : K) + 1 + (i : K)) * (i : K) =
      (n : K) * (-(n : K)) * (-(n : K) + 1) / 2 +
        (-(n : K)) * (-(n : K) + 1) * (-(n : K) + 2) / 3 ∧
    (n : K) * (-(n : K)) * (-(n : K) + 1) / 2 +
        (-(n : K)) * (-(n : K) + 1) * (-(n : K) + 2) / 3 =
      (n : K) ^ 2 * ((n : K) - 1) / 2 - (n : K) * ((n : K) - 1) * ((n : K) - 2) / 3 ∧
    (n : K) ^ 2 * ((n : K) - 1) / 2 - (n : K) * ((n : K) - 1) * ((n : K) - 2) / 3 =
      ex1PartSol K n := by
  intro B₁
  have hc0 := constCoeffs_zero_ne_zero 2 (ex1Coeffs K)
  have hcd := constCoeffs_last_ne_zero (by omega : 0 < 2) (ex1Coeffs_zero_ne_zero (K := K))
  refine ⟨?_, ?_, ?_, by ring, by rw [ex1PartSol_apply]; ring⟩
  · rw [advancedParticular_eq_wolfram_sum le_rfl ex1Coeffs_zero_ne_zero
      (isHomSol_canonBasis hc0 hcd) (linearIndependent_canonBasis hc0 hcd)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show n + ((2 : ℕ) : ℤ) + i - 1 = n + 1 + i by omega]
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBi : B₁ (-i) = -(i : K) := by
      dsimp only [B₁]; rw [(ex1_canonBasis_eq (-i)).2, Int.cast_neg]
    rw [ex1Forcing_apply, hBi]; push_cast; ring
  · have hsplit : ∑ i ∈ Finset.Icc (1 : ℤ) (-n), ((n : K) + 1 + (i : K)) * (i : K) =
        (n : K) * ∑ i ∈ Finset.Icc (1 : ℤ) (-n), (i : K) +
          ∑ i ∈ Finset.Icc (1 : ℤ) (-n), (i : K) * ((i : K) + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hsplit, sum_Icc_one_id (by omega), sum_Icc_one_mul_add_one (by omega), Int.cast_neg]
    ring

/-- Global agreement of `greenParticular` and `wolframSol` with `ex1PartSol K` across all `n : ℤ`.
-/
theorem ex1_green_full_sol {K : Type*} [Field K] [CharZero K] (n : ℤ) :
    greenParticular 2 (canonBasis 2 (constCoeffs 2 (ex1Coeffs K)))
        (constCoeffs 2 (ex1Coeffs K) 0) (constCoeffs 2 (ex1Coeffs K) (Fin.last 2))
        (ex1Forcing K) n = ex1PartSol K n ∧
      wolframSol (le_rfl : 2 ≤ 2) (ex1Coeffs K) 0 (ex1Forcing K) n = ex1PartSol K n := by
  have hc0 := constCoeffs_zero_ne_zero 2 (ex1Coeffs K)
  have hcd := constCoeffs_last_ne_zero (by omega : 0 < 2) (ex1Coeffs_zero_ne_zero (K := K))
  have hgp : greenParticular 2 (canonBasis 2 (constCoeffs 2 (ex1Coeffs K)))
      (constCoeffs 2 (ex1Coeffs K) 0) (constCoeffs 2 (ex1Coeffs K) (Fin.last 2))
      (ex1Forcing K) n = ex1PartSol K n := by
    rw [greenParticular_def]
    by_cases hn0 : n < 0
    · rw [retardedParticular_of_lt _ _ _ _ (by omega), zero_add]
      have hd := ex1_advanced_derivation (K := K) n hn0
      exact hd.1.trans (hd.2.1.trans (hd.2.2.1.trans (hd.2.2.2.1.trans hd.2.2.2.2)))
    · by_cases hn2 : n < 2
      · rw [retardedParticular_of_lt _ _ _ _ hn2,
          advancedParticular_of_nonneg _ _ _ _ (by omega), add_zero]
        have hn01 : n = 0 ∨ n = 1 := by omega
        rcases hn01 with rfl | rfl <;> simp
      · rw [advancedParticular_of_nonneg _ _ _ _ (by omega), add_zero]
        have hd := ex1_retarded_derivation (K := K) n (by omega)
        exact hd.1.trans (hd.2.1.trans (hd.2.2.1.trans hd.2.2.2))
  refine ⟨hgp, ?_⟩
  have hws := congrFun (wolfram_full_solution_solves (le_rfl : 2 ≤ 2)
    (ex1Coeffs_zero_ne_zero (K := K)) (isHomSol_canonBasis hc0 hcd)
    (linearIndependent_canonBasis hc0 hcd) 0 (ex1Forcing K)).1 n
  rw [hws, greenFullSol_def, show complementarySol 2 (constCoeffs 2 (ex1Coeffs K)) 0 n = 0 by
    rw [complementarySol_apply]; simp, zero_add, hgp]

end Example1

/-! ### Section 6: Example #2 (`f(n) = 2f(n - 1) - f(n - 2) + 2^n`) -/

section Example2

/-- Inhomogeneous forcing term $r(n) = 2^n$ for Example #2. -/
def ex2Forcing (K : Type*) [Field K] (n : ℤ) : K := (2 : K) ^ n

theorem ex2Forcing_def (K : Type*) [Field K] : ex2Forcing K = fun n : ℤ ↦ (2 : K) ^ n := by rfl

@[simp, grind =] theorem ex2Forcing_apply (K : Type*) [Field K] (n : ℤ) :
    ex2Forcing K n = (2 : K) ^ n := by rfl

/-- Nonresonance in Example #2: $r(n) = 2^n$ does not solve the homogeneous equation
$f(n) - 2 f(n - 1) + f(n - 2) = 0$. -/
theorem ex2_forcing_nonresonant {K : Type*} [Field K] [CharZero K] :
    ¬ IsHomSol 2 (constCoeffs 2 (ex1Coeffs K)) (ex2Forcing K) := by
  intro hhom; have h2 := hhom 2
  rw [evalOp_ex1Coeffs_eq] at h2
  simp only [ex2Forcing_apply] at h2
  norm_num at h2

/-- Driven particular solution $P(n) = 2^{n + 2} - 4 B_0(n) - 8 B_1(n)$ for Example #2. -/
def ex2PartSol (K : Type*) [Field K] (n : ℤ) : K :=
  (2 : K) ^ (n + 2) - 4 * canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨0, by omega⟩ n -
    8 * canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨1, by omega⟩ n

theorem ex2PartSol_def (K : Type*) [Field K] :
    ex2PartSol K = fun n : ℤ ↦
      (2 : K) ^ (n + 2) - 4 * canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨0, by omega⟩ n -
        8 * canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨1, by omega⟩ n := by rfl

@[simp, grind =] theorem ex2PartSol_apply (K : Type*) [Field K] (n : ℤ) :
    ex2PartSol K n =
      (2 : K) ^ (n + 2) - 4 * canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨0, by omega⟩ n -
        8 * canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨1, by omega⟩ n := by rfl

/-- Closed-form identity $P(n) = 2^{n + 2} - 4 - 4 n$ from `\label{eq:sol_ex2}`. -/
theorem ex2PartSol_closed_form {K : Type*} [Field K] (n : ℤ) :
    ex2PartSol K n = (2 : K) ^ (n + 2) - 4 - 4 * (n : K) := by
  rw [ex2PartSol_apply, (ex1_canonBasis_eq n).1, (ex1_canonBasis_eq n).2]; ring

/-- Direct substitution verification of `ex2PartSol` for `\label{eq:ex2}` and
`\label{eq:sol_ex2}`: $P(0) = P(1) = 0$, $2^{n + 2} - 2 \cdot 2^{n + 1} + 2^n = 2^n$, and
`ex2PartSol K` solves `IsInhomSol 2 (constCoeffs 2 (ex1Coeffs K)) (ex2Forcing K)` across `ℤ`. -/
theorem ex2PartSol_direct_sol {K : Type*} [Field K] [CharZero K] :
    ex2PartSol K 0 = 0 ∧ ex2PartSol K 1 = 0 ∧
      (∀ n : ℤ, (2 : K) ^ (n + 2) - 2 * (2 : K) ^ (n + 1) + (2 : K) ^ n = (2 : K) ^ n) ∧
      IsInhomSol 2 (constCoeffs 2 (ex1Coeffs K)) (ex2Forcing K) (ex2PartSol K) := by
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have hzpow : ∀ n : ℤ,
      (2 : K) ^ (n + 2) - 2 * (2 : K) ^ (n + 1) + (2 : K) ^ n = (2 : K) ^ n := fun n ↦ by
    rw [show n + 2 = n + (2 : ℤ) from rfl, zpow_add₀ h2ne,
      show n + 1 = n + (1 : ℤ) from rfl, zpow_add₀ h2ne, zpow_one]; norm_num; ring
  refine ⟨by rw [ex2PartSol_closed_form]; norm_num, by rw [ex2PartSol_closed_form]; norm_num,
    hzpow, fun n ↦ ?_⟩
  rw [evalOp_ex1Coeffs_eq, ex2Forcing_apply, ex2PartSol_closed_form, ex2PartSol_closed_form,
    ex2PartSol_closed_form, show (n - 1 : ℤ) + 2 = n + 1 by omega,
    show (n - 2 : ℤ) + 2 = n by omega]
  have hlin : (2 : K) ^ (n + 2) - 4 - 4 * (n : K) -
      2 * ((2 : K) ^ (n + 1) - 4 - 4 * ((n - 1 : ℤ) : K)) +
      ((2 : K) ^ n - 4 - 4 * ((n - 2 : ℤ) : K)) =
      (2 : K) ^ (n + 2) - 2 * (2 : K) ^ (n + 1) + (2 : K) ^ n := by push_cast; ring
  rw [hlin, hzpow n]

private lemma sum_Icc_zero_two_pow_mul {K : Type*} [Field K] [CharZero K] {n : ℤ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), (2 : K) ^ (n - i) * ((i : K) + 1) =
      (2 : K) ^ (n + 2) - 4 * (n : K) - 4 := by
  have h2ne : (2 : K) ≠ 0 := by norm_num
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = 2 + (d : ℤ) := ⟨(n - 2).toNat, by omega⟩
  clear hn; induction d with
  | zero => simp; norm_num
  | succ k ih =>
    rw [show 2 + ((k + 1 : ℕ) : ℤ) - 2 = (2 + (k : ℤ) - 2) + 1 by omega,
      sum_Icc_int_step (by omega : (0 : ℤ) ≤ 2 + (k : ℤ) - 2)]
    have hterm : ∑ i ∈ Finset.Icc (0 : ℤ) (2 + (k : ℤ) - 2),
        (2 : K) ^ (2 + ((k + 1 : ℕ) : ℤ) - i) * ((i : K) + 1) =
        2 * ∑ i ∈ Finset.Icc (0 : ℤ) (2 + (k : ℤ) - 2),
          (2 : K) ^ (2 + (k : ℤ) - i) * ((i : K) + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show 2 + ((k + 1 : ℕ) : ℤ) - i = 1 + (2 + (k : ℤ) - i) by omega,
        zpow_add₀ h2ne, zpow_one]; ring
    have hpow : (2 : K) ^ (2 + ((k + 1 : ℕ) : ℤ) + 2) =
        2 * (2 : K) ^ (2 + (k : ℤ) + 2) := by
      rw [show 2 + ((k + 1 : ℕ) : ℤ) + 2 = 1 + (2 + (k : ℤ) + 2) by omega,
        zpow_add₀ h2ne, zpow_one]
    rw [hterm, ih, hpow, show 2 + ((k + 1 : ℕ) : ℤ) - (2 + (k : ℤ) - 2 + 1) = (2 : ℤ) by omega]
    push_cast; norm_num; ring

private lemma sum_Icc_one_two_pow_mul {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), (2 : K) ^ (i - 1) * (i : K) =
      (2 : K) ^ k * (k : K) - (2 : K) ^ k + 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ p =>
      rw [show ((p + 1 + 1 : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) + 1 by omega,
        sum_Icc_int_step (by omega : (1 : ℤ) ≤ ((p + 1 : ℕ) : ℤ)), ih,
        show ((p + 1 : ℕ) : ℤ) + 1 - 1 = ((p + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      push_cast; ring

/-- Step-by-step retarded Green's function derivation of Example #2 for `2 ≤ n` (L567–570). -/
theorem ex2_retarded_derivation {K : Type*} [Field K] [CharZero K] (n : ℤ) (hn : 2 ≤ n) :
    let B₁ := canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨1, by omega⟩
    retardedParticular 2 (canonBasis 2 (constCoeffs 2 (ex1Coeffs K)))
        (constCoeffs 2 (ex1Coeffs K) 0) (ex2Forcing K) n =
      ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), ex2Forcing K (n - i) * B₁ (1 + i) ∧
    ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), ex2Forcing K (n - i) * B₁ (1 + i) =
      ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), (2 : K) ^ (n - i) * ((i : K) + 1) ∧
    ∑ i ∈ Finset.Icc (0 : ℤ) (n - 2), (2 : K) ^ (n - i) * ((i : K) + 1) =
      (2 : K) ^ n * (2 - (n : K) / (2 : K) ^ (n - 2)) + (2 : K) ^ (n + 1) - 4 ∧
    (2 : K) ^ n * (2 - (n : K) / (2 : K) ^ (n - 2)) + (2 : K) ^ (n + 1) - 4 =
      (2 : K) ^ (n + 2) - 4 * (n : K) - 4 ∧
    (2 : K) ^ (n + 2) - 4 * (n : K) - 4 = ex2PartSol K n := by
  intro B₁
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have hc0 := constCoeffs_zero_ne_zero 2 (ex1Coeffs K)
  have hcd := constCoeffs_last_ne_zero (by omega : 0 < 2) (ex1Coeffs_zero_ne_zero (K := K))
  have hmid : (2 : K) ^ n * (2 - (n : K) / (2 : K) ^ (n - 2)) + (2 : K) ^ (n + 1) - 4 =
      (2 : K) ^ (n + 2) - 4 * (n : K) - 4 := by
    have hdiv : (2 : K) ^ n / (2 : K) ^ (n - 2) = 4 := by
      rw [← zpow_sub₀ h2ne, show n - (n - 2) = (2 : ℤ) by omega]; norm_num
    have hn1 : (2 : K) ^ (n + 1) = 2 * (2 : K) ^ n := by
      rw [show n + 1 = 1 + n by omega, zpow_add₀ h2ne, zpow_one]
    have hn2 : (2 : K) ^ (n + 2) = 4 * (2 : K) ^ n := by
      rw [show n + 2 = 2 + n by omega, zpow_add₀ h2ne]; norm_num
    rw [mul_sub, ← mul_div_assoc, mul_div_right_comm, hdiv, hn1, hn2]; ring
  refine ⟨?_, ?_, (sum_Icc_zero_two_pow_mul hn).trans hmid.symm, hmid,
    by rw [ex2PartSol_closed_form]; ring⟩
  · rw [retardedParticular_eq_wolfram_sum le_rfl ex1Coeffs_zero_ne_zero
      (isHomSol_canonBasis hc0 hcd) (linearIndependent_canonBasis hc0 hcd)]; rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBi : B₁ (1 + i) = (i : K) + 1 := by
      dsimp only [B₁]; rw [(ex1_canonBasis_eq (1 + i)).2]; push_cast; ring
    rw [ex2Forcing_apply, hBi]

/-- Step-by-step advanced Green's function derivation of Example #2 for `n < 0` (L577–582). -/
theorem ex2_advanced_derivation {K : Type*} [Field K] [CharZero K] (n : ℤ) (hn : n < 0) :
    let B₁ := canonBasis 2 (constCoeffs 2 (ex1Coeffs K)) ⟨1, by omega⟩
    advancedParticular 2 (canonBasis 2 (constCoeffs 2 (ex1Coeffs K)))
        (constCoeffs 2 (ex1Coeffs K) (Fin.last 2)) (ex2Forcing K) n =
      -∑ i ∈ Finset.Icc (1 : ℤ) (n.natAbs : ℤ), ex2Forcing K (n + 1 + i) * B₁ (-i) ∧
    -∑ i ∈ Finset.Icc (1 : ℤ) (n.natAbs : ℤ), ex2Forcing K (n + 1 + i) * B₁ (-i) =
      ∑ i ∈ Finset.Icc (1 : ℤ) (n.natAbs : ℤ), (2 : K) ^ (n + 1 + i) * (i : K) ∧
    ∑ i ∈ Finset.Icc (1 : ℤ) (n.natAbs : ℤ), (2 : K) ^ (n + 1 + i) * (i : K) =
      (2 : K) ^ (n + 2) * ((2 : K) ^ n.natAbs * (n.natAbs : K) - (2 : K) ^ n.natAbs + 1) ∧
    (2 : K) ^ (n + 2) * ((2 : K) ^ n.natAbs * (n.natAbs : K) - (2 : K) ^ n.natAbs + 1) =
      (2 : K) ^ (n + 2) * (-(2 : K) ^ (-n) * (n : K) - (2 : K) ^ (-n) + 1) ∧
    (2 : K) ^ (n + 2) * (-(2 : K) ^ (-n) * (n : K) - (2 : K) ^ (-n) + 1) =
      (2 : K) ^ (n + 2) - 4 * (n : K) - 4 ∧
    (2 : K) ^ (n + 2) - 4 * (n : K) - 4 = ex2PartSol K n := by
  intro B₁
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have hc0 := constCoeffs_zero_ne_zero 2 (ex1Coeffs K)
  have hcd := constCoeffs_last_ne_zero (by omega : 0 < 2) (ex1Coeffs_zero_ne_zero (K := K))
  have hnat : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (le_of_lt hn)
  have hnatK : (n.natAbs : K) = -(n : K) := by
    have := congrArg (Int.cast : ℤ → K) hnat; simpa [Int.cast_neg] using this
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [ex2PartSol_closed_form]; ring⟩
  · rw [advancedParticular_eq_wolfram_sum le_rfl ex1Coeffs_zero_ne_zero
      (isHomSol_canonBasis hc0 hcd) (linearIndependent_canonBasis hc0 hcd), hnat]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show n + ((2 : ℕ) : ℤ) + i - 1 = n + 1 + i by omega]
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBi : B₁ (-i) = -(i : K) := by
      dsimp only [B₁]; rw [(ex1_canonBasis_eq (-i)).2, Int.cast_neg]
    rw [ex2Forcing_apply, hBi]; ring
  · have hfact : ∑ i ∈ Finset.Icc (1 : ℤ) (n.natAbs : ℤ), (2 : K) ^ (n + 1 + i) * (i : K) =
        (2 : K) ^ (n + 2) *
          ∑ i ∈ Finset.Icc (1 : ℤ) (n.natAbs : ℤ), (2 : K) ^ (i - 1) * (i : K) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← zpow_add₀ h2ne, show n + 2 + (i - 1) = n + 1 + i by omega]
    rw [hfact, sum_Icc_one_two_pow_mul n.natAbs]
  · rw [← zpow_natCast, hnat, hnatK]; ring
  · have hprod : (2 : K) ^ (n + 2) * (2 : K) ^ (-n) = 4 := by
      rw [← zpow_add₀ h2ne, show n + 2 + -n = (2 : ℤ) by omega]; norm_num
    calc
      (2 : K) ^ (n + 2) * (-(2 : K) ^ (-n) * (n : K) - (2 : K) ^ (-n) + 1) =
          -((2 : K) ^ (n + 2) * (2 : K) ^ (-n)) * (n : K) -
            (2 : K) ^ (n + 2) * (2 : K) ^ (-n) + (2 : K) ^ (n + 2) := by ring
      _ = -4 * (n : K) - 4 + (2 : K) ^ (n + 2) := by rw [hprod]
      _ = (2 : K) ^ (n + 2) - 4 * (n : K) - 4 := by ring

/-- Global agreement of `greenParticular` and `wolframSol` with `ex2PartSol K` across all `n : ℤ`.
-/
theorem ex2_green_full_sol {K : Type*} [Field K] [CharZero K] (n : ℤ) :
    greenParticular 2 (canonBasis 2 (constCoeffs 2 (ex1Coeffs K)))
        (constCoeffs 2 (ex1Coeffs K) 0) (constCoeffs 2 (ex1Coeffs K) (Fin.last 2))
        (ex2Forcing K) n = ex2PartSol K n ∧
      wolframSol (le_rfl : 2 ≤ 2) (ex1Coeffs K) 0 (ex2Forcing K) n = ex2PartSol K n := by
  have hc0 := constCoeffs_zero_ne_zero 2 (ex1Coeffs K)
  have hcd := constCoeffs_last_ne_zero (by omega : 0 < 2) (ex1Coeffs_zero_ne_zero (K := K))
  have hgp : greenParticular 2 (canonBasis 2 (constCoeffs 2 (ex1Coeffs K)))
      (constCoeffs 2 (ex1Coeffs K) 0) (constCoeffs 2 (ex1Coeffs K) (Fin.last 2))
      (ex2Forcing K) n = ex2PartSol K n := by
    rw [greenParticular_def]
    by_cases hn0 : n < 0
    · rw [retardedParticular_of_lt _ _ _ _ (by omega), zero_add]
      have hd := ex2_advanced_derivation (K := K) n hn0
      exact hd.1.trans (hd.2.1.trans (hd.2.2.1.trans
        (hd.2.2.2.1.trans (hd.2.2.2.2.1.trans hd.2.2.2.2.2))))
    · by_cases hn2 : n < 2
      · rw [retardedParticular_of_lt _ _ _ _ hn2,
          advancedParticular_of_nonneg _ _ _ _ (by omega), add_zero]
        have hn01 : n = 0 ∨ n = 1 := by omega
        rcases hn01 with rfl | rfl <;> rw [ex2PartSol_closed_form] <;> norm_num
      · rw [advancedParticular_of_nonneg _ _ _ _ (by omega), add_zero]
        have hd := ex2_retarded_derivation (K := K) n (by omega)
        exact hd.1.trans (hd.2.1.trans (hd.2.2.1.trans (hd.2.2.2.1.trans hd.2.2.2.2)))
  refine ⟨hgp, ?_⟩
  have hws := congrFun (wolfram_full_solution_solves (le_rfl : 2 ≤ 2)
    (ex1Coeffs_zero_ne_zero (K := K)) (isHomSol_canonBasis hc0 hcd)
    (linearIndependent_canonBasis hc0 hcd) 0 (ex2Forcing K)).1 n
  rw [hws, greenFullSol_def, show complementarySol 2 (constCoeffs 2 (ex1Coeffs K)) 0 n = 0 by
    rw [complementarySol_apply]; simp, zero_add, hgp]

end Example2

/-! ### Section 7: Example #3 (`(2n - 1)f(n) - 4n f(n - 1) + (2n + 1)f(n - 2) = 3`) -/

section Example3

/-- Noncanonicity witness for `ex3Basis`: $F_0(1) = 1 \ne 0$ and $F_1(0) = 1 \ne 0$,
whereas canonical basis solutions satisfy $B_0(1) = 0$ and $B_1(0) = 0$. -/
theorem ex3_basis_not_canon :
    ex3Basis 0 1 = 1 ∧ ex3Basis 0 1 ≠ 0 ∧ ex3Basis 1 0 = 1 ∧ ex3Basis 1 0 ≠ 0 := by simp

/-- Resonance in Example #3: the constant forcing term $r(n) = 3$ is a scalar multiple of the
homogeneous solution $F_0(n) = 1$. -/
theorem ex3_forcing_resonant : ∀ n : ℤ, (3 : ℚ) = 3 * ex3Basis 0 n := fun _ ↦ by simp

/-- Particular solution $P(n) = \frac{n(n - 1)}{2}$ for Example #3. -/
def ex3PartSol (n : ℤ) : ℚ := (n : ℚ) * ((n : ℚ) - 1) / 2

theorem ex3PartSol_def : ex3PartSol = fun n : ℤ ↦ (n : ℚ) * ((n : ℚ) - 1) / 2 := by rfl

@[simp, grind =] theorem ex3PartSol_apply (n : ℤ) :
    ex3PartSol n = (n : ℚ) * ((n : ℚ) - 1) / 2 := by rfl

/-- Direct substitution verification of `ex3PartSol` for `\label{eq:ex3}`: $P(0) = P(1) = 0$ and
$(2n - 1) P(n) - 4n P(n - 1) + (2n + 1) P(n - 2) = 3$ everywhere on `ℤ`. -/
theorem ex3PartSol_direct_sol :
    ex3PartSol 0 = 0 ∧ ex3PartSol 1 = 0 ∧
      (∀ n : ℤ, (2 * (n : ℚ) - 1) * ex3PartSol n - 4 * (n : ℚ) * ex3PartSol (n - 1) +
        (2 * (n : ℚ) + 1) * ex3PartSol (n - 2) = 3) ∧
      IsInhomSol 2 ex3Coeffs (fun _ ↦ 3) ex3PartSol := by
  have hsub : ∀ n : ℤ, (2 * (n : ℚ) - 1) * ex3PartSol n - 4 * (n : ℚ) * ex3PartSol (n - 1) +
      (2 * (n : ℚ) + 1) * ex3PartSol (n - 2) = 3 := fun n ↦ by
    simp only [ex3PartSol_apply]; push_cast; ring
  refine ⟨by simp, by simp, hsub, fun n ↦ ?_⟩
  rw [evalOp_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Int.ofNat_zero, sub_zero, Fin.val_one, Nat.cast_one, Fin.val_two,
    Nat.cast_ofNat, ex3Coeffs_zero, ex3Coeffs_one, ex3Coeffs_two]
  rw [← hsub n]; ring

/-- Explicit formula and canonical-basis invariance for the retarded Green's function of Example #3
(`ex3Coeffs`, `ex3Basis`) across all `n, m : ℤ` (L622–628). -/
theorem retardedGreen_ex3Basis (n m : ℤ) :
    retardedGreen 2 ex3Basis (ex3Coeffs 0) n m =
      (if n < m then 0
        else (((n : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2) /
          ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1))) ∧
    retardedGreen 2 (canonBasis 2 ex3Coeffs) (ex3Coeffs 0) n m =
      retardedGreen 2 ex3Basis (ex3Coeffs 0) n m := by
  refine ⟨?_, retardedGreen_invariant ex3Coeffs_zero_ne_zero ex3Coeffs_last_ne_zero
    isHomSol_ex3Basis linearIndependent_ex3Basis
    (isHomSol_canonBasis ex3Coeffs_zero_ne_zero ex3Coeffs_last_ne_zero)
    (linearIndependent_canonBasis ex3Coeffs_zero_ne_zero ex3Coeffs_last_ne_zero)
    (ex3Coeffs 0) n m⟩
  rw [retardedGreen_def]; split_ifs with hlt
  · rfl
  · rw [ex3Coeffs_zero, retardedDet_ex3Basis, retardedDet_ex3Basis_self, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]
    ring

private lemma sum_Icc_telescoping {a n : ℤ} (hn : a ≤ n) (f : ℤ → ℚ) :
    ∑ m ∈ Finset.Icc a n, (f m - f (m + 1)) = f a - f (n + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = a + (d : ℤ) := ⟨(n - a).toNat, by omega⟩
  clear hn; induction d with
  | zero => simp
  | succ k ih =>
    rw [show a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 by omega,
      sum_Icc_int_step (by omega : a ≤ a + (k : ℤ)), ih]; ring

/-- Auxiliary sum $S_1(n) = \sum_{m=2}^{n} \frac{1}{(2m - 1)(2m + 1)}$ in Example #3 (L632). -/
def ex3S1 (n : ℤ) : ℚ :=
  ∑ m ∈ Finset.Icc (2 : ℤ) n, 1 / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1))

theorem ex3S1_def : ex3S1 = fun n : ℤ ↦
    ∑ m ∈ Finset.Icc (2 : ℤ) n, 1 / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1)) := by rfl

@[simp, grind =] theorem ex3S1_apply (n : ℤ) :
    ex3S1 n = ∑ m ∈ Finset.Icc (2 : ℤ) n, 1 / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1)) := by rfl

/-- Evaluation of $S_1(n)$ via telescoping partial fractions for `2 ≤ n` (L632–635). -/
theorem ex3_S1_eval (n : ℤ) (hn : 2 ≤ n) :
    2 * ex3S1 n = ∑ m ∈ Finset.Icc (2 : ℤ) n, 2 / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1)) ∧
    ∑ m ∈ Finset.Icc (2 : ℤ) n, 2 / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1)) =
      ∑ m ∈ Finset.Icc (2 : ℤ) n, (1 / (2 * (m : ℚ) - 1) - 1 / (2 * (m : ℚ) + 1)) ∧
    ∑ m ∈ Finset.Icc (2 : ℤ) n, (1 / (2 * (m : ℚ) - 1) - 1 / (2 * (m : ℚ) + 1)) =
      1 / 3 - 1 / (2 * (n : ℚ) + 1) ∧
    1 / 3 - 1 / (2 * (n : ℚ) + 1) = (2 / 3) * (((n : ℚ) - 1) / (2 * (n : ℚ) + 1)) ∧
    ex3S1 n = (1 / 3) * (((n : ℚ) - 1) / (2 * (n : ℚ) + 1)) := by
  refine (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4, by
    have := h1.trans (h2.trans (h3.trans h4)); linarith⟩)
    (⟨?_, ?_, ?_, ?_⟩ : _ ∧ _ ∧ _ ∧ _)
  · rw [ex3S1_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm1 : 2 * (m : ℚ) - 1 ≠ 0 := by exact_mod_cast show (2 * m - 1 : ℤ) ≠ 0 by omega
    have hm2 : 2 * (m : ℚ) + 1 ≠ 0 := by exact_mod_cast show (2 * m + 1 : ℤ) ≠ 0 by omega
    field_simp; ring
  · have ht := sum_Icc_telescoping hn (fun m : ℤ ↦ 1 / (2 * (m : ℚ) - 1))
    convert ht using 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_; push_cast; ring_nf
    · push_cast; norm_num; ring
  · have hn2 : 2 * (n : ℚ) + 1 ≠ 0 := by exact_mod_cast show (2 * n + 1 : ℤ) ≠ 0 by omega
    field_simp; ring

/-- Auxiliary sum $S_2(n) = \sum_{m=2}^{n} \frac{m^2}{(2m - 1)(2m + 1)}$ in Example #3 (L641). -/
def ex3S2 (n : ℤ) : ℚ :=
  ∑ m ∈ Finset.Icc (2 : ℤ) n, (m : ℚ) ^ 2 / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1))

theorem ex3S2_def : ex3S2 = fun n : ℤ ↦
    ∑ m ∈ Finset.Icc (2 : ℤ) n, (m : ℚ) ^ 2 / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1)) := by rfl

@[simp, grind =] theorem ex3S2_apply (n : ℤ) :
    ex3S2 n = ∑ m ∈ Finset.Icc (2 : ℤ) n,
      (m : ℚ) ^ 2 / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1)) := by rfl

/-- Evaluation of $S_2(n)$ via $S_1(n)$ for `2 ≤ n` (L641–645). -/
theorem ex3_S2_eval (n : ℤ) (hn : 2 ≤ n) :
    4 * ex3S2 n = ∑ m ∈ Finset.Icc (2 : ℤ) n, 4 * (m : ℚ) ^ 2 / (4 * (m : ℚ) ^ 2 - 1) ∧
    ∑ m ∈ Finset.Icc (2 : ℤ) n, 4 * (m : ℚ) ^ 2 / (4 * (m : ℚ) ^ 2 - 1) =
      ∑ m ∈ Finset.Icc (2 : ℤ) n, (1 + 1 / (4 * (m : ℚ) ^ 2 - 1)) ∧
    ∑ m ∈ Finset.Icc (2 : ℤ) n, (1 + 1 / (4 * (m : ℚ) ^ 2 - 1)) = ((n : ℚ) - 1) + ex3S1 n ∧
    ((n : ℚ) - 1) + ex3S1 n = ((n : ℚ) - 1) + (1 / 3) * (((n : ℚ) - 1) / (2 * (n : ℚ) + 1)) ∧
    ((n : ℚ) - 1) + (1 / 3) * (((n : ℚ) - 1) / (2 * (n : ℚ) + 1)) =
      (2 / 3) * (((3 * (n : ℚ) + 2) * ((n : ℚ) - 1)) / (2 * (n : ℚ) + 1)) ∧
    ex3S2 n = (1 / 6) * (((3 * (n : ℚ) + 2) * ((n : ℚ) - 1)) / (2 * (n : ℚ) + 1)) := by
  refine (fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5, by
    have := h1.trans (h2.trans (h3.trans (h4.trans h5))); linarith⟩)
    (⟨?_, ?_, ?_, ?_, ?_⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  · rw [ex3S2_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1) = 4 * (m : ℚ) ^ 2 - 1 by ring]; ring
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm1 : 2 * (m : ℚ) - 1 ≠ 0 := by exact_mod_cast show (2 * m - 1 : ℤ) ≠ 0 by omega
    have hm2 : 2 * (m : ℚ) + 1 ≠ 0 := by exact_mod_cast show (2 * m + 1 : ℤ) ≠ 0 by omega
    have h4m : 4 * (m : ℚ) ^ 2 - 1 ≠ 0 := by
      rw [show 4 * (m : ℚ) ^ 2 - 1 = (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1) by ring]
      exact mul_ne_zero hm1 hm2
    apply mul_right_cancel₀ h4m
    rw [div_mul_cancel₀ _ h4m, add_mul, one_mul, div_mul_cancel₀ _ h4m]; ring
  · rw [Finset.sum_add_distrib, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one,
      ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ex3S1_apply]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show 4 * (m : ℚ) ^ 2 - 1 = (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1) by ring]
  · rw [(ex3_S1_eval n hn).2.2.2.2]
  · have hn2 : 2 * (n : ℚ) + 1 ≠ 0 := by exact_mod_cast show (2 * n + 1 : ℤ) ≠ 0 by omega
    apply mul_left_cancel₀ hn2
    calc
      (2 * (n : ℚ) + 1) * (((n : ℚ) - 1) + (1 / 3) * (((n : ℚ) - 1) / (2 * (n : ℚ) + 1))) =
          (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) + (1 / 3) * ((n : ℚ) - 1) := by
        rw [mul_add, mul_left_comm (2 * (n : ℚ) + 1) (1 / 3), mul_div_cancel₀ _ hn2]
      _ = (2 / 3) * ((3 * (n : ℚ) + 2) * ((n : ℚ) - 1)) := by ring
      _ = (2 * (n : ℚ) + 1) * ((2 / 3) * (((3 * (n : ℚ) + 2) * ((n : ℚ) - 1)) /
          (2 * (n : ℚ) + 1))) := by
        rw [mul_left_comm (2 * (n : ℚ) + 1) (2 / 3), mul_div_cancel₀ _ hn2]

/-- Step-by-step retarded Green's function derivation of Example #3 for `2 ≤ n` (L616–654). -/
theorem ex3_retarded_derivation (n : ℤ) (hn : 2 ≤ n) :
    (∀ m : ℤ, m ≤ n →
      retardedGreen 2 ex3Basis (ex3Coeffs 0) n m =
        (ex3Coeffs 0 m)⁻¹ *
          ((ex3Basis 0 (m - 1) * ex3Basis 1 n - ex3Basis 1 (m - 1) * ex3Basis 0 n) /
          (ex3Basis 0 (m - 1) * ex3Basis 1 m - ex3Basis 1 (m - 1) * ex3Basis 0 m))) ∧
    (∀ m : ℤ, m ≤ n →
      retardedGreen 2 ex3Basis (ex3Coeffs 0) n m =
        (1 / (2 * (m : ℚ) - 1)) *
          ((((n : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2) / (((m : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2))) ∧
    (∀ m : ℤ, m ≤ n →
      retardedGreen 2 ex3Basis (ex3Coeffs 0) n m =
        (((n : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2) / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1))) ∧
    retardedParticular 2 ex3Basis (ex3Coeffs 0) (fun _ ↦ 3) n =
      ∑ m ∈ Finset.Icc (2 : ℤ) n, retardedGreen 2 ex3Basis (ex3Coeffs 0) n m * 3 ∧
    ∑ m ∈ Finset.Icc (2 : ℤ) n, retardedGreen 2 ex3Basis (ex3Coeffs 0) n m * 3 =
      3 * ∑ m ∈ Finset.Icc (2 : ℤ) n,
        (((n : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2) / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1)) ∧
    3 * ∑ m ∈ Finset.Icc (2 : ℤ) n,
        (((n : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2) / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1)) =
      3 * ((n : ℚ) + 1) ^ 2 * ex3S1 n - 3 * ex3S2 n ∧
    3 * ((n : ℚ) + 1) ^ 2 * ex3S1 n - 3 * ex3S2 n =
      ((n : ℚ) + 1) ^ 2 * (((n : ℚ) - 1) / (2 * (n : ℚ) + 1)) -
        (1 / 2) * (((3 * (n : ℚ) + 2) * ((n : ℚ) - 1)) / (2 * (n : ℚ) + 1)) ∧
    ((n : ℚ) + 1) ^ 2 * (((n : ℚ) - 1) / (2 * (n : ℚ) + 1)) -
        (1 / 2) * (((3 * (n : ℚ) + 2) * ((n : ℚ) - 1)) / (2 * (n : ℚ) + 1)) =
      ((n : ℚ) - 1) / 2 * ((2 * ((n : ℚ) + 1) ^ 2 - 3 * (n : ℚ) - 2) / (2 * (n : ℚ) + 1)) ∧
    ((n : ℚ) - 1) / 2 * ((2 * ((n : ℚ) + 1) ^ 2 - 3 * (n : ℚ) - 2) / (2 * (n : ℚ) + 1)) =
      ex3PartSol n := by
  have hg3 : ∀ m : ℤ, m ≤ n →
      retardedGreen 2 ex3Basis (ex3Coeffs 0) n m =
        (((n : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2) / ((2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1)) :=
    fun m hm ↦ by
      rw [(retardedGreen_ex3Basis n m).1, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm)]
  have hg2 : ∀ m : ℤ, m ≤ n →
      retardedGreen 2 ex3Basis (ex3Coeffs 0) n m =
        (1 / (2 * (m : ℚ) - 1)) *
          ((((n : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2) / (((m : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2)) := by
    intro m hm; rw [hg3 m hm, show ((m : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2 = 2 * (m : ℚ) + 1 by ring,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  refine ⟨fun m hm ↦ ?_, hg2, hg3, ?_, ?_, ?_, ?_, by ring, ?_⟩
  · rw [hg2 m hm, ex3Coeffs_zero]; simp only [ex3Basis_zero, ex3Basis_one, one_mul, mul_one,
      Int.cast_sub, Int.cast_one, sub_add_cancel, one_div]
  · rw [retardedParticular_def]; simp only [Nat.cast_ofNat]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hg3 m (Finset.mem_Icc.mp hm).2, mul_comm]
  · simp only [ex3S1_apply, ex3S2_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  · rw [(ex3_S1_eval n hn).2.2.2.2, (ex3_S2_eval n hn).2.2.2.2.2]; ring
  · have hn2 : 2 * (n : ℚ) + 1 ≠ 0 := by exact_mod_cast show (2 * n + 1 : ℤ) ≠ 0 by omega
    rw [ex3PartSol_apply]; field_simp; ring

/-- Explicit formula and canonical-basis invariance for the advanced Green's function of Example #3
(`ex3Coeffs`, `ex3Basis`) across all `n, m : ℤ` (L662–667). -/
theorem advancedGreen_ex3Basis (n m : ℤ) :
    advancedGreen 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m =
      (if m < n then 0
        else -((((n : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2) /
          ((2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 5)))) ∧
    advancedGreen 2 (canonBasis 2 ex3Coeffs) (ex3Coeffs (Fin.last 2)) n m =
      advancedGreen 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m := by
  refine ⟨?_, advancedGreen_invariant ex3Coeffs_zero_ne_zero ex3Coeffs_last_ne_zero
    isHomSol_ex3Basis linearIndependent_ex3Basis
    (isHomSol_canonBasis ex3Coeffs_zero_ne_zero ex3Coeffs_last_ne_zero)
    (linearIndependent_canonBasis ex3Coeffs_zero_ne_zero ex3Coeffs_last_ne_zero)
    (ex3Coeffs (Fin.last 2)) n m⟩
  rw [advancedGreen_def]; split_ifs with hlt
  · rfl
  · rw [ex3Coeffs_last, show 2 * ((m + (2 : ℕ) : ℤ) : ℚ) + 1 = 2 * (m : ℚ) + 5 by push_cast; ring,
      advancedDet_ex3Basis, advancedDet_ex3Basis_self, div_neg, mul_neg, neg_inj,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring

/-- Auxiliary sum $S_3(k) = \sum_{j=1}^{k} \frac{1}{(2j - 3)(2j - 5)}$ in Example #3 (L679). -/
def ex3S3 (k : ℤ) : ℚ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) k, 1 / ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5))

theorem ex3S3_def : ex3S3 = fun k : ℤ ↦
    ∑ j ∈ Finset.Icc (1 : ℤ) k, 1 / ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5)) := by rfl

@[simp, grind =] theorem ex3S3_apply (k : ℤ) :
    ex3S3 k = ∑ j ∈ Finset.Icc (1 : ℤ) k, 1 / ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5)) := by rfl

/-- Evaluation of $S_3(k)$ via telescoping partial fractions for `1 ≤ k` (L679–682). -/
theorem ex3_S3_eval (k : ℤ) (hk : 1 ≤ k) :
    2 * ex3S3 k = ∑ j ∈ Finset.Icc (1 : ℤ) k, 2 / ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5)) ∧
    ∑ j ∈ Finset.Icc (1 : ℤ) k, 2 / ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5)) =
      ∑ j ∈ Finset.Icc (1 : ℤ) k, (1 / (2 * (j : ℚ) - 5) - 1 / (2 * (j : ℚ) - 3)) ∧
    ∑ j ∈ Finset.Icc (1 : ℤ) k, (1 / (2 * (j : ℚ) - 5) - 1 / (2 * (j : ℚ) - 3)) =
      -(1 / 3 + 1 / (2 * (k : ℚ) - 3)) ∧
    -(1 / 3 + 1 / (2 * (k : ℚ) - 3)) = -(2 / 3) * ((k : ℚ) / (2 * (k : ℚ) - 3)) ∧
    ex3S3 k = -(1 / 3) * ((k : ℚ) / (2 * (k : ℚ) - 3)) := by
  refine (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4, by
    have := h1.trans (h2.trans (h3.trans h4)); linarith⟩)
    (⟨?_, ?_, ?_, ?_⟩ : _ ∧ _ ∧ _ ∧ _)
  · rw [ex3S3_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : 2 * (j : ℚ) - 3 ≠ 0 := by exact_mod_cast show (2 * j - 3 : ℤ) ≠ 0 by omega
    have hj2 : 2 * (j : ℚ) - 5 ≠ 0 := by exact_mod_cast show (2 * j - 5 : ℤ) ≠ 0 by omega
    field_simp; ring
  · have ht := sum_Icc_telescoping hk (fun j : ℤ ↦ 1 / (2 * (j : ℚ) - 5))
    convert ht using 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring_nf
    · push_cast; norm_num; ring
  · have hk1 : 2 * (k : ℚ) - 3 ≠ 0 := by exact_mod_cast show (2 * k - 3 : ℤ) ≠ 0 by omega
    field_simp; ring

/-- Auxiliary sum $S_4(k) = \sum_{j=1}^{k} \frac{(j - 2)^2}{(2j - 3)(2j - 5)}$ in Example #3
(L688). -/
def ex3S4 (k : ℤ) : ℚ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) k, ((j : ℚ) - 2) ^ 2 / ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5))

theorem ex3S4_def : ex3S4 = fun k : ℤ ↦
    ∑ j ∈ Finset.Icc (1 : ℤ) k, ((j : ℚ) - 2) ^ 2 / ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5)) := by
  rfl

@[simp, grind =] theorem ex3S4_apply (k : ℤ) :
    ex3S4 k = ∑ j ∈ Finset.Icc (1 : ℤ) k,
      ((j : ℚ) - 2) ^ 2 / ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5)) := by rfl

/-- Evaluation of $S_4(k)$ via $S_3(k)$ for `1 ≤ k` (L688–693). -/
theorem ex3_S4_eval (k : ℤ) (hk : 1 ≤ k) :
    4 * ex3S4 k = ∑ j ∈ Finset.Icc (1 : ℤ) k,
      4 * ((j : ℚ) - 2) ^ 2 / ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5)) ∧
    ∑ j ∈ Finset.Icc (1 : ℤ) k,
        4 * ((j : ℚ) - 2) ^ 2 / ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5)) =
      ∑ j ∈ Finset.Icc (1 : ℤ) k,
        (4 * (j : ℚ) ^ 2 - 16 * (j : ℚ) + 16) / (4 * (j : ℚ) ^ 2 - 16 * (j : ℚ) + 15) ∧
    ∑ j ∈ Finset.Icc (1 : ℤ) k,
        (4 * (j : ℚ) ^ 2 - 16 * (j : ℚ) + 16) / (4 * (j : ℚ) ^ 2 - 16 * (j : ℚ) + 15) =
      ∑ j ∈ Finset.Icc (1 : ℤ) k, (1 + 1 / (4 * (j : ℚ) ^ 2 - 16 * (j : ℚ) + 15)) ∧
    ∑ j ∈ Finset.Icc (1 : ℤ) k, (1 + 1 / (4 * (j : ℚ) ^ 2 - 16 * (j : ℚ) + 15)) =
      (k : ℚ) + ex3S3 k ∧
    (k : ℚ) + ex3S3 k = (k : ℚ) - (1 / 3) * ((k : ℚ) / (2 * (k : ℚ) - 3)) ∧
    (k : ℚ) - (1 / 3) * ((k : ℚ) / (2 * (k : ℚ) - 3)) =
      (2 / 3) * ((3 * (k : ℚ) ^ 2 - 5 * (k : ℚ)) / (2 * (k : ℚ) - 3)) ∧
    ex3S4 k = (1 / 6) * ((3 * (k : ℚ) ^ 2 - 5 * (k : ℚ)) / (2 * (k : ℚ) - 3)) := by
  refine (fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, by
    have := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))); linarith⟩)
    (⟨?_, ?_, ?_, ?_, ?_, ?_⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  · rw [ex3S4_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 4 * ((j : ℚ) - 2) ^ 2 = 4 * (j : ℚ) ^ 2 - 16 * (j : ℚ) + 16 by ring,
      show (2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5) = 4 * (j : ℚ) ^ 2 - 16 * (j : ℚ) + 15 by ring]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : 2 * (j : ℚ) - 3 ≠ 0 := by exact_mod_cast show (2 * j - 3 : ℤ) ≠ 0 by omega
    have hj2 : 2 * (j : ℚ) - 5 ≠ 0 := by exact_mod_cast show (2 * j - 5 : ℤ) ≠ 0 by omega
    have hd : 4 * (j : ℚ) ^ 2 - 16 * (j : ℚ) + 15 ≠ 0 := by
      rw [show 4 * (j : ℚ) ^ 2 - 16 * (j : ℚ) + 15 =
        (2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5) by ring]
      exact mul_ne_zero hj1 hj2
    apply mul_right_cancel₀ hd
    rw [div_mul_cancel₀ _ hd, add_mul, one_mul, div_mul_cancel₀ _ hd]; ring
  · rw [Finset.sum_add_distrib, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one,
      ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ex3S3_apply]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 4 * (j : ℚ) ^ 2 - 16 * (j : ℚ) + 15 =
        (2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5) by ring]
  · rw [(ex3_S3_eval k hk).2.2.2.2]; ring
  · have hk1 : 2 * (k : ℚ) - 3 ≠ 0 := by exact_mod_cast show (2 * k - 3 : ℤ) ≠ 0 by omega
    apply mul_left_cancel₀ hk1
    calc
      (2 * (k : ℚ) - 3) * ((k : ℚ) - (1 / 3) * ((k : ℚ) / (2 * (k : ℚ) - 3))) =
          (2 * (k : ℚ) - 3) * (k : ℚ) - (1 / 3) * (k : ℚ) := by
        rw [mul_sub, mul_left_comm (2 * (k : ℚ) - 3) (1 / 3), mul_div_cancel₀ _ hk1]
      _ = (2 / 3) * (3 * (k : ℚ) ^ 2 - 5 * (k : ℚ)) := by ring
      _ = (2 * (k : ℚ) - 3) * ((2 / 3) * ((3 * (k : ℚ) ^ 2 - 5 * (k : ℚ)) /
          (2 * (k : ℚ) - 3))) := by
        rw [mul_left_comm (2 * (k : ℚ) - 3) (2 / 3), mul_div_cancel₀ _ hk1]

/-- Step-by-step advanced Green's function derivation of Example #3 for `n ≤ -1` (L661–702). -/
theorem ex3_advanced_derivation (n : ℤ) (hn : n ≤ -1) :
    (∀ m : ℤ, n ≤ m →
      advancedGreen 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m =
        (ex3Coeffs (Fin.last 2) (m + 2))⁻¹ *
          ((ex3Basis 0 (m + 1) * ex3Basis 1 n - ex3Basis 1 (m + 1) * ex3Basis 0 n) /
          (ex3Basis 0 (m + 1) * ex3Basis 1 m - ex3Basis 1 (m + 1) * ex3Basis 0 m))) ∧
    (∀ m : ℤ, n ≤ m →
      advancedGreen 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m =
        (1 / (2 * (m : ℚ) + 5)) *
          ((((n : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2) /
            (((m : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2))) ∧
    (∀ m : ℤ, n ≤ m →
      advancedGreen 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m =
        -((((n : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2) /
          ((2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 5)))) ∧
    advancedParticular 2 ex3Basis (ex3Coeffs (Fin.last 2)) (fun _ ↦ 3) n =
      ∑ m ∈ Finset.Icc n (-1 : ℤ), advancedGreen 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m * 3 ∧
    ∑ m ∈ Finset.Icc n (-1 : ℤ), advancedGreen 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m * 3 =
      -3 * ∑ m ∈ Finset.Icc n (-1 : ℤ),
        (((n : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2) / ((2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 5)) ∧
    -3 * ∑ m ∈ Finset.Icc n (-1 : ℤ),
        (((n : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2) / ((2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 5)) =
      -3 * ∑ j ∈ Finset.Icc (1 : ℤ) (n.natAbs : ℤ),
        (((n.natAbs : ℚ) - 1) ^ 2 - ((j : ℚ) - 2) ^ 2) /
          ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5)) ∧
    -3 * ∑ j ∈ Finset.Icc (1 : ℤ) (n.natAbs : ℤ),
        (((n.natAbs : ℚ) - 1) ^ 2 - ((j : ℚ) - 2) ^ 2) /
          ((2 * (j : ℚ) - 3) * (2 * (j : ℚ) - 5)) =
      -3 * ((n.natAbs : ℚ) - 1) ^ 2 * ex3S3 (n.natAbs : ℤ) + 3 * ex3S4 (n.natAbs : ℤ) ∧
    -3 * ((n.natAbs : ℚ) - 1) ^ 2 * ex3S3 (n.natAbs : ℤ) + 3 * ex3S4 (n.natAbs : ℤ) =
      ((n.natAbs : ℚ) - 1) ^ 2 * ((n.natAbs : ℚ) / (2 * (n.natAbs : ℚ) - 3)) +
        (1 / 2) * ((3 * (n.natAbs : ℚ) ^ 2 - 5 * (n.natAbs : ℚ)) /
          (2 * (n.natAbs : ℚ) - 3)) ∧
    ((n.natAbs : ℚ) - 1) ^ 2 * ((n.natAbs : ℚ) / (2 * (n.natAbs : ℚ) - 3)) +
        (1 / 2) * ((3 * (n.natAbs : ℚ) ^ 2 - 5 * (n.natAbs : ℚ)) /
          (2 * (n.natAbs : ℚ) - 3)) =
      (n.natAbs : ℚ) / 2 * ((2 * ((n.natAbs : ℚ) - 1) ^ 2 + 3 * (n.natAbs : ℚ) - 5) /
        (2 * (n.natAbs : ℚ) - 3)) ∧
    (n.natAbs : ℚ) / 2 * ((2 * ((n.natAbs : ℚ) - 1) ^ 2 + 3 * (n.natAbs : ℚ) - 5) /
        (2 * (n.natAbs : ℚ) - 3)) =
      (1 / 2) * (n.natAbs : ℚ) * ((n.natAbs : ℚ) + 1) ∧
    (1 / 2) * (n.natAbs : ℚ) * ((n.natAbs : ℚ) + 1) = ex3PartSol n := by
  have hnat : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (by omega)
  have hnatQ : (n.natAbs : ℚ) = -(n : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) hnat; simpa [Int.cast_neg] using this
  have hnatAbsQ : ((n.natAbs : ℤ) : ℚ) = (n.natAbs : ℚ) := Int.cast_natCast n.natAbs
  have hk1 : (1 : ℤ) ≤ (n.natAbs : ℤ) := by omega
  have hg3 : ∀ m : ℤ, n ≤ m →
      advancedGreen 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m =
        -((((n : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2) /
          ((2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 5))) :=
    fun m hm ↦ by
      rw [(advancedGreen_ex3Basis n m).1, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm)]
  have hg2 : ∀ m : ℤ, n ≤ m →
      advancedGreen 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m =
        (1 / (2 * (m : ℚ) + 5)) *
          ((((n : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2) /
            (((m : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2)) := by
    intro m hm; rw [hg3 m hm,
      show ((m : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2 = -(2 * (m : ℚ) + 3) by ring,
      div_neg, mul_neg, one_div, neg_inj, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  refine ⟨fun m hm ↦ ?_, hg2, hg3, ?_, ?_, ?_, ?_, ?_, by ring, ?_, ?_⟩
  · rw [hg2 m hm, ex3Coeffs_last]
    simp only [ex3Basis_zero, ex3Basis_one, one_mul, mul_one, Int.cast_add, Int.cast_ofNat,
      one_div]
    ring_nf
  · rw [advancedParticular_def]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hg3 m (Finset.mem_Icc.mp hm).1]; ring
  · congr 1
    refine Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ by omega)
      (fun j hj ↦ ⟨-j, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).2; omega,
        by have := (Finset.mem_Icc.mp hj).1; omega⟩, by omega⟩) (fun m _ ↦ ?_)
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · simp only [Int.cast_neg, hnatQ]
      rw [show (-(n : ℚ) - 1) ^ 2 = ((n : ℚ) + 1) ^ 2 by ring,
        show (-(m : ℚ) - 2) ^ 2 = ((m : ℚ) + 2) ^ 2 by ring,
        show (2 * (-(m : ℚ)) - 3) * (2 * (-(m : ℚ)) - 5) =
          (2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 5) by ring]
  · simp only [ex3S3_apply, ex3S4_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · rw [(ex3_S3_eval _ hk1).2.2.2.2, (ex3_S4_eval _ hk1).2.2.2.2.2.2, hnatAbsQ]; ring
  · have hd : 2 * (n.natAbs : ℚ) - 3 ≠ 0 := by
      exact_mod_cast show (2 * (n.natAbs : ℤ) - 3 : ℤ) ≠ 0 by omega
    apply mul_right_cancel₀ hd
    calc
      ((n.natAbs : ℚ) / 2 * ((2 * ((n.natAbs : ℚ) - 1) ^ 2 + 3 * (n.natAbs : ℚ) - 5) /
          (2 * (n.natAbs : ℚ) - 3))) * (2 * (n.natAbs : ℚ) - 3) =
          (n.natAbs : ℚ) / 2 * (2 * ((n.natAbs : ℚ) - 1) ^ 2 + 3 * (n.natAbs : ℚ) - 5) := by
        rw [mul_assoc, div_mul_cancel₀ _ hd]
      _ = ((1 / 2) * (n.natAbs : ℚ) * ((n.natAbs : ℚ) + 1)) * (2 * (n.natAbs : ℚ) - 3) := by ring
  · rw [ex3PartSol_apply, hnatQ]; ring

/-- Global agreement of `greenParticular` on `ex3Basis` with `ex3PartSol` across all `n : ℤ`,
combining the advanced (`n ≤ -1`), initial-window (`n ∈ {0, 1}`), and retarded (`2 ≤ n`)
derivations. -/
theorem ex3_green_full_sol (n : ℤ) :
    greenParticular 2 ex3Basis (ex3Coeffs 0) (ex3Coeffs (Fin.last 2)) (fun _ ↦ 3) n =
      ex3PartSol n := by
  by_cases hn0 : n ≤ -1
  · rw [greenParticular_def, retardedParticular_of_lt _ _ _ _ (by omega), zero_add]
    have hd := ex3_advanced_derivation n hn0
    exact hd.2.2.2.1.trans (hd.2.2.2.2.1.trans (hd.2.2.2.2.2.1.trans
      (hd.2.2.2.2.2.2.1.trans (hd.2.2.2.2.2.2.2.1.trans (hd.2.2.2.2.2.2.2.2.1.trans
        (hd.2.2.2.2.2.2.2.2.2.1.trans hd.2.2.2.2.2.2.2.2.2.2))))))
  · by_cases hn2 : n < 2
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 2, (i : ℤ) = n := ⟨⟨n.toNat, by omega⟩, by simp; omega⟩
      rw [greenParticular_apply_fin]
      fin_cases i <;> simp [ex3PartSol_apply]
    · rw [greenParticular_def, advancedParticular_of_nonneg _ _ _ _ (by omega), add_zero]
      have hd := ex3_retarded_derivation n (by omega)
      exact hd.2.2.2.1.trans (hd.2.2.2.2.1.trans (hd.2.2.2.2.2.1.trans
        (hd.2.2.2.2.2.2.1.trans (hd.2.2.2.2.2.2.2.1.trans hd.2.2.2.2.2.2.2.2))))

/-- Scalar-extension theorem for Example #3: over any field `K` of characteristic zero (such as
`ℝ` or `ℂ`), the rational coefficients, homogeneous basis, and particular solution satisfy
`IsInhomSol` and match `greenParticular` everywhere on `ℤ`. -/
theorem ex3_charZero_field {K : Type*} [Field K] [CharZero K] (n : ℤ) :
    IsInhomSol 2 (fun i m ↦ (ex3Coeffs i m : K)) (fun _ ↦ 3) (fun m ↦ (ex3PartSol m : K)) ∧
      greenParticular 2 (fun j m ↦ (ex3Basis j m : K))
          (fun m ↦ (ex3Coeffs 0 m : K))
          (fun m ↦ (ex3Coeffs (Fin.last 2) m : K)) (fun _ ↦ 3) n =
        (ex3PartSol n : K) := by
  let cK : Fin 3 → ℤ → K := fun i m ↦ (ex3Coeffs i m : K)
  let FK : Fin 2 → (ℤ → K) := fun j m ↦ (ex3Basis j m : K)
  let pK : ℤ → K := fun m ↦ (ex3PartSol m : K)
  have hpK : IsInhomSol 2 cK (fun _ ↦ 3) pK := fun m ↦ by
    have hm := congrArg (Rat.cast : ℚ → K) (ex3PartSol_direct_sol.2.2.2 m)
    rw [evalOp_apply] at hm; rw [evalOp_apply]
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat] at hm; exact hm
  have hc0 : ∀ m : ℤ, cK 0 m ≠ 0 := fun m ↦
    Rat.cast_ne_zero.mpr (ex3Coeffs_zero_ne_zero m)
  have hcd : ∀ m : ℤ, cK (Fin.last 2) m ≠ 0 := fun m ↦
    Rat.cast_ne_zero.mpr (ex3Coeffs_last_ne_zero m)
  have hFK : ∀ j : Fin 2, IsHomSol 2 cK (FK j) := fun j m ↦ by
    have hm := congrArg (Rat.cast : ℚ → K) (isHomSol_ex3Basis j m)
    rw [evalOp_apply] at hm; rw [evalOp_apply]
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] at hm; exact hm
  have hli : LinearIndependent K FK := by
    rw [Fintype.linearIndependent_iff]; intro a ha j
    have hm1 := congrFun ha (-1)
    have h0 := congrFun ha 0
    simp only [FK, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      ex3Basis_zero, ex3Basis_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hm1 h0
    norm_num at hm1 h0
    fin_cases j
    · exact hm1
    · rw [hm1, zero_add] at h0; exact h0
  have hgp := isInhomSol_greenParticular (by omega : 1 ≤ 2) hc0 hcd hFK hli (fun _ ↦ 3)
  have heq := eq_of_isInhomSol_eqOn hc0 hcd hgp hpK 0 fun i ↦ by
    rw [zero_add, greenParticular_apply_fin]; fin_cases i <;> simp [pK, ex3PartSol_apply]
  exact ⟨hpK, congrFun heq n⟩

end Example3

end Papers.arxiv_2503_19231
