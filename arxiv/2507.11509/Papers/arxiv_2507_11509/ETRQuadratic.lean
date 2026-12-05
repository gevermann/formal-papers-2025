module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.ETRTseitin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Recursive
import CslibFrontier.Foundations.Analysis.MvPolynomial.CoordinateCriticalLimit
import CslibFrontier.Foundations.Data.MvPolynomial.CoeffNorm1
import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
import CslibFrontier.Foundations.RingTheory.MvPolynomial.PurePower.CoordinateCharacteristicPolynomial
import CslibFrontier.Logics.RealArithmetic.TermTokenDecoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-Exponential Root Bound and `[0, 1]` Bilinear Reduction for `ETR`

Implements Stages B–C of the `∃ℝ`-hardness reduction for Proposition 1 (`theo:Nash-ExistRCom`):

1. **Stage B (Unconditional double-exponential root bound)**: applies
   `MvPolynomial.CriticalSystem.exists_mem_coordinateRootGrid_of_isClopen`,
   `leadingCoeff_swap_parametricCoordinatePolynomial_bounds`, and an elementary real-root bound
   to show that every satisfiable well-formed `ElemEq` system admits a real solution bounded by
   `2 ^ (2 ^ K)` for explicit linear `K := 10 * M + eqs.length + 20`.
2. **Stage C (`[0, 1]` rescaling and bilinearization)**: rescales `z_j ∈ [-2^(2^K), 2^(2^K)]` to
   `u_j = (1 + ε_K * z_j) / 2 ∈ [0, 1]` using a repeated-squaring chain `ε_{t+1} = ε_t^2` and
   copy constraints `p_α = q_α`, yielding a nonempty polynomial-time computable bilinear system
   `etrToBilinEqs word : List BilinEq` over `p, q ∈ [0, 1]^D`.
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.Complexity Cslib.Logic.RealArithmetic
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Stage B: Double-Exponential Root Bound via `CriticalSystem` -/

private noncomputable def varPoly (M i : ℕ) : MvPolynomial (Fin M) ℤ :=
  if h : i < M then MvPolynomial.X ⟨i, h⟩ else 0

private theorem totalDegree_varPoly_le (M i : ℕ) : (varPoly M i).totalDegree ≤ 1 := by
  unfold varPoly
  by_cases h : i < M
  · simp [h]
  · simp [h]

private theorem coeffNorm1_varPoly_le (M i : ℕ) : (varPoly M i).coeffNorm1 ≤ 1 := by
  unfold varPoly
  by_cases h : i < M
  · simp [h]
  · simp [h]

private noncomputable def ElemEq.toPoly (M : ℕ) : ElemEq → MvPolynomial (Fin M) ℤ
  | .lin3 a b c d i j k =>
    MvPolynomial.C a * varPoly M i + MvPolynomial.C b * varPoly M j +
      MvPolynomial.C c * varPoly M k + MvPolynomial.C d
  | .mul k i j =>
    varPoly M k - varPoly M i * varPoly M j

private theorem ElemEq.eval_toPoly {M : ℕ} {eq : ElemEq} (hwf : eq.WellFormed M)
    (z : Fin M → ℝ) :
    MvPolynomial.eval z ((eq.toPoly M).map (Int.castRingHom ℝ)) =
      eq.eval (fun i => if h : i < M then z ⟨i, h⟩ else 0) := by
  cases eq with
  | lin3 a b c d i j k =>
    rcases hwf with ⟨_, _, _, _, hi, hj, hk⟩
    simp [ElemEq.toPoly, varPoly, ElemEq.eval_lin3, hi, hj, hk]
  | mul k i j =>
    rcases hwf with ⟨hk, hi, hj⟩
    simp [ElemEq.toPoly, varPoly, ElemEq.eval_mul, hk, hi, hj]

private theorem ElemEq.totalDegree_toPoly_sq_le {M : ℕ} (eq : ElemEq) :
    ((eq.toPoly M) ^ 2).totalDegree ≤ 4 := by
  have hdeg : (eq.toPoly M).totalDegree ≤ 2 := by
    cases eq with
    | lin3 a b c d i j k =>
      unfold ElemEq.toPoly
      have h1 : (MvPolynomial.C a * varPoly M i).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_varPoly_le M i)
      have h2 : (MvPolynomial.C b * varPoly M j).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_varPoly_le M j)
      have h3 : (MvPolynomial.C c * varPoly M k).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_varPoly_le M k)
      have h4 : (MvPolynomial.C d : MvPolynomial (Fin M) ℤ).totalDegree ≤ 1 := by
        rw [MvPolynomial.totalDegree_C]; omega
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (h4.trans (by decide)))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (h3.trans (by decide)))
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (h1.trans (by decide)) (h2.trans (by decide)))
    | mul k i j =>
      unfold ElemEq.toPoly
      have hmul : (varPoly M i * varPoly M j).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_varPoly_le M i) (totalDegree_varPoly_le M j))
      exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le ((totalDegree_varPoly_le M k).trans (by decide)) hmul)
  exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)

private theorem ElemEq.coeffNorm1_toPoly_sq_le {M : ℕ} {eq : ElemEq} (hwf : eq.WellFormed M) :
    ((eq.toPoly M) ^ 2).coeffNorm1 ≤ 64 := by
  have hnorm : (eq.toPoly M).coeffNorm1 ≤ 8 := by
    cases eq with
    | lin3 a b c d i j k =>
      rcases hwf with ⟨ha, hb, hc, hd, _, _, _⟩
      unfold ElemEq.toPoly
      dsimp only
      have h1 : (MvPolynomial.C a * varPoly M i).coeffNorm1 ≤ 2 :=
        (MvPolynomial.coeffNorm1_mul_le _ _).trans
          (by rw [MvPolynomial.coeffNorm1_C]; exact Nat.mul_le_mul ha (coeffNorm1_varPoly_le M i))
      have h2 : (MvPolynomial.C b * varPoly M j).coeffNorm1 ≤ 2 :=
        (MvPolynomial.coeffNorm1_mul_le _ _).trans
          (by rw [MvPolynomial.coeffNorm1_C]; exact Nat.mul_le_mul hb (coeffNorm1_varPoly_le M j))
      have h3 : (MvPolynomial.C c * varPoly M k).coeffNorm1 ≤ 2 :=
        (MvPolynomial.coeffNorm1_mul_le _ _).trans
          (by rw [MvPolynomial.coeffNorm1_C]; exact Nat.mul_le_mul hc (coeffNorm1_varPoly_le M k))
      have h4 : (MvPolynomial.C d : MvPolynomial (Fin M) ℤ).coeffNorm1 ≤ 2 := by
        rw [MvPolynomial.coeffNorm1_C]; exact hd
      have ha1 := MvPolynomial.coeffNorm1_add_le
        (MvPolynomial.C a * varPoly M i + MvPolynomial.C b * varPoly M j +
          MvPolynomial.C c * varPoly M k) (MvPolynomial.C d)
      have ha2 := MvPolynomial.coeffNorm1_add_le
        (MvPolynomial.C a * varPoly M i + MvPolynomial.C b * varPoly M j)
        (MvPolynomial.C c * varPoly M k)
      have ha3 := MvPolynomial.coeffNorm1_add_le
        (MvPolynomial.C a * varPoly M i) (MvPolynomial.C b * varPoly M j)
      omega
    | mul k i j =>
      unfold ElemEq.toPoly
      have hmul : (varPoly M i * varPoly M j).coeffNorm1 ≤ 1 :=
        (MvPolynomial.coeffNorm1_mul_le _ _).trans
          (Nat.mul_le_mul (coeffNorm1_varPoly_le M i) (coeffNorm1_varPoly_le M j))
      have hk := coeffNorm1_varPoly_le M k
      exact (MvPolynomial.coeffNorm1_sub_le _ _).trans (by omega)
  exact (MvPolynomial.coeffNorm1_pow_le _ 2).trans (by nlinarith)

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem parametricExponent_le_two_pow (M L : ℕ) :
    MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent M 5 (6 + L) + 1 ≤
      2 ^ (10 * M + L + 20) := by
  unfold MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent
    MvPolynomial.PurePower.multiplicationMatrixCharpolyCoeffNormExponent
  dsimp only
  have h5size : (5 : ℕ).size = 3 := by decide
  rw [h5size]
  set D := 5 ^ M
  set B := D * 1 + M * (5 - 1)
  set br := 3 + (6 + L)
  have hD : D ≤ 2 ^ (3 * M) := by
    calc 5 ^ M ≤ (2 ^ 3) ^ M := Nat.pow_le_pow_left (by decide) M
      _ = 2 ^ (3 * M) := (pow_mul 2 3 M).symm
  have hM2 : M ≤ 2 ^ M := nat_le_two_pow M
  have hB : B ≤ 2 ^ (3 * M + 3) := by
    have h4M : M * 4 ≤ 4 * 2 ^ M := by omega
    have h2M : 2 ^ M ≤ 2 ^ (3 * M) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5D : 5 * 2 ^ (3 * M) ≤ 2 ^ (3 * M + 3) := by
      rw [pow_add]; norm_num; omega
    have : B = D + M * 4 := by dsimp only [B]; omega
    omega
  have hDs : (D + 1).size ≤ 2 ^ (3 * M + 1) := by
    have h1 : (D + 1).size ≤ D + 1 := Nat.size_le_self _
    have h2 : 1 ≤ 2 ^ (3 * M) := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have hBs : (B + 1).size ≤ 2 ^ (3 * M + 4) := by
    have h1 : (B + 1).size ≤ B + 1 := Nat.size_le_self _
    have h2 : 1 ≤ 2 ^ (3 * M + 3) := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have hbr : br ≤ 2 ^ (L + 4) := by
    have hL : L ≤ 2 ^ L := nat_le_two_pow L
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    rw [pow_add]; norm_num
    dsimp only [br]; omega
  have ht1 : (B + 1).size * M ≤ 2 ^ (4 * M + 4) := by
    calc (B + 1).size * M ≤ 2 ^ (3 * M + 4) * 2 ^ M := Nat.mul_le_mul hBs hM2
      _ = 2 ^ (4 * M + 4) := by rw [← pow_add]; congr 1; omega
  have ht2 : (M.size + 3 + (br + 1)) * M ≤ 2 ^ (2 * M + L + 5) := by
    have hMs : M.size ≤ M := Nat.size_le_self M
    have hsum : M.size + 3 + (br + 1) ≤ 2 ^ (M + L + 5) := by
      have h1 : M + L ≤ 2 ^ (M + L) := nat_le_two_pow (M + L)
      have h2 : 1 ≤ 2 ^ (M + L) := Nat.one_le_two_pow
      rw [pow_add]; norm_num; dsimp only [br]; omega
    calc (M.size + 3 + (br + 1)) * M ≤ 2 ^ (M + L + 5) * 2 ^ M := Nat.mul_le_mul hsum hM2
      _ = 2 ^ (2 * M + L + 5) := by rw [← pow_add]; congr 1; omega
  have ht3 : br * B ≤ 2 ^ (3 * M + L + 7) := by
    calc br * B ≤ 2 ^ (L + 4) * 2 ^ (3 * M + 3) := Nat.mul_le_mul hbr hB
      _ = 2 ^ (3 * M + L + 7) := by rw [← pow_add]; congr 1; omega
  have hmid : (B + 1).size * M + (M.size + 3 + (br + 1)) * M + br * B + 0 ≤
      2 ^ (4 * M + L + 10) := by
    have h1 : 2 ^ (4 * M + 4) ≤ 2 ^ (4 * M + L + 8) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (2 * M + L + 5) ≤ 2 ^ (4 * M + L + 8) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (3 * M + L + 7) ≤ 2 ^ (4 * M + L + 8) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 3 * 2 ^ (4 * M + L + 8) ≤ 2 ^ (4 * M + L + 10) := by
      calc 3 * 2 ^ (4 * M + L + 8) ≤ 2 ^ 2 * 2 ^ (4 * M + L + 8) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ (4 * M + L + 10) := by rw [← pow_add]; congr 1; omega
    omega
  have hprod : ((B + 1).size * M + (M.size + 3 + (br + 1)) * M + br * B + 0) * D ≤
      2 ^ (7 * M + L + 10) := by
    calc _ ≤ 2 ^ (4 * M + L + 10) * 2 ^ (3 * M) := Nat.mul_le_mul hmid hD
      _ = 2 ^ (7 * M + L + 10) := by rw [← pow_add]; congr 1; omega
  have htail : (D + 1).size + 1 ≤ 2 ^ (7 * M + L + 10) := by
    have h1 : 2 ^ (3 * M + 1) ≤ 2 ^ (7 * M + L + 9) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ 2 ^ (7 * M + L + 9) := Nat.one_le_two_pow
    rw [show 7 * M + L + 10 = (7 * M + L + 9) + 1 by omega, pow_succ]
    omega
  have htot : 2 ^ (7 * M + L + 10) + 2 ^ (7 * M + L + 10) ≤ 2 ^ (10 * M + L + 20) := by
    have h1 : 2 ^ (7 * M + L + 10) + 2 ^ (7 * M + L + 10) = 2 ^ (7 * M + L + 11) := by
      rw [show 7 * M + L + 11 = (7 * M + L + 10) + 1 by omega, pow_succ]; ring
    rw [h1]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Stage B bound: every satisfiable well-formed elementary quadratic system over `M` variables
admits a real solution `z : Fin M → ℝ` with `|z j| ≤ 2 ^ (2 ^ (10 * M + eqs.length + 20))`. -/
theorem exists_bounded_solution_of_elemEqs {M : ℕ} {eqs : List ElemEq}
    (hwf : ∀ eq ∈ eqs, eq.WellFormed M)
    (hsat : ∃ y : ℕ → ℝ, ∀ eq ∈ eqs, eq.eval y = 0) :
    ∃ z : Fin M → ℝ,
      (∀ eq ∈ eqs, eq.eval (fun i => if h : i < M then z ⟨i, h⟩ else 0) = 0) ∧
      ∀ j : Fin M, |z j| ≤ (2 : ℝ) ^ (2 ^ (10 * M + eqs.length + 20)) := by
  classical
  obtain ⟨y, hy⟩ := hsat
  let F : MvPolynomial (Fin M) ℤ := ∑ r : Fin eqs.length, (eqs[r.1].toPoly M) ^ 2
  have hFeval : ∀ x : Fin M → ℝ,
      MvPolynomial.eval x (F.map (Int.castRingHom ℝ)) =
        ∑ r : Fin eqs.length,
          (eqs[r.1].eval (fun i => if h : i < M then x ⟨i, h⟩ else 0)) ^ 2 := by
    intro x
    simp only [F, map_sum, map_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ElemEq.eval_toPoly (hwf _ (List.getElem_mem r.2))]
  have hFdeg : F.totalDegree ≤ 5 := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ => ?_)
    exact (ElemEq.totalDegree_toPoly_sq_le _).trans (by decide)
  have hFnorm : F.coeffNorm1 ≤ 2 ^ (6 + eqs.length) := by
    calc F.coeffNorm1
        ≤ ∑ r : Fin eqs.length, ((eqs[r.1].toPoly M) ^ 2).coeffNorm1 :=
          MvPolynomial.coeffNorm1_sum_le _ _
      _ ≤ ∑ _r : Fin eqs.length, 64 :=
          Finset.sum_le_sum fun r _ => ElemEq.coeffNorm1_toPoly_sq_le (hwf _ (List.getElem_mem r.2))
      _ = eqs.length * 64 := by simp
      _ ≤ 2 ^ eqs.length * 2 ^ 6 := Nat.mul_le_mul (nat_le_two_pow _) (by decide)
      _ = 2 ^ (6 + eqs.length) := by rw [← pow_add, Nat.add_comm]
  have hFn : ∀ x : Fin M → ℝ, 0 ≤ MvPolynomial.eval x (F.map (Int.castRingHom ℝ)) := by
    intro x; rw [hFeval]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let y0 : Fin M → ℝ := fun j => y j.1
  have hy0_zero : MvPolynomial.eval y0 (F.map (Int.castRingHom ℝ)) = 0 := by
    rw [hFeval]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hsame : eqs[r.1].eval (fun i => if h : i < M then y0 ⟨i, h⟩ else 0) =
        eqs[r.1].eval y := by
      cases he : eqs[r.1] with
      | lin3 a b c d i j k =>
        have hw := hwf _ (he ▸ List.getElem_mem r.2)
        rcases hw with ⟨_, _, _, _, hi, hj, hk⟩
        simp [ElemEq.eval_lin3, hi, hj, hk, y0]
      | mul k i j =>
        have hw := hwf _ (he ▸ List.getElem_mem r.2)
        rcases hw with ⟨hk, hi, hj⟩
        simp [ElemEq.eval_mul, hk, hi, hj, y0]
    rw [hsame, hy _ (List.getElem_mem r.2), zero_pow (by decide)]
  obtain ⟨⟨z, hz0⟩, _, hgrid⟩ :=
    MvPolynomial.CriticalSystem.exists_mem_coordinateRootGrid_of_isClopen
      (by decide : 1 ≤ 5) (by decide : Even (5 + 1)) F hFdeg hFn
      Set.univ isClopen_univ ⟨⟨y0, hy0_zero⟩, Set.mem_univ _⟩
  refine ⟨z, ?_, ?_⟩
  · intro eq heq
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp heq
    rw [hFeval] at hz0
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hz0
      ⟨r, hr⟩ (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hsq
  · intro j
    have hroot := (MvPolynomial.CriticalSystem.mem_coordinateRootGrid.mp hgrid) j
    let P := MvPolynomial.CriticalSystem.parametricCoordinatePolynomial
      (by decide : 1 ≤ 5) F hFdeg j
    let Q : Polynomial ℤ := (Polynomial.Bivariate.swap P).leadingCoeff
    have hQne : Q ≠ 0 :=
      MvPolynomial.CriticalSystem.leadingCoeff_swap_parametricCoordinatePolynomial_ne_zero
        (by decide : 1 ≤ 5) F hFdeg j
    have hQnorm : Q.coeffNorm1 ≤
        2 ^ MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent M 5
          (6 + eqs.length) :=
      (MvPolynomial.CriticalSystem.leadingCoeff_swap_parametricCoordinatePolynomial_bounds
        (by decide : 2 ≤ 5) F hFdeg hFnorm j).2
    set E := MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent M 5 (6 + eqs.length)
    have hr_le : |z j| ≤ (Q.coeffNorm1 : ℝ) := by
      have hQ0 : (Q.map (Int.castRingHom ℝ)).eval (z j) = 0 := hroot
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at hQ0
      simp only [Int.coe_castRingHom] at hQ0
      by_cases h1 : |z j| ≤ 1
      · have hpos : 1 ≤ Q.coeffNorm1 := by
          have hne := Polynomial.leadingCoeff_ne_zero.mpr hQne
          have hna : 1 ≤ Q.leadingCoeff.natAbs :=
            Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
          exact hna.trans (Polynomial.natAbs_coeff_le_coeffNorm1 Q Q.natDegree)
        have hposR : (1 : ℝ) ≤ (Q.coeffNorm1 : ℝ) := by exact_mod_cast hpos
        linarith
      · push Not at h1
        set d := Q.natDegree
        have hd_pos : 1 ≤ d := by
          by_contra hd0
          have hd : d = 0 := by omega
          rw [hd, Finset.sum_range_one, pow_zero, mul_one] at hQ0
          have hlc : Q.coeff 0 ≠ 0 := by
            rw [← hd]; exact Polynomial.leadingCoeff_ne_zero.mpr hQne
          exact hlc (Int.cast_eq_zero.mp hQ0)
        rw [Finset.sum_range_succ] at hQ0
        have heq_lead : (Q.coeff d : ℝ) * (z j) ^ d =
            -(∑ i ∈ Finset.range d, (Q.coeff i : ℝ) * (z j) ^ i) := by linarith
        have hlead_ge : (1 : ℝ) ≤ |(Q.coeff d : ℝ)| := by
          have hne : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
          have hna : 1 ≤ (Q.coeff d).natAbs :=
            Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
          have hcast : |(Q.coeff d : ℝ)| = ((Q.coeff d).natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [hcast]; exact_mod_cast hna
        have hpow_pos : (0 : ℝ) < |z j| ^ (d - 1) := pow_pos (by linarith) _
        have hpow_split : |z j| ^ d = |z j| ^ (d - 1) * |z j| := by
          rw [← pow_succ, Nat.sub_add_cancel hd_pos]
        have hsum_le : |∑ i ∈ Finset.range d, (Q.coeff i : ℝ) * (z j) ^ i| ≤
            (Q.coeffNorm1 : ℝ) * |z j| ^ (d - 1) := by
          calc |∑ i ∈ Finset.range d, (Q.coeff i : ℝ) * (z j) ^ i|
              ≤ ∑ i ∈ Finset.range d, |(Q.coeff i : ℝ) * (z j) ^ i| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i ∈ Finset.range d, |(Q.coeff i : ℝ)| * |z j| ^ i := by
                refine Finset.sum_congr rfl fun i _ => ?_; rw [abs_mul, abs_pow]
            _ ≤ ∑ i ∈ Finset.range d, |(Q.coeff i : ℝ)| * |z j| ^ (d - 1) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hilt : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hilt) (abs_nonneg _)
            _ = (∑ i ∈ Finset.range d, |(Q.coeff i : ℝ)|) * |z j| ^ (d - 1) := by
                rw [Finset.sum_mul]
            _ ≤ (Q.coeffNorm1 : ℝ) * |z j| ^ (d - 1) := by
                have hsn : ∑ i ∈ Finset.range d, (Q.coeff i).natAbs ≤ Q.coeffNorm1 :=
                  Polynomial.sum_natAbs_coeff_le_coeffNorm1 Q (Finset.range d)
                have hsnR : ∑ i ∈ Finset.range d, |(Q.coeff i : ℝ)| ≤ (Q.coeffNorm1 : ℝ) := by
                  have heq : (∑ i ∈ Finset.range d, |(Q.coeff i : ℝ)|) =
                      ((∑ i ∈ Finset.range d, (Q.coeff i).natAbs : ℕ) : ℝ) := by
                    rw [Nat.cast_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
                  rw [heq]; exact_mod_cast hsn
                exact mul_le_mul_of_nonneg_right hsnR hpow_pos.le
        have h1' : |z j| ^ d ≤ |(Q.coeff d : ℝ)| * |z j| ^ d :=
          le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) _) hlead_ge
        have h2' : |(Q.coeff d : ℝ)| * |z j| ^ d =
            |∑ i ∈ Finset.range d, (Q.coeff i : ℝ) * (z j) ^ i| := by
          rw [← abs_pow, ← abs_mul, heq_lead, abs_neg]
        have h3' : |z j| ^ (d - 1) * |z j| ≤ |z j| ^ (d - 1) * (Q.coeffNorm1 : ℝ) := by
          rw [← hpow_split]; linarith
        exact le_of_mul_le_mul_left h3' hpow_pos
    have hleE : (Q.coeffNorm1 : ℝ) ≤ (2 : ℝ) ^ E := by exact_mod_cast hQnorm
    have hE1 : E ≤ 2 ^ (10 * M + eqs.length + 20) :=
      (Nat.le_succ E).trans (parametricExponent_le_two_pow M eqs.length)
    have hpow : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (2 ^ (10 * M + eqs.length + 20)) :=
      pow_le_pow_right₀ (by norm_num) hE1
    linarith

/-! ### 2. Stage C: `[0, 1]` Rescaling and Bilinearization -/

/-- Repeated-squaring chain depth `K` for `word`. -/
@[expose] def etrScaleDepth (word : List Bool) : ℕ :=
  10 * etrNumVars word + (etrToElemEqs word).length + 20

/-- Number of bilinear variables `D = (K + 1) + M` for `word`. -/
@[expose] def etrBilinDim (word : List Bool) : ℕ :=
  etrScaleDepth word + 1 + etrNumVars word

/-- Rescale one elementary quadratic equation into a bilinear equation on `[0, 1]^D`. -/
@[expose] def elemEqToBilinEq (K : ℕ) : ElemEq → BilinEq
  | .lin3 a b c d i j k =>
    [(2 * a, some (K + 1 + i), none), (2 * b, some (K + 1 + j), none),
     (2 * c, some (K + 1 + k), none), (d, some K, none), (-(a + b + c), none, none)]
  | .mul k i j =>
    [(2, some K, some (K + 1 + k)), (-1, some K, none),
     (-4, some (K + 1 + i), some (K + 1 + j)), (2, some (K + 1 + i), none),
     (2, none, some (K + 1 + j)), (-1, none, none)]

/-- Complete bilinear system over `[0, 1]^D × [0, 1]^D` equivalent to `word ∈ ETR`. -/
@[expose] def etrToBilinEqs (word : List Bool) : List BilinEq :=
  let K := etrScaleDepth word
  let D := etrBilinDim word
  let copyEqs : List BilinEq :=
    (List.range D).map fun α => [(1, some α, none), (-1, none, some α)]
  let scaleEqs : List BilinEq :=
    [[(2, some 0, none), (-1, none, none)]] ++
      (List.range K).map fun t => [(1, some (t + 1), none), (-1, some t, some t)]
  copyEqs ++ scaleEqs ++ (etrToElemEqs word).map (elemEqToBilinEq K)

/-- `etrBilinDim word` is always positive. -/
theorem etrBilinDim_pos (word : List Bool) : 0 < etrBilinDim word := by
  unfold etrBilinDim etrScaleDepth; omega

/-- `etrToBilinEqs word` is always nonempty. -/
theorem etrToBilinEqs_nonempty (word : List Bool) : etrToBilinEqs word ≠ [] := by
  intro h
  have h0 : [(1, some 0, none), (-1, none, some 0)] ∈ etrToBilinEqs word := by
    unfold etrToBilinEqs
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨0, List.mem_range.mpr (etrBilinDim_pos word), rfl⟩))
  rw [h] at h0
  cases h0

/-- Every equation in `etrToBilinEqs word` is nonempty. -/
theorem etrToBilinEqs_eq_nonempty (word : List Bool) :
    ∀ eq ∈ etrToBilinEqs word, eq ≠ [] := by
  intro eq heq
  simp only [etrToBilinEqs, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at heq
  rcases heq with (⟨_, _, rfl⟩ | (rfl | ⟨_, _, rfl⟩)) | ⟨e, _, rfl⟩
  · simp
  · simp
  · simp
  · cases e <;> simp [elemEqToBilinEq]

/-- Every equation in `etrToBilinEqs word` has at most `6` bilinear terms. -/
theorem etrToBilinEqs_length_le_six (word : List Bool) :
    ∀ eq ∈ etrToBilinEqs word, eq.length ≤ 6 := by
  intro eq heq
  simp only [etrToBilinEqs, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at heq
  rcases heq with (⟨_, _, rfl⟩ | (rfl | ⟨_, _, rfl⟩)) | ⟨e, _, rfl⟩
  · simp
  · simp
  · simp
  · cases e <;> simp [elemEqToBilinEq]

/-- Every variable index referenced in `etrToBilinEqs word` is strictly below `etrBilinDim word`. -/
theorem etrToBilinEqs_var_lt (word : List Bool) :
    ∀ eq ∈ etrToBilinEqs word, ∀ t ∈ eq,
      (∀ α, t.2.1 = some α → α < etrBilinDim word) ∧
      (∀ β, t.2.2 = some β → β < etrBilinDim word) := by
  intro eq heq t ht
  have hD : etrBilinDim word = etrScaleDepth word + 1 + etrNumVars word := rfl
  simp only [etrToBilinEqs, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at heq
  rcases heq with (⟨α, hα, rfl⟩ | (rfl | ⟨k, hk, rfl⟩)) | ⟨e, he, rfl⟩
  · have hα' := List.mem_range.mp hα
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [hα']
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [etrBilinDim_pos word]
  · have hk' := List.mem_range.mp hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp <;> omega
  · have hwf := etrToElemEqs_wellFormed word e he
    cases e with
    | lin3 a b c d i j k =>
      rcases hwf with ⟨_, _, _, _, hi, hj, hk⟩
      simp only [elemEqToBilinEq, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    | mul k i j =>
      rcases hwf with ⟨hk, hi, hj⟩
      simp only [elemEqToBilinEq, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- Every variable `α < etrBilinDim word` appears in both Player 0 and Player 1 slots. -/
theorem etrToBilinEqs_all_vars_used (word : List Bool) (α : ℕ) (hα : α < etrBilinDim word) :
    (∃ eq ∈ etrToBilinEqs word, ∃ t ∈ eq, t.2.1 = some α) ∧
    (∃ eq ∈ etrToBilinEqs word, ∃ t ∈ eq, t.2.2 = some α) := by
  have heq : [(1, some α, none), (-1, none, some α)] ∈ etrToBilinEqs word := by
    unfold etrToBilinEqs
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨α, List.mem_range.mpr hα, rfl⟩))
  exact ⟨⟨_, heq, _, List.mem_cons_self .., rfl⟩,
    ⟨_, heq, _, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩⟩

/-- Stage C equivalence: `word ∈ ETR` iff `etrToBilinEqs word` has a real solution in `[0, 1]^D`. -/
theorem etrToBilinEqs_iff (word : List Bool) :
    word ∈ ETR ↔
      ∃ p q : ℕ → ℝ,
        (∀ α < etrBilinDim word, 0 ≤ p α ∧ p α ≤ 1) ∧
        (∀ α < etrBilinDim word, 0 ≤ q α ∧ q α ≤ 1) ∧
        ∀ eq ∈ etrToBilinEqs word, evalBilinEq p q eq = 0 := by
  set M := etrNumVars word
  set K := etrScaleDepth word
  set D := etrBilinDim word
  have hwf := etrToElemEqs_wellFormed word
  rw [etrToElemEqs_iff]
  constructor
  · intro hsat
    obtain ⟨z, hz, hbd⟩ := exists_bounded_solution_of_elemEqs hwf hsat
    let eps : ℕ → ℝ := fun t => ((2 : ℝ)⁻¹) ^ (2 ^ t)
    let p : ℕ → ℝ := fun α =>
      if α ≤ K then eps α
      else if h : α - (K + 1) < M then (1 + eps K * z ⟨α - (K + 1), h⟩) / 2
      else 0
    have heps_pos : ∀ t, 0 < eps t := fun t => by dsimp only [eps]; positivity
    have heps_le1 : ∀ t, eps t ≤ 1 := fun t =>
      pow_le_one₀ (by norm_num) (by norm_num)
    have hp_01 : ∀ α < D, 0 ≤ p α ∧ p α ≤ 1 := by
      intro α _
      dsimp only [p]
      split_ifs with h1 h2
      · exact ⟨(heps_pos α).le, heps_le1 α⟩
      · have hzb := hbd ⟨α - (K + 1), h2⟩
        have heps_eq : eps K = ((2 : ℝ) ^ (2 ^ K))⁻¹ := by
          dsimp only [eps]; rw [inv_pow]
        have habs : |eps K * z ⟨α - (K + 1), h2⟩| ≤ 1 := by
          rw [abs_mul, abs_of_pos (heps_pos K), heps_eq, inv_mul_le_iff₀ (by positivity), mul_one]
          exact hzb
        rw [abs_le] at habs
        constructor <;> linarith
      · norm_num
    refine ⟨p, p, hp_01, hp_01, fun eq heq => ?_⟩
    simp only [etrToBilinEqs, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at heq
    rcases heq with (⟨α, _, rfl⟩ | (rfl | ⟨t, ht, rfl⟩)) | ⟨e, he, rfl⟩
    · simp [evalBilinEq_eq, evalBilinTerm_eq]
    · simp only [evalBilinEq_eq, evalBilinTerm_eq, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, p, Nat.zero_le, ↓reduceIte, eps, pow_zero, pow_one]
      norm_num
    · have ht' := List.mem_range.mp ht
      have h1 : t + 1 ≤ K := ht'
      have h2 : t ≤ K := by omega
      simp only [evalBilinEq_eq, evalBilinTerm_eq, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, p, h1, h2, ↓reduceIte, eps]
      rw [pow_succ, pow_mul, sq]
      ring
    · have hze := hz e he
      have hew := hwf e he
      have hpK : p K = eps K := by simp [p]
      have hpj : ∀ j (hj : j < M), p (K + 1 + j) = (1 + eps K * z ⟨j, hj⟩) / 2 := fun j hj => by
        have hnot : ¬ (K + 1 + j ≤ K) := by omega
        have hsub : K + 1 + j - (K + 1) = j := by omega
        simp [p, hnot, hsub, hj]
      change evalBilinEq p p (elemEqToBilinEq K e) = 0
      cases e with
      | lin3 a b c d i j k =>
        rcases hew with ⟨_, _, _, _, hi, hj, hk⟩
        simp only [ElemEq.eval_lin3, hi, hj, hk, ↓reduceDIte] at hze
        simp only [elemEqToBilinEq, evalBilinEq_eq, evalBilinTerm_eq, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, hpK, hpj i hi, hpj j hj, hpj k hk]
        push_cast
        calc _ = eps K * ((a : ℝ) * z ⟨i, hi⟩ + (b : ℝ) * z ⟨j, hj⟩ +
              (c : ℝ) * z ⟨k, hk⟩ + (d : ℝ)) := by ring
          _ = 0 := by rw [hze, mul_zero]
      | mul k i j =>
        rcases hew with ⟨hk, hi, hj⟩
        simp only [ElemEq.eval_mul, hk, hi, hj, ↓reduceDIte] at hze
        simp only [elemEqToBilinEq, evalBilinEq_eq, evalBilinTerm_eq, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, hpK, hpj k hk, hpj i hi, hpj j hj]
        push_cast
        calc _ = eps K ^ 2 * (z ⟨k, hk⟩ - z ⟨i, hi⟩ * z ⟨j, hj⟩) := by ring
          _ = 0 := by rw [hze, mul_zero]
  · rintro ⟨p, q, _, _, heqs⟩
    have hpq : ∀ α < D, q α = p α := by
      intro α hα
      have hmem : [(1, some α, none), (-1, none, some α)] ∈ etrToBilinEqs word := by
        unfold etrToBilinEqs
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨α, List.mem_range.mpr hα, rfl⟩))
      have h := heqs _ hmem
      simp [evalBilinEq_eq, evalBilinTerm_eq] at h
      linarith
    have hp_scale : ∀ t ≤ K, p t = ((2 : ℝ)⁻¹) ^ (2 ^ t) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hmem : [(2, some 0, none), (-1, none, none)] ∈ etrToBilinEqs word := by
          unfold etrToBilinEqs
          exact List.mem_append_left _ (List.mem_append_right _ (by simp))
        have h := heqs _ hmem
        simp [evalBilinEq_eq, evalBilinTerm_eq] at h
        linarith
      | succ t ih =>
        intro ht
        have hmem : [(1, some (t + 1), none), (-1, some t, some t)] ∈ etrToBilinEqs word := by
          unfold etrToBilinEqs
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)))
        have h := heqs _ hmem
        simp only [evalBilinEq_eq, evalBilinTerm_eq, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at h
        have hqt := hpq t (by unfold D etrBilinDim; omega)
        rw [hqt, ih (by omega)] at h
        rw [pow_succ, pow_mul, sq]
        linarith
    set ε := p K
    have hε_pos : 0 < ε := by
      rw [show ε = ((2 : ℝ)⁻¹) ^ (2 ^ K) from hp_scale K le_rfl]; positivity
    let y : ℕ → ℝ := fun j => (2 * p (K + 1 + j) - 1) / ε
    have hy_mul : ∀ j, ε * y j = 2 * p (K + 1 + j) - 1 := fun j =>
      mul_div_cancel₀ _ hε_pos.ne'
    refine ⟨y, fun e he => ?_⟩
    have hew := hwf e he
    have hmem : elemEqToBilinEq K e ∈ etrToBilinEqs word := by
      unfold etrToBilinEqs
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    have h := heqs _ hmem
    cases e with
    | lin3 a b c d i j k =>
      simp only [elemEqToBilinEq, evalBilinEq_eq, evalBilinTerm_eq, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at h
      push_cast at h
      have hfac : ε * ((a : ℝ) * y i + (b : ℝ) * y j + (c : ℝ) * y k + (d : ℝ)) = 0 := by
        have h1 := hy_mul i; have h2 := hy_mul j; have h3 := hy_mul k
        have : ε * ((a : ℝ) * y i + (b : ℝ) * y j + (c : ℝ) * y k + (d : ℝ)) =
            (a : ℝ) * (ε * y i) + (b : ℝ) * (ε * y j) + (c : ℝ) * (ε * y k) + (d : ℝ) * ε := by
          ring
        rw [this, h1, h2, h3]
        change _ = 0
        linarith
      exact (mul_eq_zero.mp hfac).resolve_left hε_pos.ne'
    | mul k i j =>
      rcases hew with ⟨hk, _, hj⟩
      simp only [elemEqToBilinEq, evalBilinEq_eq, evalBilinTerm_eq, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at h
      push_cast at h
      rw [hpq (K + 1 + k) (by unfold D etrBilinDim; omega),
        hpq (K + 1 + j) (by unfold D etrBilinDim; omega)] at h
      have hfac : ε ^ 2 * (y k - y i * y j) = 0 := by
        have h1 := hy_mul k; have h2 := hy_mul i; have h3 := hy_mul j
        have : ε ^ 2 * (y k - y i * y j) = ε * (ε * y k) - (ε * y i) * (ε * y j) := by ring
        rw [this, h1, h2, h3]
        change _ = 0
        linarith
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hε_pos.ne')

/-! ### 3. Polynomial-Time Computability of `etrToBilinEqs` -/

private theorem polyTime_of_eq {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ a, f a = g a) :
    ComputableInPolyTime g encA encB :=
  hf.of_enc_eq fun a => congrArg encB (h a).symm

private theorem listAppend_polyTime {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → List β}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun a => f a ++ g a) encA (encList encB) :=
  (listAppend encB).comp (hf.prod hg)

private theorem map_pair_polyTime {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {xs : α → List β} {f : α × β → γ}
    (hxs : ComputableInPolyTime xs encA (encList encB))
    (hf : ComputableInPolyTime f (encPair encA encB) encC) :
    ComputableInPolyTime (fun a => (xs a).map fun b => f (a, b))
      encA (encList encC) :=
  mapWithInput (f := fun a b => f (a, b)) hxs hf

private theorem flatMap_pair_polyTime {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {xs : α → List β} {f : α × β → List γ}
    (hxs : ComputableInPolyTime xs encA (encList encB))
    (hf : ComputableInPolyTime f (encPair encA encB) (encList encC)) :
    ComputableInPolyTime (fun a => ((xs a).map fun b => f (a, b)).flatten)
      encA (encList encC) :=
  polyTime_of_eq (flatMapWithInput (f := fun a b => f (a, b)) hxs hf)
    fun _ => by simp [List.flatMap]

private theorem sumElimSnd_pair {α β γ δ : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {f : γ × α → δ} {h : γ × β → δ}
    (hf : ComputableInPolyTime f (encPair eg ea) ed)
    (hh : ComputableInPolyTime h (encPair eg eb) ed) :
    ComputableInPolyTime (fun p : γ × (α ⊕ β) => p.2.elim (fun a => f (p.1, a))
        (fun b => h (p.1, b)))
      (encPair eg (encSum ea eb)) ed :=
  sumElimSnd (left := fun g a => f (g, a)) (right := fun g b => h (g, b)) hf hh

private theorem sumElimWithInput_pair {α β γ δ : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {s : γ → α ⊕ β} {f : γ × α → δ} {h : γ × β → δ}
    (hs : ComputableInPolyTime s eg (encSum ea eb))
    (hf : ComputableInPolyTime f (encPair eg ea) ed)
    (hh : ComputableInPolyTime h (encPair eg eb) ed) :
    ComputableInPolyTime (fun g => (s g).elim (fun a => f (g, a)) (fun b => h (g, b)))
      eg ed :=
  sumElimWithInput (left := fun g a => f (g, a)) (right := fun g b => h (g, b)) hs hf hh

private theorem encElemEq_lin3_polyTime {α : Type} {encA : α ↪ List Bool}
    {a b c d : α → ℤ} {i j k : α → ℕ}
    (ha : ComputableInPolyTime a encA encIntBin)
    (hb : ComputableInPolyTime b encA encIntBin)
    (hc : ComputableInPolyTime c encA encIntBin)
    (hd : ComputableInPolyTime d encA encIntBin)
    (hi : ComputableInPolyTime i encA encNat)
    (hj : ComputableInPolyTime j encA encNat)
    (hk : ComputableInPolyTime k encA encNat) :
    ComputableInPolyTime (fun x => ElemEq.lin3 (a x) (b x) (c x) (d x) (i x) (j x) (k x))
      encA encElemEq := by
  let encLin := encPair (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin))
    (encPair (encPair encNat encNat) encNat)
  let encMul := encPair (encPair encNat encNat) encNat
  have h1 := ((ha.prod hb).prod (hc.prod hd)).prod ((hi.prod hj).prod hk)
  exact ((sumInl encLin encMul).comp h1).of_enc_eq fun _ => rfl

private theorem encElemEq_mul_polyTime {α : Type} {encA : α ↪ List Bool}
    {k i j : α → ℕ}
    (hk : ComputableInPolyTime k encA encNat)
    (hi : ComputableInPolyTime i encA encNat)
    (hj : ComputableInPolyTime j encA encNat) :
    ComputableInPolyTime (fun x => ElemEq.mul (k x) (i x) (j x)) encA encElemEq := by
  let encLin := encPair (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin))
    (encPair (encPair encNat encNat) encNat)
  let encMul := encPair (encPair encNat encNat) encNat
  have h1 := (hk.prod hi).prod hj
  exact ((sumInr encLin encMul).comp h1).of_enc_eq fun _ => rfl

private theorem termTokenArity_le : ∀ tok : TermToken, termTokenArity tok ≤ 2
  | .inl _ => by simp [termTokenArity_const]
  | .inr (.inl _) => by simp [termTokenArity_var]
  | .inr (.inr (.inl ())) => by simp [termTokenArity_add]
  | .inr (.inr (.inr ())) => by simp [termTokenArity_mul]

private theorem termTokenArity_polyTime :
    ComputableInPolyTime termTokenArity encTermToken encUnary :=
  polyTime_of_eq
    (sumElim (const (encOut := encUnary) 0)
      (sumElim (const (encOut := encUnary) 0)
        (sumElim (const (encOut := encUnary) 2) (const (encOut := encUnary) 2))))
    fun tok => by rcases tok with _ | (_ | (_ | _)) <;> rfl

private theorem termWordTokens_polyTime :
    ComputableInPolyTime termWordTokens encBits (encList encTermToken) :=
  optionGetDWithInput termTokensDecoder.computable (const [])

private theorem termSubtreeSizeAt_polyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => termSubtreeSizeAt p.1 p.2)
      (encPair encBits encNat) (encOption encNat) := by
  let encToks := encList encTermToken
  have ht := termWordTokens_polyTime.comp (fst encBits encNat)
  have hi := snd encBits encNat
  have hcap := binary_min_unary' ((length_list encTermToken).comp ht) hi
  have hdrop : ComputableInPolyTime (fun p : List Bool × ℕ => (termWordTokens p.1).drop p.2)
      (encPair encBits encNat) encToks := by
    refine (listDropWithInput ht hcap).of_enc_eq ?_
    rintro ⟨tw, idx⟩
    apply congrArg encToks
    change (termWordTokens tw).drop idx =
      (termWordTokens tw).drop (min (termWordTokens tw).length idx)
    rcases le_total idx (termWordTokens tw).length with h | h
    · rw [Nat.min_eq_right h]
    · rw [Nat.min_eq_left h, List.drop_length, List.drop_eq_nil_of_le h]
  have hsplit := (RecursiveEncoding.splitTree_polyTime termTokenArity_polyTime
    termTokenArity_le).comp hdrop
  have hsize := unary_to_binary.comp ((length_list encTermToken).comp (fst encToks encToks))
  exact hsplit.optionMapWithInput
    (hsize.comp (snd (encPair encBits encNat) (encPair encToks encToks)))

private theorem termWordChildIndices_polyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => termWordChildIndices p.1 p.2)
      (encPair encBits encNat) (encList encNat) := by
  let encIn := encPair encBits encNat
  have htok := listGetD_binary (encA := encTermToken) (.inl 0)
    (termWordTokens_polyTime.comp (fst encBits encNat)) (snd encBits encNat)
  have har := termTokenArity_polyTime.comp htok
  have hfirst := binary_add' (snd encBits encNat) (const 1)
  have hspan := termSubtreeSizeAt_polyTime.comp ((fst encBits encNat).prod hfirst)
  have hleft := hfirst.comp (fst encIn encNat)
  have hright := binary_add' hleft (snd encIn encNat)
  have hchildren := hspan.optionElimWithInput
    (body := fun p span => [p.2 + 1, p.2 + 1 + span])
    (const []) (cons' hleft (cons' hright (const [])))
  exact ite_decide (unary_eq' har (const 2)) hchildren (const [])

private theorem varGate_polyTime {α : Type} {encA : α ↪ List Bool}
    {B g slot : α → ℕ}
    (hB : ComputableInPolyTime B encA encNat)
    (hg : ComputableInPolyTime g encA encNat)
    (hs : ComputableInPolyTime slot encA encNat) :
    ComputableInPolyTime (fun x => varGate (B x) (g x) (slot x)) encA encNat :=
  polyTime_of_eq
    (binary_add' (binary_add' (binary_add' hB (const 1)) (binary_mul' (const 10) hg)) hs)
    fun _ => rfl

private theorem varTerm_polyTime {α : Type} {encA : α ↪ List Bool}
    {B g t : α → ℕ}
    (hB : ComputableInPolyTime B encA encNat)
    (hg : ComputableInPolyTime g encA encNat)
    (ht : ComputableInPolyTime t encA encNat) :
    ComputableInPolyTime (fun x => varTerm (B x) (g x) (t x)) encA encNat :=
  polyTime_of_eq
    (binary_add' (binary_add' (binary_add' (binary_mul' (const 11) hB) (const 1))
      (binary_mul' hg hB)) ht) fun _ => rfl

private theorem varHorner_polyTime {α : Type} {encA : α ↪ List Bool}
    {B g t k : α → ℕ}
    (hB : ComputableInPolyTime B encA encNat)
    (hg : ComputableInPolyTime g encA encNat)
    (ht : ComputableInPolyTime t encA encNat)
    (hk : ComputableInPolyTime k encA encNat) :
    ComputableInPolyTime (fun x => varHorner (B x) (g x) (t x) (k x)) encA encNat :=
  polyTime_of_eq
    (binary_add'
      (binary_add'
        (binary_add' (binary_add' (binary_mul' (const 11) hB) (const 1)) (binary_mul' hB hB))
        (binary_mul' (binary_add' (binary_mul' hg hB) ht) (binary_add' hB (const 1))))
      hk) fun _ => rfl

private theorem hornerStep_polyTime :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℤ)) × ℕ =>
        let B := q.1.1.1; let g := q.1.1.2; let t := q.1.2.1; let z := q.1.2.2; let k := q.2
        ElemEq.lin3 1 (-2) 0 (if z.natAbs.bits.getD k false then -1 else 0)
          (varHorner B g t k) (varHorner B g t (k + 1)) 0)
      (encPair (encPair (encPair encUnary encNat) (encPair encNat encIntBin)) encUnary)
      encElemEq := by
  let encL := encPair encUnary encNat
  let encR := encPair encNat encIntBin
  let encIn := encPair encL encR
  have h1 := fst encIn encUnary
  have hkU := snd encIn encUnary
  have hL := (fst encL encR).comp h1
  have hR := (snd encL encR).comp h1
  have hBU := (fst encUnary encNat).comp hL
  have hB := unary_to_binary.comp hBU
  have hg := (snd encUnary encNat).comp hL
  have ht := (fst encNat encIntBin).comp hR
  have hz := (snd encNat encIntBin).comp hR
  have hk := unary_to_binary.comp hkU
  have hbits := natBits.comp (intBin_natAbs.comp hz)
  have hbit : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℤ)) × ℕ => q.1.2.2.natAbs.bits.getD q.2 false)
      (encPair encIn encUnary) encBool :=
    (bitsGetD false).comp (hbits.prod hkU)
  have hd := ComputableInPolyTime.ite hbit (const (encOut := encIntBin) (-1 : ℤ))
    (const (encOut := encIntBin) (0 : ℤ))
  have hv1 := varHorner_polyTime hB hg ht hk
  have hv2 := varHorner_polyTime hB hg ht (binary_add' hk (const 1))
  have heq := encElemEq_lin3_polyTime (const 1) (const (-2)) (const 0) hd hv1 hv2 (const 0)
  exact polyTime_of_eq heq fun _ => rfl

private theorem hornerEqs_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℤ) => hornerEqs p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encNat) (encPair encNat encIntBin)) (encList encElemEq) := by
  let encL := encPair encUnary encNat
  let encR := encPair encNat encIntBin
  have hL := fst encL encR
  have hR := snd encL encR
  have hBU := (fst encUnary encNat).comp hL
  have hB := unary_to_binary.comp hBU
  have hg := (snd encUnary encNat).comp hL
  have ht := (fst encNat encIntBin).comp hR
  have hz := (snd encNat encIntBin).comp hR
  have hsgn := ComputableInPolyTime.ite (intBin_isNeg.comp hz)
    (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (-1 : ℤ))
  have he1 := encElemEq_lin3_polyTime (const 1) (const 0) (const 0) (const 0)
    (varHorner_polyTime hB hg ht hB) (const 0) (const 0)
  have he2 := encElemEq_lin3_polyTime (const 1) hsgn (const 0) (const 0)
    (varTerm_polyTime hB hg ht) (varHorner_polyTime hB hg ht (const 0)) (const 0)
  have hloop := map_pair_polyTime (unary_range' hBU) hornerStep_polyTime
  refine polyTime_of_eq (cons' he1 (cons' he2 hloop)) ?_
  rintro ⟨⟨B, g⟩, ⟨t, z⟩⟩
  simp [hornerEqs_eq]

private theorem termNodeEqs_polyTime :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × ℕ => termNodeEqs q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encNat) encBits) encUnary) (encList encElemEq) := by
  let encBG := encPair encUnary encNat
  let encIn := encPair encBG encBits
  let encQ := encPair encIn encUnary
  have hq1 := fst encIn encUnary
  have htU := snd encIn encUnary
  have ht := unary_to_binary.comp htU
  have hBG := (fst encBG encBits).comp hq1
  have hBU := (fst encUnary encNat).comp hBG
  have hB := unary_to_binary.comp hBU
  have hg := (snd encUnary encNat).comp hBG
  have htw := (snd encBG encBits).comp hq1
  have htok := listGetDWithInput (termWordTokens_polyTime.comp htw) htU (.inl 0)
  have hconst : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List Bool) × ℕ) × ℤ) => hornerEqs p.1.1.1.1 p.1.1.1.2 p.1.2 p.2)
      (encPair encQ encIntBin) (encList encElemEq) := by
    have hp1 := fst encQ encIntBin
    have hz := snd encQ encIntBin
    exact polyTime_of_eq
      (hornerEqs_polyTime.comp (((hBU.comp hp1).prod (hg.comp hp1)).prod ((ht.comp hp1).prod hz)))
      fun _ => rfl
  have hvar : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List Bool) × ℕ) × ℕ) =>
        [ElemEq.lin3 1 (-1) 0 0 (varTerm p.1.1.1.1 p.1.1.1.2 p.1.2) p.2 0])
      (encPair encQ encUnary) (encList encElemEq) := by
    have hp1 := fst encQ encUnary
    have hk := unary_to_binary.comp (snd encQ encUnary)
    have he := encElemEq_lin3_polyTime (const 1) (const (-1)) (const 0) (const 0)
      (varTerm_polyTime (hB.comp hp1) (hg.comp hp1) (ht.comp hp1)) hk (const 0)
    exact polyTime_of_eq (cons' he (const [])) fun _ => rfl
  have hcs := termWordChildIndices_polyTime.comp (htw.prod ht)
  have hc0 := listGetDWithInput hcs (const 0) 0
  have hc1 := listGetDWithInput hcs (const 1) 0
  have hadd : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List Bool) × ℕ) × Unit) =>
        let cs := termWordChildIndices p.1.1.2 p.1.2
        [ElemEq.lin3 1 (-1) (-1) 0 (varTerm p.1.1.1.1 p.1.1.1.2 p.1.2)
          (varTerm p.1.1.1.1 p.1.1.1.2 (cs.getD 0 0))
          (varTerm p.1.1.1.1 p.1.1.1.2 (cs.getD 1 0))])
      (encPair encQ encUnit) (encList encElemEq) := by
    have hp1 := fst encQ encUnit
    have he := encElemEq_lin3_polyTime (const 1) (const (-1)) (const (-1)) (const 0)
      (varTerm_polyTime (hB.comp hp1) (hg.comp hp1) (ht.comp hp1))
      (varTerm_polyTime (hB.comp hp1) (hg.comp hp1) (hc0.comp hp1))
      (varTerm_polyTime (hB.comp hp1) (hg.comp hp1) (hc1.comp hp1))
    exact polyTime_of_eq (cons' he (const [])) fun _ => rfl
  have hmul : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List Bool) × ℕ) × Unit) =>
        let cs := termWordChildIndices p.1.1.2 p.1.2
        [ElemEq.mul (varTerm p.1.1.1.1 p.1.1.1.2 p.1.2)
          (varTerm p.1.1.1.1 p.1.1.1.2 (cs.getD 0 0))
          (varTerm p.1.1.1.1 p.1.1.1.2 (cs.getD 1 0))])
      (encPair encQ encUnit) (encList encElemEq) := by
    have hp1 := fst encQ encUnit
    have he := encElemEq_mul_polyTime
      (varTerm_polyTime (hB.comp hp1) (hg.comp hp1) (ht.comp hp1))
      (varTerm_polyTime (hB.comp hp1) (hg.comp hp1) (hc0.comp hp1))
      (varTerm_polyTime (hB.comp hp1) (hg.comp hp1) (hc1.comp hp1))
    exact polyTime_of_eq (cons' he (const [])) fun _ => rfl
  have hbin := sumElimSnd_pair (eg := encQ) (ea := encUnit) (eb := encUnit) hadd hmul
  have hr := sumElimSnd_pair (eg := encQ) (ea := encUnary) (eb := encSum encUnit encUnit) hvar hbin
  have hall := sumElimWithInput_pair htok hconst hr
  refine polyTime_of_eq hall ?_
  intro q
  simp only [termNodeEqs_eq]
  dsimp only [Function.comp_def]
  cases (termWordTokens q.1.2).getD q.2 (.inl 0) with
  | inl z => rfl
  | inr s =>
    rcases s with k | (_ | _) <;> rfl

private theorem termEqs_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => termEqs p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encBits) (encList encElemEq) := by
  let encBG := encPair encUnary encNat
  have htw := snd encBG encBits
  have hlen := (length_list encTermToken).comp (termWordTokens_polyTime.comp htw)
  exact polyTime_of_eq (flatMap_pair_polyTime (unary_range' hlen) termNodeEqs_polyTime) fun _ => rfl

private theorem gateEqs_polyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => gateEqs p.1 p.2)
      (encPair encBits encUnary) (encList encElemEq) := by
  let encP := encPair encBits encUnary
  have hw := fst encBits encUnary
  have hgU := snd encBits encUnary
  have hg := unary_to_binary.comp hgU
  have hBU : ComputableInPolyTime (fun p : List Bool × ℕ => etrBlock p.1) encP encUnary :=
    polyTime_of_eq (unary_add' (length_bits.comp hw) (const 1)) fun _ => rfl
  have hB := unary_to_binary.comp hBU
  have hbg := varGate_polyTime hB hg (const 0)
  have hnbg := varGate_polyTime hB hg (const 1)
  have hbool : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        [ElemEq.mul (varGate (etrBlock p.1) p.2 0) (varGate (etrBlock p.1) p.2 0)
            (varGate (etrBlock p.1) p.2 0),
         ElemEq.lin3 1 1 0 (-1) (varGate (etrBlock p.1) p.2 0)
            (varGate (etrBlock p.1) p.2 1) 0])
      encP (encList encElemEq) := by
    have h1 := encElemEq_mul_polyTime hbg hbg hbg
    have h2 := encElemEq_lin3_polyTime (const 1) (const 1) (const 0) (const (-1))
      hbg hnbg (const 0)
    exact polyTime_of_eq (cons' h1 (cons' h2 (const []))) fun _ => rfl
  have htok := formulaWordTokenAt_polyTime.comp (hw.prod hg)
  have hcs := formulaWordChildIndices_polyTime.comp (hw.prod hg)
  have hc0 := listGetDWithInput hcs (const 0) 0
  have hc1 := listGetDWithInput hcs (const 1) 0
  have hfalse : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × Unit =>
        [ElemEq.lin3 1 0 0 0 (varGate (etrBlock q.1.1) q.1.2 0) 0 0])
      (encPair encP encUnit) (encList encElemEq) := by
    have h1 := encElemEq_lin3_polyTime (const 1) (const 0) (const 0) (const 0)
      (hbg.comp (fst encP encUnit)) (const 0) (const 0)
    exact polyTime_of_eq (cons' h1 (const [])) fun _ => rfl
  have heqZ : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool =>
        let B := etrBlock q.1.1; let g := q.1.2
        termEqs B g q.2 ++
          [ElemEq.mul (varZ0 B) (varGate B g 0) (varTerm B g 0),
           ElemEq.mul (varGate B g 3) (varTerm B g 0) (varGate B g 2),
           ElemEq.lin3 1 (-1) 0 1 (varGate B g 4) (varGate B g 3) 0,
           ElemEq.mul (varZ0 B) (varGate B g 1) (varGate B g 4)])
      (encPair encP encBits) (encList encElemEq) := by
    have hq1 := fst encP encBits
    have htw := snd encP encBits
    have hBq := hB.comp hq1; have hgq := hg.comp hq1
    have hte := termEqs_polyTime.comp (((hBU.comp hq1).prod hgq).prod htw)
    have hv := varTerm_polyTime hBq hgq (const 0)
    have he1 := encElemEq_mul_polyTime hBq (varGate_polyTime hBq hgq (const 0)) hv
    have he2 := encElemEq_mul_polyTime (varGate_polyTime hBq hgq (const 3)) hv
      (varGate_polyTime hBq hgq (const 2))
    have he3 := encElemEq_lin3_polyTime (const 1) (const (-1)) (const 0) (const 1)
      (varGate_polyTime hBq hgq (const 4)) (varGate_polyTime hBq hgq (const 3)) (const 0)
    have he4 := encElemEq_mul_polyTime hBq (varGate_polyTime hBq hgq (const 1))
      (varGate_polyTime hBq hgq (const 4))
    exact polyTime_of_eq
      (listAppend_polyTime hte (cons' he1 (cons' he2 (cons' he3 (cons' he4 (const []))))))
      fun _ => rfl
  have hltZ : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool =>
        let B := etrBlock q.1.1; let g := q.1.2
        termEqs B g q.2 ++
          [ElemEq.mul (varGate B g 3) (varGate B g 2) (varGate B g 2),
           ElemEq.mul (varGate B g 4) (varTerm B g 0) (varGate B g 3),
           ElemEq.lin3 1 (-1) 0 (-1) (varGate B g 5) (varGate B g 4) 0,
           ElemEq.mul (varZ0 B) (varGate B g 0) (varGate B g 5),
           ElemEq.mul (varGate B g 7) (varGate B g 6) (varGate B g 6),
           ElemEq.lin3 1 (-1) 1 0 (varGate B g 8) (varTerm B g 0) (varGate B g 7),
           ElemEq.mul (varZ0 B) (varGate B g 1) (varGate B g 8)])
      (encPair encP encBits) (encList encElemEq) := by
    have hq1 := fst encP encBits
    have htw := snd encP encBits
    have hBq := hB.comp hq1; have hgq := hg.comp hq1
    have hte := termEqs_polyTime.comp (((hBU.comp hq1).prod hgq).prod htw)
    have hv := varTerm_polyTime hBq hgq (const 0)
    have he1 := encElemEq_mul_polyTime (varGate_polyTime hBq hgq (const 3))
      (varGate_polyTime hBq hgq (const 2)) (varGate_polyTime hBq hgq (const 2))
    have he2 := encElemEq_mul_polyTime (varGate_polyTime hBq hgq (const 4)) hv
      (varGate_polyTime hBq hgq (const 3))
    have he3 := encElemEq_lin3_polyTime (const 1) (const (-1)) (const 0) (const (-1))
      (varGate_polyTime hBq hgq (const 5)) (varGate_polyTime hBq hgq (const 4)) (const 0)
    have he4 := encElemEq_mul_polyTime hBq (varGate_polyTime hBq hgq (const 0))
      (varGate_polyTime hBq hgq (const 5))
    have he5 := encElemEq_mul_polyTime (varGate_polyTime hBq hgq (const 7))
      (varGate_polyTime hBq hgq (const 6)) (varGate_polyTime hBq hgq (const 6))
    have he6 := encElemEq_lin3_polyTime (const 1) (const (-1)) (const 1) (const 0)
      (varGate_polyTime hBq hgq (const 8)) hv (varGate_polyTime hBq hgq (const 7))
    have he7 := encElemEq_mul_polyTime hBq (varGate_polyTime hBq hgq (const 1))
      (varGate_polyTime hBq hgq (const 8))
    exact polyTime_of_eq
      (listAppend_polyTime hte
        (cons' he1 (cons' he2 (cons' he3 (cons' he4 (cons' he5 (cons' he6
          (cons' he7 (const [])))))))))
      fun _ => rfl
  have hnot : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × Unit =>
        let B := etrBlock q.1.1; let g := q.1.2
        [ElemEq.lin3 1 1 0 (-1) (varGate B g 0)
          (varGate B ((formulaWordChildIndices q.1.1 g).getD 0 0) 0) 0])
      (encPair encP encUnit) (encList encElemEq) := by
    have hq1 := fst encP encUnit
    have h1 := encElemEq_lin3_polyTime (const 1) (const 1) (const 0) (const (-1))
      (hbg.comp hq1) (varGate_polyTime (hB.comp hq1) (hc0.comp hq1) (const 0)) (const 0)
    exact polyTime_of_eq (cons' h1 (const [])) fun _ => rfl
  have hand : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × Unit =>
        let B := etrBlock q.1.1; let g := q.1.2
        let cs := formulaWordChildIndices q.1.1 g
        [ElemEq.mul (varGate B g 0) (varGate B (cs.getD 0 0) 0) (varGate B (cs.getD 1 0) 0)])
      (encPair encP encUnit) (encList encElemEq) := by
    have hq1 := fst encP encUnit
    have h1 := encElemEq_mul_polyTime (hbg.comp hq1)
      (varGate_polyTime (hB.comp hq1) (hc0.comp hq1) (const 0))
      (varGate_polyTime (hB.comp hq1) (hc1.comp hq1) (const 0))
    exact polyTime_of_eq (cons' h1 (const [])) fun _ => rfl
  have hor : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × Unit =>
        let B := etrBlock q.1.1; let g := q.1.2
        let cs := formulaWordChildIndices q.1.1 g
        [ElemEq.mul (varGate B g 2) (varGate B (cs.getD 0 0) 0) (varGate B (cs.getD 1 0) 0),
         ElemEq.lin3 1 (-1) (-1) 0 (varGate B g 3)
           (varGate B (cs.getD 0 0) 0) (varGate B (cs.getD 1 0) 0),
         ElemEq.lin3 1 (-1) 1 0 (varGate B g 0) (varGate B g 3) (varGate B g 2)])
      (encPair encP encUnit) (encList encElemEq) := by
    have hq1 := fst encP encUnit
    have hBq := hB.comp hq1; have hgq := hg.comp hq1
    have hbl := varGate_polyTime hBq (hc0.comp hq1) (const 0)
    have hbr := varGate_polyTime hBq (hc1.comp hq1) (const 0)
    have hp := varGate_polyTime hBq hgq (const 2)
    have hs := varGate_polyTime hBq hgq (const 3)
    have h1 := encElemEq_mul_polyTime hp hbl hbr
    have h2 := encElemEq_lin3_polyTime (const 1) (const (-1)) (const (-1)) (const 0) hs hbl hbr
    have h3 := encElemEq_lin3_polyTime (const 1) (const (-1)) (const 1) (const 0)
      (hbg.comp hq1) hs hp
    exact polyTime_of_eq (cons' h1 (cons' h2 (cons' h3 (const [])))) fun _ => rfl
  have h5 := sumElimSnd_pair (eg := encP) (ea := encUnit) (eb := encUnit) hand hor
  have h4 := sumElimSnd_pair (eg := encP) (ea := encUnit) (eb := encSum encUnit encUnit) hnot h5
  have h3 := sumElimSnd_pair (eg := encP) (ea := encBits)
    (eb := encSum encUnit (encSum encUnit encUnit)) hltZ h4
  have h2 := sumElimSnd_pair (eg := encP) (ea := encBits)
    (eb := encSum encBits (encSum encUnit (encSum encUnit encUnit))) heqZ h3
  have hbody := sumElimWithInput_pair htok hfalse h2
  refine polyTime_of_eq (listAppend_polyTime hbool hbody) ?_
  intro p
  simp only [gateEqs_eq]
  dsimp only [Function.comp_def]
  cases formulaWordTokenAt p.1 p.2 with
  | inl _ => rfl
  | inr s => rcases s with _ | (_ | (_ | (_ | _))) <;> rfl

private theorem etrNumVars_polyTime :
    ComputableInPolyTime etrNumVars encBits encUnary := by
  have hB : ComputableInPolyTime etrBlock encBits encUnary :=
    polyTime_of_eq (unary_add' length_bits (const 1)) fun _ => rfl
  have hB2 := unary_mul' hB hB
  exact polyTime_of_eq
    (unary_add'
      (unary_add' (unary_add' (unary_mul' (const 11) hB) (const 1)) hB2)
      (unary_mul' hB2 (unary_add' hB (const 1)))) fun _ => rfl

private theorem etrToElemEqs_polyTime :
    ComputableInPolyTime etrToElemEqs encBits (encList encElemEq) := by
  have hBU : ComputableInPolyTime etrBlock encBits encUnary :=
    polyTime_of_eq (unary_add' length_bits (const 1)) fun _ => rfl
  have hB := unary_to_binary.comp hBU
  have he1 := encElemEq_lin3_polyTime (const 1) (const 0) (const 0) (const 0)
    hB (const 0) (const 0)
  have he2 := encElemEq_lin3_polyTime (const 1) (const 0) (const 0) (const (-1))
    (varGate_polyTime hB (const 0) (const 0)) (const 0) (const 0)
  have hlen := (length_list encFormulaToken).comp formulaWordTokens_polyTime
  have hloop := flatMap_pair_polyTime (unary_range' hlen) gateEqs_polyTime
  exact polyTime_of_eq (cons' he1 (cons' he2 hloop)) fun _ => rfl

private theorem elemEqToBilinEq_polyTime :
    ComputableInPolyTime (fun p : ℕ × ElemEq => elemEqToBilinEq p.1 p.2)
      (encPair encNat encElemEq) encBilinEq := by
  let encLin := encPair (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin))
    (encPair (encPair encNat encNat) encNat)
  let encMul := encPair (encPair encNat encNat) encNat
  let encRaw := encSum encLin encMul
  have hraw : ComputableInPolyTime (fun p : ℕ × ElemEq => p.2.toRaw)
      (encPair encNat encElemEq) encRaw :=
    (id'.of_enc_eq (encD := encRaw) (g := ElemEq.toRaw) fun _ => rfl).comp
      (snd encNat encElemEq)
  have hlin : ComputableInPolyTime
      (fun q : (ℕ × ElemEq) × (((ℤ × ℤ) × (ℤ × ℤ)) × ((ℕ × ℕ) × ℕ)) =>
        let K := q.1.1
        let a := q.2.1.1.1; let b := q.2.1.1.2; let c := q.2.1.2.1; let d := q.2.1.2.2
        let i := q.2.2.1.1; let j := q.2.2.1.2; let k := q.2.2.2
        [(2 * a, some (K + 1 + i), none), (2 * b, some (K + 1 + j), none),
         (2 * c, some (K + 1 + k), none), (d, some K, none), (-(a + b + c), none, none)])
      (encPair (encPair encNat encElemEq) encLin) encBilinEq := by
    let encP := encPair encNat encElemEq
    have hK := (fst encNat encElemEq).comp (fst encP encLin)
    have hr := snd encP encLin
    have hcd := (fst (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin))
      (encPair (encPair encNat encNat) encNat)).comp hr
    have hij := (snd (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin))
      (encPair (encPair encNat encNat) encNat)).comp hr
    have hab := (fst (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)).comp hcd
    have hcd' := (snd (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)).comp hcd
    have ha := (fst encIntBin encIntBin).comp hab
    have hb := (snd encIntBin encIntBin).comp hab
    have hc := (fst encIntBin encIntBin).comp hcd'
    have hd := (snd encIntBin encIntBin).comp hcd'
    have hij' := (fst (encPair encNat encNat) encNat).comp hij
    have hi := (fst encNat encNat).comp hij'
    have hj := (snd encNat encNat).comp hij'
    have hk := (snd (encPair encNat encNat) encNat).comp hij
    have hK1 := binary_add' hK (const 1)
    have hsome := optionSome encNat
    let hnone := const (encIn := encPair encP encLin) (encOut := encOption encNat)
      (none : Option ℕ)
    have ht1 := (intBin_mul' (const 2) ha).prod ((hsome.comp (binary_add' hK1 hi)).prod hnone)
    have ht2 := (intBin_mul' (const 2) hb).prod ((hsome.comp (binary_add' hK1 hj)).prod hnone)
    have ht3 := (intBin_mul' (const 2) hc).prod ((hsome.comp (binary_add' hK1 hk)).prod hnone)
    have ht4 := hd.prod ((hsome.comp hK).prod hnone)
    have ht5 := (intBin_neg.comp (intBin_add' (intBin_add' ha hb) hc)).prod
      (const (encOut := encPair (encOption encNat) (encOption encNat))
        ((none, none) : Option ℕ × Option ℕ))
    exact polyTime_of_eq (cons' ht1 (cons' ht2 (cons' ht3 (cons' ht4 (cons' ht5 (const []))))))
      fun _ => rfl
  have hmul : ComputableInPolyTime
      (fun q : (ℕ × ElemEq) × ((ℕ × ℕ) × ℕ) =>
        let K := q.1.1; let k := q.2.1.1; let i := q.2.1.2; let j := q.2.2
        [(2, some K, some (K + 1 + k)), (-1, some K, none),
         (-4, some (K + 1 + i), some (K + 1 + j)), (2, some (K + 1 + i), none),
         (2, none, some (K + 1 + j)), (-1, none, none)])
      (encPair (encPair encNat encElemEq) encMul) encBilinEq := by
    let encP := encPair encNat encElemEq
    have hK := (fst encNat encElemEq).comp (fst encP encMul)
    have hr := snd encP encMul
    have hki := (fst (encPair encNat encNat) encNat).comp hr
    have hk := (fst encNat encNat).comp hki
    have hi := (snd encNat encNat).comp hki
    have hj := (snd (encPair encNat encNat) encNat).comp hr
    have hK1 := binary_add' hK (const 1)
    have hsome := optionSome encNat
    have hKi := hsome.comp (binary_add' hK1 hi)
    have hKj := hsome.comp (binary_add' hK1 hj)
    have hKk := hsome.comp (binary_add' hK1 hk)
    have hKs := hsome.comp hK
    let hnone := const (encIn := encPair encP encMul) (encOut := encOption encNat)
      (none : Option ℕ)
    have ht1 := (const (encOut := encIntBin) (2 : ℤ)).prod (hKs.prod hKk)
    have ht2 := (const (encOut := encIntBin) (-1 : ℤ)).prod (hKs.prod hnone)
    have ht3 := (const (encOut := encIntBin) (-4 : ℤ)).prod (hKi.prod hKj)
    have ht4 := (const (encOut := encIntBin) (2 : ℤ)).prod (hKi.prod hnone)
    have ht5 := (const (encOut := encIntBin) (2 : ℤ)).prod (hnone.prod hKj)
    have ht6 := const (encIn := encPair encP encMul) (encOut := encBilinTerm)
      (((-1 : ℤ), (none, none)) : BilinTerm)
    exact polyTime_of_eq
      (cons' ht1 (cons' ht2 (cons' ht3 (cons' ht4 (cons' ht5 (cons' ht6 (const [])))))))
      fun _ => rfl
  refine polyTime_of_eq (sumElimWithInput_pair hraw hlin hmul) ?_
  rintro ⟨K, e⟩
  cases e <;> rfl

/-- The bilinear reduction `(etrBilinDim word, etrToBilinEqs word)` is computable in polynomial
time from `word`. -/
theorem computableInPolyTime_etrToBilin :
    ComputableInPolyTime (fun word : List Bool => (etrBilinDim word, etrToBilinEqs word))
      encBits (encPair encUnary (encList encBilinEq)) := by
  have hM := etrNumVars_polyTime
  have heqs := etrToElemEqs_polyTime
  have hK : ComputableInPolyTime etrScaleDepth encBits encUnary :=
    polyTime_of_eq
      (unary_add' (unary_add' (unary_mul' (const 10) hM) ((length_list encElemEq).comp heqs))
        (const 20)) fun _ => rfl
  have hD : ComputableInPolyTime etrBilinDim encBits encUnary :=
    polyTime_of_eq (unary_add' (unary_add' hK (const 1)) hM) fun _ => rfl
  have hcopyStep : ComputableInPolyTime
      (fun p : List Bool × ℕ => ([(1, some p.2, none), (-1, none, some p.2)] : BilinEq))
      (encPair encBits encUnary) encBilinEq := by
    have hα := (optionSome encNat).comp (unary_to_binary.comp (snd encBits encUnary))
    let hnone := const (encIn := encPair encBits encUnary) (encOut := encOption encNat)
      (none : Option ℕ)
    have ht1 := (const (encOut := encIntBin) (1 : ℤ)).prod (hα.prod hnone)
    have ht2 := (const (encOut := encIntBin) (-1 : ℤ)).prod (hnone.prod hα)
    exact polyTime_of_eq (cons' ht1 (cons' ht2 (const []))) fun _ => rfl
  have hcopy := map_pair_polyTime (unary_range' hD) hcopyStep
  have hscaleStep : ComputableInPolyTime
      (fun p : List Bool × ℕ => ([(1, some (p.2 + 1), none), (-1, some p.2, some p.2)] : BilinEq))
      (encPair encBits encUnary) encBilinEq := by
    have ht := unary_to_binary.comp (snd encBits encUnary)
    have hts := (optionSome encNat).comp ht
    have ht1s := (optionSome encNat).comp (binary_add' ht (const 1))
    let hnone := const (encIn := encPair encBits encUnary) (encOut := encOption encNat)
      (none : Option ℕ)
    have ha := (const (encOut := encIntBin) (1 : ℤ)).prod (ht1s.prod hnone)
    have hb := (const (encOut := encIntBin) (-1 : ℤ)).prod (hts.prod hts)
    exact polyTime_of_eq (cons' ha (cons' hb (const []))) fun _ => rfl
  have hscale := cons'
    (const (encOut := encBilinEq) ([(2, some 0, none), (-1, none, none)] : BilinEq))
    (map_pair_polyTime (unary_range' hK) hscaleStep)
  have hKbin := unary_to_binary.comp hK
  have hresStep : ComputableInPolyTime
      (fun p : List Bool × ElemEq => elemEqToBilinEq (etrScaleDepth p.1) p.2)
      (encPair encBits encElemEq) encBilinEq :=
    elemEqToBilinEq_polyTime.comp
      ((hKbin.comp (fst encBits encElemEq)).prod (snd encBits encElemEq))
  have hres := map_pair_polyTime heqs hresStep
  exact polyTime_of_eq (hD.prod (listAppend_polyTime (listAppend_polyTime hcopy hscale) hres))
    fun _ => rfl

end Papers.arxiv_2507_11509
