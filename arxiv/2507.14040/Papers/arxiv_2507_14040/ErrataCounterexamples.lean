module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santos Gutierrez, Niccolo Zagli,
   Giulia Carigi, "Markov matrix perturbations to optimize dynamical and entropy functionals",
   arXiv:2507.14040v2, https://arxiv.org/abs/2507.14040. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit Markov-Matrix Counterexamples for arXiv:2507.14040v2

Standalone counterexamples, proved in Lean under standard Lean axioms on concrete two-state
column-stochastic Markov matrices satisfying all standing assumptions of Santos Gutierrez, Zagli,
and Carigi ("Markov matrix perturbations to optimize dynamical and entropy functionals",
`arXiv:2507.14040v2`, `revised_arxiv.tex`), documenting the six
minor mathematical discrepancies in the compiled revised preprint:

1. **Intermediate Frobenius-to-`ℓ¹` norm step in Proposition 2.1 (Section 2.2,
   Eq. `\eqref{eq:tau_eps:2}`, line 407)**: `prop21_l1OpNorm_frobenius_step_counterexample` proves
   on the uniform two-state chain `M_unif2` and unit-Frobenius column-zero perturbation `P_step`
   that `‖P_step‖₁ = √2 > 1 = √(N / 2) ‖P_step‖_F`, refuting the intermediate step
   `‖P‖₁ ≤ √(N / 2) ‖P‖_F`, while confirming that the ergodic-coefficient bound
   `τ(P_step) = 1 / √2 ≤ 1 = √(N / 2) ‖P_step‖_F` (and hence Proposition 2.1 itself) still holds.
2. **Dropped minus sign in maximum-entropy derivative (Section 3.1, Eq. `\eqref{eq:max_entropy}`,
   lines 542–556)**: `max_entropy_deriv_sign_counterexample` proves on `M_asym` and unit-Frobenius
   perturbation `P_ent` that `d/dε [-∑_i (u_i + ε v₁_i) log(u_i + ε v₁_i)]|_{ε=0} = -(f ⬝ᵥ v₁)`
   with `f ⬝ᵥ v₁ = (2 / 9) log 2 > 0`, refuting the dropped minus sign in `\eqref{eq:max_entropy}`.
3. **Target KL divergence quadratic approximation (Section 3.2 Remark, lines 608–610)**:
   `erratum8_target_kl_expansion` proves on a two-state witness `u ≠ w` that
   `D_KL(u + ε v, w)` has positive zeroth-order value `D_KL(u, w) > 0`, a nonzero first-order
   directional derivative breaking `±v` symmetry, and differs from both uncentered and centered
   `w⁻¹`-weighted quadratic forms at `ε = 1 / 10`.
4. **Singularity of the entropy-production Lagrange system (Section 3.3, Eqs. `\eqref{eq:3}`,
   `\eqref{eq:linear_equation}`, lines 688–714)**: `M_asym`, `u_asym`, `beta_asym`, `xi_asym`,
   `gamma_asym`, `S_mat`, `erratum6_lagrange_system_singular` prove under all standing assumptions
   `(A1)`–`(A3)` that the derived linear system has `1 ∈ ker(S_mat)` (`det = 0`),
   `∑_i γ_i = 5 / 9 ≠ 1`, and differs from the sign-flipped invertible matrix `diag(ξ) + 1 γᵀ`.
5. **Ulam transition matrix row vs. column normalization (Section 4,
   `\eqref{projected transfer operator}`, lines 762–764 vs. lines 263–269 &
   `\eqref{eq:transition_matrix_1D}`, lines 831–833)**: `erratum9_ulam_row_vs_col_normalization`
   proves on a non-uniform two-state partition that the row-normalized Ulam matrix
   `M_row i j = K i j / u i` is row-stochastic with `M_rowᵀ *ᵥ u = u` but fails
   column-stochasticity and `M_row *ᵥ u = u`, whereas `M_col i j = K i j / u j` is
   column-stochastic with `M_col *ᵥ u = u`.
6. **Omitted `ε / τ` scaling factor in finite-difference drift reconstruction (Section 4.1,
   Remark 5 Eq. `\eqref{eq:drift_recons}`, line 802 vs. line 797 & Appendix A
   Eq. `\eqref{eq:exp_derivation}`, line 1187)**: `drift_recons_scaling_counterexample` proves on
   the symmetric two-state chain `M_sym` with `τ = 1 / 2` and `ε = 1 / 10` that the exact
   logarithmic generator difference `ΔL = (1 / τ) (log(M_sym + ε P_drift) - log M_sym)` yields
   mean-velocity increment `log(5 / 4) < 1 / 4`, distinct from
   `1 / 2 = ∑_j P_drift j 0 (c j - c 0)`.

## Main declarations

* `prop21_l1OpNorm_frobenius_step_counterexample`
* `M_asym`, `u_asym`, `max_entropy_deriv_sign_counterexample`
* `erratum8_target_kl_expansion`
* `beta_asym`, `xi_asym`, `gamma_asym`, `S_mat`, `erratum6_lagrange_system_singular`
* `erratum9_ulam_row_vs_col_normalization`
* `drift_recons_scaling_counterexample`

## Source correspondence

Corresponds to `arXiv:2507.14040v2` (`revised_arxiv.tex`):
* Section 2.2, Proposition 2.1 proof, Eq. `\eqref{eq:tau_eps:2}` (line 407):
  `prop21_l1OpNorm_frobenius_step_counterexample`.
* Section 3.1, Eq. `\eqref{eq:max_entropy}` (lines 542–556):
  `max_entropy_deriv_sign_counterexample`.
* Section 3.2 Remark (lines 608–610): `erratum8_target_kl_expansion`.
* Section 3.3, Eqs. `\eqref{eq:3}`, `\eqref{eq:linear_equation}` (lines 688–714):
  `erratum6_lagrange_system_singular`.
* Section 4, Eq. `\eqref{projected transfer operator}` (lines 762–764) vs. lines 263–269 &
  Section 4.1.1 Eq. `\eqref{eq:transition_matrix_1D}` (lines 831–833):
  `erratum9_ulam_row_vs_col_normalization`.
* Section 4.1, Remark 5 Eq. `\eqref{eq:drift_recons}` (line 802) vs. line 797 & Appendix A
  Eq. `\eqref{eq:exp_derivation}` (line 1187): `drift_recons_scaling_counterexample`.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2507_14040

/-! ### Shared Finite-State Matrix Helpers -/

private lemma inv_diagonal_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

private lemma dobrushinCoeff_eq_one_sub_of_pair {n : Type*} [Fintype n] [Nonempty n]
    {P : Matrix n n ℝ} {c : ℝ} {x₀ y₀ : n}
    (hle : ∀ x y : n, c ≤ ∑ z : n, min (P x z) (P y z))
    (heq : ∑ z : n, min (P x₀ z) (P y₀ z) = c) :
    P.dobrushinCoeff = 1 - c := by
  rw [Matrix.dobrushinCoeff_def]
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun xy : n × n => ∑ z : n, min (P xy.1 z) (P xy.2 z)) = c :=
    le_antisymm
      ((Finset.inf'_le (fun xy : n × n => ∑ z : n, min (P xy.1 z) (P xy.2 z))
        (Finset.mem_univ (x₀, y₀))).trans_eq heq)
      (Finset.le_inf' _ _ fun xy _ => hle xy.1 xy.2)
  rw [hinf]

private lemma colStochastic_finTwo {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : 0 ≤ M 0 0) (h01 : 0 ≤ M 0 1) (h10 : 0 ≤ M 1 0) (h11 : 0 ≤ M 1 1)
    (hc0 : M 0 0 + M 1 0 = 1) (hc1 : M 0 1 + M 1 1 = 1) :
    M ∈ Matrix.colStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> assumption
  · fin_cases j <;> simp only [Fin.sum_univ_two] <;> assumption

private lemma rowStochastic_finTwo {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : 0 ≤ M 0 0) (h01 : 0 ≤ M 0 1) (h10 : 0 ≤ M 1 0) (h11 : 0 ≤ M 1 1)
    (hr0 : M 0 0 + M 0 1 = 1) (hr1 : M 1 0 + M 1 1 = 1) :
    M ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> assumption
  · ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.one_apply, mul_one] <;>
      assumption

private lemma isPrimitive_of_pos_entries {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hpos : ∀ i j : n, 0 < M i j) : M.IsPrimitive :=
  ⟨fun i j => (hpos i j).le, 1, Nat.one_pos, fun i j => by simpa using hpos i j⟩

private lemma mulVec_eq_finTwo {M : Matrix (Fin 2) (Fin 2) ℝ} {v w : Fin 2 → ℝ}
    (h0 : M 0 0 * v 0 + M 0 1 * v 1 = w 0)
    (h1 : M 1 0 * v 0 + M 1 1 * v 1 = w 1) : M *ᵥ v = w := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

/-! ### 1. Intermediate `‖P‖₁ ≤ √(N / 2) ‖P‖_F` Step in Proposition 2.1 -/

/-- Counterexample refuting the intermediate step `‖P‖₁ ≤ √(N / 2) ‖P‖_F` in the proof of
Proposition 2.1 (`revised_arxiv.tex:L407`, Eq. `\eqref{eq:tau_eps:2}`): on `N = 2` with the
uniform Markov matrix `M_unif2` satisfying `(A1)`–`(A3)` and unit-Frobenius column-zero
perturbation `P_step` satisfying `(C1)`–`(C3)`, we have `‖P_step‖₁ = √2 > 1 = √(N / 2) ‖P_step‖_F`,
while the ergodic coefficient `τ(P_step) = 1 / √2 ≤ 1` still satisfies Proposition 2.1. -/
theorem prop21_l1OpNorm_frobenius_step_counterexample :
    let M_unif2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
    let P_step : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![1 / Real.sqrt 2, 0], ![-(1 / Real.sqrt 2), 0]]
    M_unif2 ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      M_unif2.IsPrimitive ∧
      M_unif2ᵀ.dobrushinCoeff = 0 ∧
      (∀ i j : Fin 2, M_unif2 i j < 1) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, P_step i j ^ 2 = 1) ∧
      (∀ j : Fin 2, ∑ i : Fin 2, P_step i j = 0) ∧
      (∀ i j : Fin 2, M_unif2 i j = 0 → P_step i j = 0) ∧
      Matrix.l1OpNorm P_step = Real.sqrt 2 ∧
      Real.sqrt ((Fintype.card (Fin 2) : ℝ) / 2) *
          Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, P_step i j ^ 2) = 1 ∧
      Real.sqrt ((Fintype.card (Fin 2) : ℝ) / 2) *
          Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, P_step i j ^ 2) < Matrix.l1OpNorm P_step ∧
      (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty
          (fun jk : Fin 2 × Fin 2 => ∑ i : Fin 2, |P_step i jk.1 - P_step i jk.2|) =
          1 / Real.sqrt 2 ∧
      (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty
          (fun jk : Fin 2 × Fin 2 => ∑ i : Fin 2, |P_step i jk.1 - P_step i jk.2|) ≤ 1 := by
  intro M_unif2 P_step
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcol : M_unif2 ∈ Matrix.colStochastic ℝ (Fin 2) :=
    colStochastic_finTwo (by norm_num [M_unif2]) (by norm_num [M_unif2]) (by norm_num [M_unif2])
      (by norm_num [M_unif2]) (by norm_num [M_unif2]) (by norm_num [M_unif2])
  have hprim : M_unif2.IsPrimitive :=
    isPrimitive_of_pos_entries fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M_unif2]
  have hdob : M_unif2ᵀ.dobrushinCoeff = 0 := by
    have h := dobrushinCoeff_eq_one_sub_of_pair (P := M_unif2ᵀ) (c := 1) (x₀ := 0) (y₀ := 0)
      (fun x y => by fin_cases x <;> fin_cases y <;> norm_num [M_unif2, Fin.sum_univ_two])
      (by norm_num [M_unif2, Fin.sum_univ_two])
    linarith
  have hlt1 : ∀ i j : Fin 2, M_unif2 i j < 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [M_unif2]
  have hfrob : ∑ i : Fin 2, ∑ j : Fin 2, P_step i j ^ 2 = 1 := by
    simp only [Fin.sum_univ_two, P_step, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_sq, zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [div_pow, one_pow, hs2_sq]
    norm_num
  have hPcol : ∀ j : Fin 2, ∑ i : Fin 2, P_step i j = 0 := fun j => by
    fin_cases j <;> simp [P_step, Fin.sum_univ_two]
  have hsupp : ∀ i j : Fin 2, M_unif2 i j = 0 → P_step i j = 0 := fun i j h => by
    fin_cases i <;> fin_cases j <;> norm_num [M_unif2] at h
  have hcol0 : ∑ i : Fin 2, |P_step i 0| = Real.sqrt 2 := by
    simp only [Fin.sum_univ_two, P_step, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, abs_neg, abs_of_pos (div_pos one_pos hs2_pos)]
    field_simp [hs2_ne]
    nlinarith [hs2_sq]
  have hcol1 : ∑ i : Fin 2, |P_step i 1| = 0 := by
    simp [P_step, Fin.sum_univ_two]
  have hl1 : Matrix.l1OpNorm P_step = Real.sqrt 2 := by
    rw [Matrix.l1OpNorm_eq_sup'_colSum]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
    · fin_cases j
      · exact hcol0.le
      · change ∑ i : Fin 2, |P_step i 1| ≤ Real.sqrt 2
        rw [hcol1]; exact hs2_pos.le
    · exact hcol0.ge.trans
        (Finset.le_sup' (fun j : Fin 2 => ∑ i : Fin 2, |P_step i j|) (Finset.mem_univ (0 : Fin 2)))
  have hrhs : Real.sqrt ((Fintype.card (Fin 2) : ℝ) / 2) *
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, P_step i j ^ 2) = 1 := by
    rw [hfrob, Fintype.card_fin]
    norm_num
  have hgt : Real.sqrt ((Fintype.card (Fin 2) : ℝ) / 2) *
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, P_step i j ^ 2) < Matrix.l1OpNorm P_step := by
    rw [hrhs, hl1]
    have h1 : (1 : ℝ) = Real.sqrt 1 := by norm_num
    rw [h1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiff01 : ∑ i : Fin 2, |P_step i 0 - P_step i 1| = Real.sqrt 2 := by
    simp only [Fin.sum_univ_two, P_step, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, abs_neg, abs_of_pos (div_pos one_pos hs2_pos)]
    field_simp [hs2_ne]
    nlinarith [hs2_sq]
  have hdiff10 : ∑ i : Fin 2, |P_step i 1 - P_step i 0| = Real.sqrt 2 := by
    simp only [Fin.sum_univ_two, P_step, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_sub, neg_neg, abs_neg, abs_of_pos (div_pos one_pos hs2_pos)]
    field_simp [hs2_ne]
    nlinarith [hs2_sq]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun jk : Fin 2 × Fin 2 => ∑ i : Fin 2, |P_step i jk.1 - P_step i jk.2|) = Real.sqrt 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun jk _ => ?_) ?_
    · rcases jk with ⟨j, k⟩
      fin_cases j <;> fin_cases k
      · simp [hs2_pos.le]
      · exact hdiff01.le
      · exact hdiff10.le
      · simp [hs2_pos.le]
    · exact hdiff01.ge.trans (Finset.le_sup'
        (fun jk : Fin 2 × Fin 2 => ∑ i : Fin 2, |P_step i jk.1 - P_step i jk.2|)
        (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
  have htau : (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty
      (fun jk : Fin 2 × Fin 2 => ∑ i : Fin 2, |P_step i jk.1 - P_step i jk.2|) =
      1 / Real.sqrt 2 := by
    rw [hsup]
    field_simp [hs2_ne]
    linarith [hs2_sq]
  have htau_le : (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty
      (fun jk : Fin 2 × Fin 2 => ∑ i : Fin 2, |P_step i jk.1 - P_step i jk.2|) ≤ 1 := by
    rw [htau]
    have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
      have h1 : (1 : ℝ) = Real.sqrt 1 := by norm_num
      rw [h1]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_one hs2_pos).mpr h1le
  exact ⟨hcol, hprim, hdob, hlt1, hfrob, hPcol, hsupp, hl1, hrhs, hgt, htau, htau_le⟩

/-! ### 2. Shared Asymmetric Witness `M_asym` and Maximum-Entropy Derivative Sign -/

/-- Strictly positive asymmetric column-stochastic `2 × 2` matrix satisfying `(A1)`–`(A3)`. -/
noncomputable def M_asym : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 4, 1 / 2], ![1 / 4, 1 / 2]]

/-- Strictly positive stationary distribution `![2 / 3, 1 / 3]` of `M_asym`. -/
noncomputable def u_asym : Fin 2 → ℝ := ![2 / 3, 1 / 3]

private lemma M_asym_standing :
    M_asym ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      M_asym.IsPrimitive ∧
      M_asymᵀ.dobrushinCoeff < 1 ∧
      (∀ i j : Fin 2, M_asym i j < 1) ∧
      M_asym *ᵥ u_asym = u_asym ∧
      ∑ i : Fin 2, u_asym i = 1 ∧
      (∀ i : Fin 2, 0 < u_asym i) := by
  have hcol : M_asym ∈ Matrix.colStochastic ℝ (Fin 2) :=
    colStochastic_finTwo (by norm_num [M_asym]) (by norm_num [M_asym]) (by norm_num [M_asym])
      (by norm_num [M_asym]) (by norm_num [M_asym]) (by norm_num [M_asym])
  have hprim : M_asym.IsPrimitive :=
    isPrimitive_of_pos_entries fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M_asym]
  have hdob : M_asymᵀ.dobrushinCoeff = 1 / 4 := by
    have h := dobrushinCoeff_eq_one_sub_of_pair (P := M_asymᵀ) (c := 3 / 4) (x₀ := 0) (y₀ := 1)
      (fun x y => by fin_cases x <;> fin_cases y <;> norm_num [M_asym, Fin.sum_univ_two])
      (by norm_num [M_asym, Fin.sum_univ_two])
    linarith
  have hlt1 : ∀ i j : Fin 2, M_asym i j < 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [M_asym]
  have hinv : M_asym *ᵥ u_asym = u_asym :=
    mulVec_eq_finTwo (by norm_num [M_asym, u_asym]) (by norm_num [M_asym, u_asym])
  have hsum : ∑ i : Fin 2, u_asym i = 1 := by norm_num [u_asym, Fin.sum_univ_two]
  have hpos : ∀ i : Fin 2, 0 < u_asym i := fun i => by fin_cases i <;> norm_num [u_asym]
  exact ⟨hcol, hprim, by linarith, hlt1, hinv, hsum, hpos⟩

/-- Counterexample refuting the dropped minus sign in the first-order Shannon-entropy variation
(`revised_arxiv.tex:L542-556`, Section 3.1 Eq. `\eqref{eq:max_entropy}`): on `M_asym` and the
unit-Frobenius perturbation `P_ent` satisfying `(A1)`–`(A3)` and `(C1)`–`(C3)`, the exact
derivative of `ε ↦ -∑_i (u_i + ε v₁_i) log(u_i + ε v₁_i)` at `ε = 0` is `-(f ⬝ᵥ v₁) < 0`,
whereas `f ⬝ᵥ v₁ = (2 / 9) log 2 > 0`. -/
theorem max_entropy_deriv_sign_counterexample :
    let P_ent : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]]
    let G_asym : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 - M_asym + Matrix.of fun i (_ : Fin 2) => u_asym i)⁻¹
    let v₁ : Fin 2 → ℝ := G_asym *ᵥ (P_ent *ᵥ u_asym)
    let f : Fin 2 → ℝ := fun i => Real.log (u_asym i)
    M_asym ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      M_asym.IsPrimitive ∧
      M_asymᵀ.dobrushinCoeff < 1 ∧
      (∀ i j : Fin 2, M_asym i j < 1) ∧
      M_asym *ᵥ u_asym = u_asym ∧
      ∑ i : Fin 2, u_asym i = 1 ∧
      (∀ i : Fin 2, 0 < u_asym i) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, P_ent i j ^ 2 = 1) ∧
      (∀ j : Fin 2, ∑ i : Fin 2, P_ent i j = 0) ∧
      (∀ i j : Fin 2, M_asym i j = 0 → P_ent i j = 0) ∧
      v₁ = ![2 / 9, -2 / 9] ∧
      ∑ i : Fin 2, v₁ i = 0 ∧
      HasDerivAt
        (fun ε : ℝ => -∑ i : Fin 2, (u_asym i + ε * v₁ i) * Real.log (u_asym i + ε * v₁ i))
        (-(f ⬝ᵥ v₁)) 0 ∧
      f ⬝ᵥ v₁ = (2 / 9 : ℝ) * Real.log 2 ∧
      -(f ⬝ᵥ v₁) < 0 ∧
      0 < f ⬝ᵥ v₁ ∧
      -(f ⬝ᵥ v₁) ≠ f ⬝ᵥ v₁ := by
  intro P_ent G_asym v₁ f
  obtain ⟨hcol, hprim, hdob, hlt1, hinv, hsum, hpos⟩ := M_asym_standing
  have hfrob : ∑ i : Fin 2, ∑ j : Fin 2, P_ent i j ^ 2 = 1 := by
    norm_num [P_ent, Fin.sum_univ_two]
  have hPcol : ∀ j : Fin 2, ∑ i : Fin 2, P_ent i j = 0 := fun j => by
    fin_cases j <;> norm_num [P_ent, Fin.sum_univ_two]
  have hsupp : ∀ i j : Fin 2, M_asym i j = 0 → P_ent i j = 0 := fun i j h => by
    fin_cases i <;> fin_cases j <;> norm_num [M_asym] at h
  have hG_eq : G_asym = Matrix.of ![![10 / 9, -2 / 9], ![-1 / 9, 11 / 9]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M_asym, u_asym, Matrix.mul_apply, Fin.sum_univ_two]
  have hv₁ : v₁ = ![2 / 9, -2 / 9] := by
    change G_asym *ᵥ (P_ent *ᵥ u_asym) = ![2 / 9, -2 / 9]
    rw [hG_eq]
    have hPu : P_ent *ᵥ u_asym = ![1 / 6, -1 / 6] :=
      mulVec_eq_finTwo (by norm_num [P_ent, u_asym]) (by norm_num [P_ent, u_asym])
    rw [hPu]
    exact mulVec_eq_finTwo (by norm_num) (by norm_num)
  have hv₁_sum : ∑ i : Fin 2, v₁ i = 0 := by
    rw [hv₁]
    norm_num [Fin.sum_univ_two]
  have hderiv : HasDerivAt
      (fun ε : ℝ => -∑ i : Fin 2, (u_asym i + ε * v₁ i) * Real.log (u_asym i + ε * v₁ i))
      (-(f ⬝ᵥ v₁)) 0 := by
    have hterm : ∀ i : Fin 2, HasDerivAt
        (fun ε : ℝ => (u_asym i + ε * v₁ i) * Real.log (u_asym i + ε * v₁ i))
        (v₁ i * Real.log (u_asym i) + v₁ i) 0 := fun i => by
      have hlin : HasDerivAt (fun ε : ℝ => u_asym i + ε * v₁ i) (v₁ i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v₁ i)).const_add (u_asym i)
      have hne0 : u_asym i + 0 * v₁ i ≠ 0 := by simpa using (hpos i).ne'
      have hlog : HasDerivAt (fun ε : ℝ => Real.log (u_asym i + ε * v₁ i))
          ((u_asym i + 0 * v₁ i)⁻¹ * v₁ i) 0 := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hne0).comp 0 hlin
      have hmul := hlin.mul hlog
      convert hmul using 1
      simp only [zero_mul, add_zero]
      field_simp [(hpos i).ne']
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
    have hval : ∑ i : Fin 2, (v₁ i * Real.log (u_asym i) + v₁ i) = f ⬝ᵥ v₁ := by
      rw [Finset.sum_add_distrib, hv₁_sum, add_zero, dotProduct]
      refine Finset.sum_congr rfl fun i _ => by simp [f, mul_comm]
    rw [hval] at hsum_d
    exact hsum_d.neg
  have hdot : f ⬝ᵥ v₁ = (2 / 9 : ℝ) * Real.log 2 := by
    rw [hv₁, dotProduct, Fin.sum_univ_two]
    simp only [f, u_asym, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.log_div (by norm_num) (by norm_num), one_div, Real.log_inv]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos_dot : 0 < f ⬝ᵥ v₁ := by rw [hdot]; positivity
  have hneg_dot : -(f ⬝ᵥ v₁) < 0 := by linarith
  have hne_dot : -(f ⬝ᵥ v₁) ≠ f ⬝ᵥ v₁ := by linarith
  exact ⟨hcol, hprim, hdob, hlt1, hinv, hsum, hpos, hfrob, hPcol, hsupp, hv₁, hv₁_sum,
    hderiv, hdot, hneg_dot, hpos_dot, hne_dot⟩

/-! ### 3. Target KL Divergence Quadratic Approximation -/

/-- Counterexample showing on two distinct strictly positive probability distributions `u ≠ w` and a
mass-conserving direction `v` (`∑ i, v i = 0`) that `InformationTheory.discreteKLDiv (u + ε v) w`
has positive zeroth-order value `D_KL(u, w) > 0`, a nonzero first-order directional derivative
breaking `±v` symmetry, and disagrees with both uncentered and centered `w⁻¹`-weighted quadratic
forms at `ε = 1 / 10` (`revised_arxiv.tex:L608-610`, Remark in Section 3.2). -/
theorem erratum8_target_kl_expansion :
    let u : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let w : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let v : Fin 2 → ℝ := ![1, -1]
    (∀ i : Fin 2, 0 < u i) ∧
      ∑ i : Fin 2, u i = 1 ∧
      (∀ i : Fin 2, 0 < w i) ∧
      ∑ i : Fin 2, w i = 1 ∧
      u ≠ w ∧
      ∑ i : Fin 2, v i = 0 ∧
      (1 / 2 : ℝ) * ∑ i : Fin 2, (0 * v i) ^ 2 / w i = 0 ∧
      InformationTheory.discreteKLDiv u w = (1 / 3 : ℝ) * Real.log 2 ∧
      0 < InformationTheory.discreteKLDiv u w ∧
      ∑ i : Fin 2, v i * Real.log (u i / w i) = -2 * Real.log 2 ∧
      ∑ i : Fin 2, v i * Real.log (u i / w i) ≠ 0 ∧
      HasDerivAt
        (fun ε : ℝ => InformationTheory.discreteKLDiv (fun i => u i + ε * v i) w)
        (∑ i : Fin 2, v i * Real.log (u i / w i)) 0 ∧
      (1 / 2 : ℝ) * ∑ i : Fin 2, ((1 / 10 : ℝ) * (-v i)) ^ 2 / w i =
        (1 / 2 : ℝ) * ∑ i : Fin 2, ((1 / 10 : ℝ) * v i) ^ 2 / w i ∧
      InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * v i) w <
        InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * (-v i)) w ∧
      InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * v i) w ≠
        InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * (-v i)) w ∧
      InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * v i) w ≠
        (1 / 2 : ℝ) * ∑ i : Fin 2, ((1 / 10 : ℝ) * v i) ^ 2 / w i ∧
      InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * v i) w ≠
        (1 / 2 : ℝ) * ∑ i : Fin 2, (u i - w i + (1 / 10 : ℝ) * v i) ^ 2 / w i := by
  intro u w v
  have hu_pos : ∀ i : Fin 2, 0 < u i := fun i => by fin_cases i <;> norm_num [u]
  have hu_sum : ∑ i : Fin 2, u i = 1 := by norm_num [u, Fin.sum_univ_two]
  have hw_pos : ∀ i : Fin 2, 0 < w i := fun i => by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i : Fin 2, w i = 1 := by norm_num [w, Fin.sum_univ_two]
  have hu_ne_w : u ≠ w := by
    intro h
    have h0 := congr_fun h 0
    norm_num [u, w] at h0
  have hv_sum : ∑ i : Fin 2, v i = 0 := by norm_num [v, Fin.sum_univ_two]
  have hquad0 : (1 / 2 : ℝ) * ∑ i : Fin 2, (0 * v i) ^ 2 / w i = 0 := by simp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl0_eq : InformationTheory.discreteKLDiv u w = (1 / 3 : ℝ) * Real.log 2 := by
    rw [InformationTheory.discreteKLDiv_eq_sum, Fin.sum_univ_two]
    simp only [u, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 3 : ℝ) / (2 / 3 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      show (2 / 3 : ℝ) / (1 / 3 : ℝ) = 2 by norm_num, Real.log_inv]
    ring
  have hkl0_pos : 0 < InformationTheory.discreteKLDiv u w := by
    rw [hkl0_eq]
    positivity
  have hdir_eq : ∑ i : Fin 2, v i * Real.log (u i / w i) = -2 * Real.log 2 := by
    rw [Fin.sum_univ_two]
    simp only [u, w, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 3 : ℝ) / (2 / 3 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      show (2 / 3 : ℝ) / (1 / 3 : ℝ) = 2 by norm_num, Real.log_inv]
    ring
  have hdir_ne : ∑ i : Fin 2, v i * Real.log (u i / w i) ≠ 0 := by
    rw [hdir_eq]
    linarith
  have hderiv :
      HasDerivAt
        (fun ε : ℝ => InformationTheory.discreteKLDiv (fun i => u i + ε * v i) w)
        (∑ i : Fin 2, v i * Real.log (u i / w i)) 0 := by
    have hterm : ∀ i : Fin 2, HasDerivAt
        (fun ε : ℝ => (u i + ε * v i) * Real.log ((u i + ε * v i) / w i))
        (v i * Real.log (u i / w i) + v i) 0 := fun i => by
      have h1 : HasDerivAt (fun ε : ℝ => u i + ε * v i) (v i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (u i)
      have hdiv : HasDerivAt (fun ε : ℝ => (u i + ε * v i) / w i) (v i / w i) 0 :=
        h1.div_const (w i)
      have hdiv0 : (u i + 0 * v i) / w i ≠ 0 := by
        simpa using (div_pos (hu_pos i) (hw_pos i)).ne'
      have hlog : HasDerivAt
          (fun ε : ℝ => Real.log ((u i + ε * v i) / w i))
          (((u i + 0 * v i) / w i)⁻¹ * (v i / w i)) 0 := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hdiv0).comp 0 hdiv
      have hmul := h1.mul hlog
      convert hmul using 1
      simp only [zero_mul, add_zero]
      field_simp [(hu_pos i).ne', (hw_pos i).ne']
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
    have hsum_val :
        ∑ i : Fin 2, (v i * Real.log (u i / w i) + v i) =
          ∑ i : Fin 2, v i * Real.log (u i / w i) := by
      rw [Finset.sum_add_distrib, hv_sum, add_zero]
    rw [hsum_val] at hsum
    simpa only [InformationTheory.discreteKLDiv_eq_sum] using hsum
  have hquad_symm :
      (1 / 2 : ℝ) * ∑ i : Fin 2, ((1 / 10 : ℝ) * (-v i)) ^ 2 / w i =
        (1 / 2 : ℝ) * ∑ i : Fin 2, ((1 / 10 : ℝ) * v i) ^ 2 / w i := by
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    ring
  have hkl_plus :
      30 * InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * v i) w =
        Real.log ((13 / 20 : ℝ) ^ 13 * (17 / 10 : ℝ) ^ 17) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, Fin.sum_univ_two]
    simp only [u, w, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 3 + (1 / 10 : ℝ) * 1) / (2 / 3 : ℝ) = 13 / 20 by norm_num,
      show (2 / 3 + (1 / 10 : ℝ) * (-1)) / (1 / 3 : ℝ) = 17 / 10 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    ring
  have hkl_minus :
      30 * InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * (-v i)) w =
        Real.log ((7 / 20 : ℝ) ^ 7 * (23 / 10 : ℝ) ^ 23) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, Fin.sum_univ_two]
    simp only [u, w, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 3 + (1 / 10 : ℝ) * (-1)) / (2 / 3 : ℝ) = 7 / 20 by norm_num,
      show (2 / 3 + (1 / 10 : ℝ) * (- -1)) / (1 / 3 : ℝ) = 23 / 10 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    ring
  have hkl_lt_neg :
      InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * v i) w <
        InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * (-v i)) w := by
    have hlt_prod :
        (13 / 20 : ℝ) ^ 13 * (17 / 10 : ℝ) ^ 17 < (7 / 20 : ℝ) ^ 7 * (23 / 10 : ℝ) ^ 23 := by
      norm_num
    have hlog_lt := Real.log_lt_log (by norm_num) hlt_prod
    linarith
  have hkl_ne_neg :
      InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * v i) w ≠
        InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * (-v i)) w :=
    hkl_lt_neg.ne
  have hquad_val :
      (1 / 2 : ℝ) * ∑ i : Fin 2, ((1 / 10 : ℝ) * v i) ^ 2 / w i = 9 / 400 := by
    norm_num [w, v, Fin.sum_univ_two]
  have hkl_ne_quad :
      InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * v i) w ≠
        (1 / 2 : ℝ) * ∑ i : Fin 2, ((1 / 10 : ℝ) * v i) ^ 2 / w i := by
    have hexp1 : (13 / 40 : ℝ) < (Real.exp (27 / 40))⁻¹ := by
      rw [← Real.exp_neg]
      have h := Real.add_one_lt_exp (show (-27 / 40 : ℝ) ≠ 0 by norm_num)
      linarith
    have hexp2 : Real.exp (27 / 40) < (13 / 40 : ℝ)⁻¹ := by
      have h := (inv_lt_inv₀ (inv_pos.mpr (Real.exp_pos (27 / 40))) (by norm_num)).mpr hexp1
      simpa using h
    have hlt_prod : Real.exp (27 / 40) < (13 / 20 : ℝ) ^ 13 * (17 / 10 : ℝ) ^ 17 :=
      hexp2.trans (by norm_num)
    have hlog_gt := Real.log_lt_log (Real.exp_pos (27 / 40)) hlt_prod
    rw [Real.log_exp, ← hkl_plus] at hlog_gt
    linarith [hquad_val]
  have hcentered_val :
      (1 / 2 : ℝ) * ∑ i : Fin 2, (u i - w i + (1 / 10 : ℝ) * v i) ^ 2 / w i = 49 / 400 := by
    norm_num [u, w, v, Fin.sum_univ_two]
  have hkl_ne_centered :
      InformationTheory.discreteKLDiv (fun i => u i + (1 / 10 : ℝ) * v i) w ≠
        (1 / 2 : ℝ) * ∑ i : Fin 2, (u i - w i + (1 / 10 : ℝ) * v i) ^ 2 / w i := by
    have hexp1 : (1 + 147 / 1280 : ℝ) < Real.exp (147 / 1280) := by
      have h := Real.add_one_lt_exp (show (147 / 1280 : ℝ) ≠ 0 by norm_num)
      linarith
    have hexp32 : (1 + 147 / 1280 : ℝ) ^ 32 < Real.exp (147 / 40) := by
      have hp := pow_lt_pow_left₀ hexp1 (by norm_num) (by decide : 32 ≠ 0)
      rw [← Real.exp_nat_mul] at hp
      convert hp using 2
      norm_num
    have hlt_prod : (13 / 20 : ℝ) ^ 13 * (17 / 10 : ℝ) ^ 17 < Real.exp (147 / 40) :=
      lt_trans (by norm_num) hexp32
    have hlog_lt := Real.log_lt_log (by norm_num) hlt_prod
    rw [Real.log_exp, ← hkl_plus] at hlog_lt
    linarith [hcentered_val]
  exact ⟨hu_pos, hu_sum, hw_pos, hw_sum, hu_ne_w, hv_sum, hquad0, hkl0_eq, hkl0_pos,
    hdir_eq, hdir_ne, hderiv, hquad_symm, hkl_lt_neg, hkl_ne_neg, hkl_ne_quad, hkl_ne_centered⟩

/-! ### 4. Singularity of the Entropy-Production Lagrange System -/

/-- Column-support coefficient `β_j = u_j^2 / |Z_j^c|` on `M_asym` (`|Z_j^c| = 2`). -/
noncomputable def beta_asym (j : Fin 2) : ℝ := u_asym j ^ 2 / 2

/-- Diagonal coefficient `ξ_k = ∑_j u_j^2` on strictly positive `M_asym`. -/
noncomputable def xi_asym (_k : Fin 2) : ℝ := ∑ j : Fin 2, u_asym j ^ 2

/-- Rank-one row entry `γ_i = ∑_j β_j` on strictly positive `M_asym`. -/
noncomputable def gamma_asym (_i : Fin 2) : ℝ := ∑ j : Fin 2, beta_asym j

/-- Coefficient matrix `diag(ξ) - 1 γᵀ` of the Lagrange multiplier system on `M_asym`. -/
noncomputable def S_mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal xi_asym - Matrix.of (fun _ i => gamma_asym i)

/-- Counterexample showing that on `M_asym` (satisfying all standing assumptions `(A1)`–`(A3)` of
`revised_arxiv.tex:L273-285`) the Lagrange multiplier matrix `S_mat` of Section 3.3
(`revised_arxiv.tex:L688-714`, Eqs. `\eqref{eq:3}`, `\eqref{eq:linear_equation}`) has the all-ones
vector in its kernel (`S_mat.det = 0`), `∑_i γ_i = 5 / 9 ≠ 1`, and the sign-flipped matrix
`diag(ξ) + 1 γᵀ` is distinct from `S_mat`. -/
theorem erratum6_lagrange_system_singular :
    M_asym ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      M_asym.IsPrimitive ∧
      M_asymᵀ.dobrushinCoeff < 1 ∧
      (∀ i j : Fin 2, M_asym i j < 1) ∧
      M_asym *ᵥ u_asym = u_asym ∧
      (∀ i : Fin 2, 0 < u_asym i) ∧
      (∀ i j : Fin 2, 0 < M_asym i j) ∧
      (∀ j : Fin 2, (Finset.univ.filter fun i : Fin 2 => 0 < M_asym i j).card = 2) ∧
      (∀ k : Fin 2, xi_asym k = 5 / 9) ∧
      (∀ i : Fin 2, gamma_asym i = 5 / 18) ∧
      (∀ (q : Fin 2 → ℝ) (k : Fin 2),
        (S_mat *ᵥ q) k = xi_asym k * q k - ∑ j : Fin 2, beta_asym j * ∑ i : Fin 2, q i) ∧
      S_mat *ᵥ (fun _ : Fin 2 => (1 : ℝ)) = 0 ∧
      S_mat.det = 0 ∧
      ¬ IsUnit S_mat ∧
      ∑ i : Fin 2, gamma_asym i = 5 / 9 ∧
      ∑ i : Fin 2, gamma_asym i ≠ 1 ∧
      Matrix.diagonal xi_asym + Matrix.of (fun _ i => gamma_asym i) ≠ S_mat ∧
      (Matrix.diagonal xi_asym + Matrix.of (fun _ i => gamma_asym i)).det = 50 / 81 := by
  obtain ⟨hcol, hprim, hdob, hlt1, hinv, -, hu_pos⟩ := M_asym_standing
  have hpos : ∀ i j : Fin 2, 0 < M_asym i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [M_asym]
  have hsupp : ∀ j : Fin 2, (Finset.univ.filter fun i : Fin 2 => 0 < M_asym i j).card = 2 := by
    intro j
    have hfilt : (Finset.univ.filter fun i : Fin 2 => 0 < M_asym i j) = Finset.univ := by
      ext i; simp [hpos i j]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hxi : ∀ k : Fin 2, xi_asym k = 5 / 9 := fun k => by
    norm_num [xi_asym, Fin.sum_univ_two, u_asym]
  have hgamma : ∀ i : Fin 2, gamma_asym i = 5 / 18 := fun i => by
    norm_num [gamma_asym, beta_asym, Fin.sum_univ_two, u_asym]
  have hact : ∀ (q : Fin 2 → ℝ) (k : Fin 2),
      (S_mat *ᵥ q) k = xi_asym k * q k - ∑ j : Fin 2, beta_asym j * ∑ i : Fin 2, q i := by
    intro q k
    fin_cases k <;>
      simp [S_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, gamma_asym, beta_asym] <;>
      ring
  have hker : S_mat *ᵥ (fun _ : Fin 2 => (1 : ℝ)) = 0 := by
    ext k
    rw [hact]
    simp [xi_asym, beta_asym, Fin.sum_univ_two]
  have hdet : S_mat.det = 0 := by
    rw [Matrix.det_fin_two]
    simp [S_mat, hxi 0, hxi 1, hgamma 0, hgamma 1]
    ring
  have hnot_unit : ¬ IsUnit S_mat := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  have hgsum : ∑ i : Fin 2, gamma_asym i = 5 / 9 := by
    rw [Fin.sum_univ_two, hgamma 0, hgamma 1]
    norm_num
  have hflip_ne : Matrix.diagonal xi_asym + Matrix.of (fun _ i => gamma_asym i) ≠ S_mat := by
    intro heq
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
    simp [S_mat, hgamma 1] at h01
    norm_num at h01
  have hflip_det :
      (Matrix.diagonal xi_asym + Matrix.of (fun _ i => gamma_asym i)).det = 50 / 81 := by
    rw [Matrix.det_fin_two]
    simp [hxi 0, hxi 1, hgamma 0, hgamma 1]
    ring
  exact ⟨hcol, hprim, hdob, hlt1, hinv, hu_pos, hpos, hsupp, hxi, hgamma, hact, hker, hdet,
    hnot_unit, hgsum, by linarith, hflip_ne, hflip_det⟩

/-! ### 5. Ulam Transition Matrix Row vs. Column Normalization -/

/-- Counterexample showing on a non-uniform two-state partition with cell measures
`u = ![1 / 3, 2 / 3]` and joint transition mass matrix `K` (whose row and column sums both equal
`u`) that the row-normalized Ulam matrix `M_row i j = K i j / u i`
(`revised_arxiv.tex:L762-764`, `\eqref{projected transfer operator}`) is row-stochastic with
`M_rowᵀ *ᵥ u = u` but fails column-stochasticity and `M_row *ᵥ u = u`, whereas the
column-normalized Ulam matrix `M_col i j = K i j / u j`
(`revised_arxiv.tex:L263-269`, `L831-833`, `\eqref{eq:transition_matrix_1D}`) is column-stochastic
with `M_col *ᵥ u = u`. -/
theorem erratum9_ulam_row_vs_col_normalization :
    let u : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 6, 1 / 6], ![1 / 6, 1 / 2]]
    let M_row : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => K i j / u i
    let M_col : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => K i j / u j
    (∀ i : Fin 2, 0 < u i) ∧
      ∑ i : Fin 2, u i = 1 ∧
      (∀ i j : Fin 2, 0 ≤ K i j) ∧
      (∀ i : Fin 2, ∑ j : Fin 2, K i j = u i) ∧
      (∀ j : Fin 2, ∑ i : Fin 2, K i j = u j) ∧
      M_row = Matrix.of ![![1 / 2, 1 / 2], ![1 / 4, 3 / 4]] ∧
      M_col = Matrix.of ![![1 / 2, 1 / 4], ![1 / 2, 3 / 4]] ∧
      M_row ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      M_rowᵀ *ᵥ u = u ∧
      ∑ i : Fin 2, M_row i 0 ≠ 1 ∧
      M_row ∉ Matrix.colStochastic ℝ (Fin 2) ∧
      (M_row *ᵥ u) 0 ≠ u 0 ∧
      M_row *ᵥ u ≠ u ∧
      M_col ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      M_col *ᵥ u = u ∧
      M_col = Matrix.diagonal u * M_row * (Matrix.diagonal u)⁻¹ := by
  intro u K M_row M_col
  have hu_pos : ∀ i : Fin 2, 0 < u i := fun i => by fin_cases i <;> norm_num [u]
  have hu_sum : ∑ i : Fin 2, u i = 1 := by norm_num [u, Fin.sum_univ_two]
  have hK_nn : ∀ i j : Fin 2, 0 ≤ K i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [K]
  have hK_row : ∀ i : Fin 2, ∑ j : Fin 2, K i j = u i := fun i => by
    fin_cases i <;> norm_num [K, u, Fin.sum_univ_two]
  have hK_col : ∀ j : Fin 2, ∑ i : Fin 2, K i j = u j := fun j => by
    fin_cases j <;> norm_num [K, u, Fin.sum_univ_two]
  have hM_row_eq : M_row = Matrix.of ![![1 / 2, 1 / 2], ![1 / 4, 3 / 4]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M_row, K, u]
  have hM_col_eq : M_col = Matrix.of ![![1 / 2, 1 / 4], ![1 / 2, 3 / 4]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M_col, K, u]
  have hM_row_stoch : M_row ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [hM_row_eq]
    exact rowStochastic_finTwo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hM_rowT_u : M_rowᵀ *ᵥ u = u := by
    rw [hM_row_eq]
    exact mulVec_eq_finTwo (by norm_num [u]) (by norm_num [u])
  have hM_row_col0_ne : ∑ i : Fin 2, M_row i 0 ≠ 1 := by
    rw [hM_row_eq]
    norm_num [Fin.sum_univ_two]
  have hM_row_not_col : M_row ∉ Matrix.colStochastic ℝ (Fin 2) := fun h =>
    hM_row_col0_ne (Matrix.sum_col_of_mem_colStochastic h 0)
  have hM_row_u0_ne : (M_row *ᵥ u) 0 ≠ u 0 := by
    rw [hM_row_eq]
    norm_num [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hM_row_u_ne : M_row *ᵥ u ≠ u := fun h => hM_row_u0_ne (congr_fun h 0)
  have hM_col_stoch : M_col ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [hM_col_eq]
    exact colStochastic_finTwo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hM_col_u : M_col *ᵥ u = u := by
    rw [hM_col_eq]
    exact mulVec_eq_finTwo (by norm_num [u]) (by norm_num [u])
  have hsim : M_col = Matrix.diagonal u * M_row * (Matrix.diagonal u)⁻¹ := by
    have hu_ne : ∀ i : Fin 2, u i ≠ 0 := fun i => (hu_pos i).ne'
    rw [inv_diagonal_of_ne_zero hu_ne, hM_col_eq, hM_row_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u, Matrix.diagonal_mul, Matrix.mul_diagonal] <;> norm_num
  exact ⟨hu_pos, hu_sum, hK_nn, hK_row, hK_col, hM_row_eq, hM_col_eq, hM_row_stoch, hM_rowT_u,
    hM_row_col0_ne, hM_row_not_col, hM_row_u0_ne, hM_row_u_ne, hM_col_stoch, hM_col_u, hsim⟩

/-! ### 6. Omitted `ε / τ` Scaling Factor in Finite-Difference Drift Reconstruction -/

private lemma log_one_sub_smul_idemp {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q * Q = Q) {r : ℝ} (hr : |r| < 1) :
    NormedSpace.log (1 - r • Q) = Real.log (1 - r) • Q := by
  have hpow : ∀ j : ℕ, (r • Q) ^ (j + 1) = r ^ (j + 1) • Q := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, hQ, smul_smul, pow_succ]
      rw [show r ^ j * r * r = r ^ (j + 1 + 1) by ring]
  have hreal : HasSum (fun j : ℕ => r ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) (-Real.log (1 - r)) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one hr
  have hmat : HasSum (fun j : ℕ => ((j + 1 : ℚ)⁻¹) • (1 - (1 - r • Q)) ^ (j + 1))
      ((-Real.log (1 - r)) • Q) := by
    have hmap := hreal.map
      (AddMonoidHom.mk' (fun s : ℝ => s • Q) fun s t => add_smul s t Q)
      (continuous_id.smul continuous_const)
    refine hmap.congr_fun fun j => ?_
    dsimp only [Function.comp_def, AddMonoidHom.mk'_apply]
    rw [sub_sub_cancel, hpow j, ← Rat.cast_smul_eq_qsmul ℝ, smul_smul]
    congr 1
    push_cast
    rw [div_eq_inv_mul]
  rw [NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow, hmat.tsum_eq, neg_smul, neg_neg]

/-- Counterexample confirming the omitted `ε / τ` scaling factor in the finite-difference drift
reconstruction ansatz (`revised_arxiv.tex:L802`, Remark 5 Eq. `\eqref{eq:drift_recons}` vs.
`L797` and Appendix A Eq. `\eqref{eq:exp_derivation}` `L1187`): on the symmetric two-state Markov
matrix `M_sym` and unit-Frobenius perturbation `P_drift` satisfying `(A1)`–`(A3)` and `(C1)`–`(C3)`
with `τ = 1 / 2`, `ε = 1 / 10`, and box centers `c = ![0, 1]`, the exact logarithmic generator
difference `ΔL = (1 / τ) • (log(M_sym + ε • P_drift) - log M_sym)` yields mean-velocity increment
`log(5 / 4) < 1 / 4`, whereas `∑_j P_drift j 0 * (c j - c 0) = 1 / 2`. -/
theorem drift_recons_scaling_counterexample :
    let M_sym : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    let P_drift : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1 / 2, 1 / 2], ![1 / 2, -1 / 2]]
    let τ : ℝ := 1 / 2
    let ε : ℝ := 1 / 10
    let c : Fin 2 → ℝ := ![0, 1]
    let ΔL : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / τ) • (NormedSpace.log (M_sym + ε • P_drift) - NormedSpace.log M_sym)
    M_sym ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      M_sym.IsPrimitive ∧
      M_symᵀ.dobrushinCoeff = 1 / 2 ∧
      M_symᵀ.dobrushinCoeff < 1 ∧
      (∀ i j : Fin 2, M_sym i j < 1) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, P_drift i j ^ 2 = 1) ∧
      (∀ j : Fin 2, ∑ i : Fin 2, P_drift i j = 0) ∧
      (∀ i j : Fin 2, M_sym i j = 0 → P_drift i j = 0) ∧
      M_sym + ε • P_drift ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      NormedSpace.log M_sym = (Real.log 2) • P_drift ∧
      NormedSpace.log (M_sym + ε • P_drift) = (Real.log (5 / 2)) • P_drift ∧
      ΔL = (2 * Real.log (5 / 4)) • P_drift ∧
      ∑ j : Fin 2, ΔL j 0 * (c j - c 0) = Real.log (5 / 4) ∧
      ∑ j : Fin 2, P_drift j 0 * (c j - c 0) = 1 / 2 ∧
      Real.log (5 / 4) < 1 / 4 ∧
      ∑ j : Fin 2, ΔL j 0 * (c j - c 0) ≠ ∑ j : Fin 2, P_drift j 0 * (c j - c 0) := by
  intro M_sym P_drift τ ε c ΔL
  have hcol : M_sym ∈ Matrix.colStochastic ℝ (Fin 2) :=
    colStochastic_finTwo (by norm_num [M_sym]) (by norm_num [M_sym]) (by norm_num [M_sym])
      (by norm_num [M_sym]) (by norm_num [M_sym]) (by norm_num [M_sym])
  have hprim : M_sym.IsPrimitive :=
    isPrimitive_of_pos_entries fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M_sym]
  have hdob : M_symᵀ.dobrushinCoeff = 1 / 2 := by
    have h := dobrushinCoeff_eq_one_sub_of_pair (P := M_symᵀ) (c := 1 / 2) (x₀ := 0) (y₀ := 1)
      (fun x y => by fin_cases x <;> fin_cases y <;> norm_num [M_sym, Fin.sum_univ_two])
      (by norm_num [M_sym, Fin.sum_univ_two])
    linarith
  have hlt1 : ∀ i j : Fin 2, M_sym i j < 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [M_sym]
  have hfrob : ∑ i : Fin 2, ∑ j : Fin 2, P_drift i j ^ 2 = 1 := by
    norm_num [P_drift, Fin.sum_univ_two]
  have hPcol : ∀ j : Fin 2, ∑ i : Fin 2, P_drift i j = 0 := fun j => by
    fin_cases j <;> norm_num [P_drift, Fin.sum_univ_two]
  have hsupp : ∀ i j : Fin 2, M_sym i j = 0 → P_drift i j = 0 := fun i j h => by
    fin_cases i <;> fin_cases j <;> norm_num [M_sym] at h
  have hpert_col : M_sym + ε • P_drift ∈ Matrix.colStochastic ℝ (Fin 2) :=
    colStochastic_finTwo (by norm_num [M_sym, P_drift, ε]) (by norm_num [M_sym, P_drift, ε])
      (by norm_num [M_sym, P_drift, ε]) (by norm_num [M_sym, P_drift, ε])
      (by norm_num [M_sym, P_drift, ε]) (by norm_num [M_sym, P_drift, ε])
  let Q : Matrix (Fin 2) (Fin 2) ℝ := -P_drift
  have hQ_idemp : Q * Q = Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, P_drift, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_eq : M_sym = 1 - (1 / 2 : ℝ) • Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M_sym, Q, P_drift]
  have hMp_eq : M_sym + ε • P_drift = 1 - (3 / 5 : ℝ) • Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M_sym, Q, P_drift, ε]
  have hlogM : NormedSpace.log M_sym = (Real.log 2) • P_drift := by
    rw [hM_eq, log_one_sub_smul_idemp hQ_idemp (by norm_num)]
    have hval : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hval, neg_smul, show Q = -P_drift from rfl, smul_neg, neg_neg]
  have hlogMp : NormedSpace.log (M_sym + ε • P_drift) = (Real.log (5 / 2)) • P_drift := by
    rw [hMp_eq, log_one_sub_smul_idemp hQ_idemp (by norm_num)]
    have hval : Real.log (1 - (3 / 5 : ℝ)) = -Real.log (5 / 2) := by
      rw [show (1 : ℝ) - 3 / 5 = (5 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hval, neg_smul, show Q = -P_drift from rfl, smul_neg, neg_neg]
  have hΔL : ΔL = (2 * Real.log (5 / 4)) • P_drift := by
    change (1 / τ) • (NormedSpace.log (M_sym + ε • P_drift) - NormedSpace.log M_sym) = _
    rw [hlogMp, hlogM, ← sub_smul, smul_smul]
    congr 1
    have hdiv : Real.log (5 / 2 : ℝ) - Real.log 2 = Real.log (5 / 4 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [hdiv]
    norm_num [τ]
  have hsum_ΔL : ∑ j : Fin 2, ΔL j 0 * (c j - c 0) = Real.log (5 / 4) := by
    rw [hΔL, Fin.sum_univ_two]
    simp only [c, P_drift, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    ring
  have hsum_P : ∑ j : Fin 2, P_drift j 0 * (c j - c 0) = 1 / 2 := by
    norm_num [c, P_drift, Fin.sum_univ_two]
  have hlog_lt : Real.log (5 / 4 : ℝ) < 1 / 4 := by
    have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num) (by norm_num)
    linarith
  have hne : ∑ j : Fin 2, ΔL j 0 * (c j - c 0) ≠ ∑ j : Fin 2, P_drift j 0 * (c j - c 0) := by
    rw [hsum_ΔL, hsum_P]
    linarith
  exact ⟨hcol, hprim, hdob, by linarith, hlt1, hfrob, hPcol, hsupp, hpert_col, hlogM, hlogMp, hΔL,
    hsum_ΔL, hsum_P, hlog_lt, hne⟩

end Papers.arxiv_2507_14040
