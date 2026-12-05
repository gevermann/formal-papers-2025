module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Bivariate
   $q$-Appell Polynomials", arXiv:2505.22500 (arXiv:2505.22500v1),
   https://arxiv.org/abs/2505.22500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22500.AlgebraicStructure
public import Papers.arxiv_2505_22500.Examples
public import Papers.arxiv_2505_22500.MehlerRogers

/-!
# Counterexamples for Compiled-Source Statement Discrepancies

This module provides compiling Lean 4 counterexamples on genuine intended-domain carriers
($q = 1 / 2 \in \mathbb{C}$ with $\lVert q \rVert = 1 / 2 < 1$, $q \ne 0$, $q \ne 1$,
$\forall n,\, [n]_q! \ne 0$, $u = 1 / 3 \in \mathbb{C}$ with $u \ne 0$, and genuine $q$-Euler and
order-$0$ determining sequences with nonzero constant term) for each compiled-source statement
discrepancy documented in `README.md#formalization-notes` (`arXiv:2505.22500v1`):

1. **Monomial $q$-Derivative Normalization**: `erratum1_monomial_qDeriv_counterexample`.
2. **Scaling Sequence Argument $a y$ and $\mathrm{A}_{3,q}(a; u)$**:
   `erratum2a_seqA_scaling_unscaled_counterexample`,
   `erratum2b_seqA_three_printed_counterexample`.
3. **Order-Addition Deformation Parameter $v$ vs. $u$**:
   `erratum3_order_add_mismatched_param_counterexample`.
4. **Characterization Generating Function $\mathrm{e}_q(t x)$ vs. $\mathrm{e}_q(t x, u)$**:
   `erratum4_charac_undeformed_qExp_counterexample`.
5. **Undeformed Umbral Product $*$ and Identity $\{X^n\}$ at $u \ne 1$**:
   `erratum5a_monomial_not_deformedQAppell_counterexample`,
   `erratum5b_undeformed_umbralMul_not_closed_counterexample`.
6. **Quasi-$q$-Appell Partial $q$-Derivative and Comparison Identities**:
   `erratum6a_trivariate_qDeriv_x_counterexample`,
   `erratum6b_quasi_exponent_counterexample`,
   `erratum6c_quasi_bivariate_swap_counterexample`.
7. **Trivariate Generating Function Extraneous $s$ and Mehler's Formula Factor**:
   `erratum7a_trivariate_gf_extraneous_s_counterexample`,
   `erratum7b_mehler_printed_z_counterexample`.
8. **$q$-Genocchi Non-Invertibility at $t = 0$ and Negative-Order Convolution at $n = 0$**:
   `erratum8_genocchi_not_unit_and_zero_deg_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2505.22500v1`):
  - Line 103: `erratum1_monomial_qDeriv_counterexample`.
  - Theorem 8 (`\label{theo_iden8}`, line 302; lines 333, 668, 717, 766):
    `erratum2a_seqA_scaling_unscaled_counterexample`,
    `erratum2b_seqA_three_printed_counterexample`.
  - Theorem 9 (`\label{theo_iden9}`, line 341; lines 688, 737, 786):
    `erratum3_order_add_mismatched_param_counterexample`.
  - Theorem 10(3) (`\label{theo-charac}`, line 383):
    `erratum4_charac_undeformed_qExp_counterexample`.
  - Section 2.3 & Theorem 12 (`\label{theo_prod_qappel}`, lines 439, 446, 459):
    `erratum5a_monomial_not_deformedQAppell_counterexample`,
    `erratum5b_undeformed_umbralMul_not_closed_counterexample`.
  - Section 3 (lines 524, 530, 531): `erratum6a_trivariate_qDeriv_x_counterexample`,
    `erratum6b_quasi_exponent_counterexample`, `erratum6c_quasi_bivariate_swap_counterexample`.
  - Section 3 Theorems 14 & 16 (lines 550, 583, 612):
    `erratum7a_trivariate_gf_extraneous_s_counterexample`,
    `erratum7b_mehler_printed_z_counterexample`.
  - Section 4.3 (lines 754, 762, 771):
    `erratum8_genocchi_not_unit_and_zero_deg_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22500

open Finset

private lemma norm_one_half_lt_one_err : ‖(1 / 2 : ℂ)‖ < 1 := by
  norm_num

private lemma qFactorial_one_half_ne_zero (n : ℕ) :
    QAnalogue.qFactorial (1 / 2 : ℂ) n ≠ 0 :=
  QCalculus.qFactorial_ne_zero_of_norm_lt_one norm_one_half_lt_one_err n

private lemma one_half_ne_one_err : (1 / 2 : ℂ) ≠ 1 := by
  norm_num

private lemma qInt_one_half_two : QAnalogue.qInt (1 / 2 : ℂ) 2 = 3 / 2 := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right]
  norm_num

private lemma qInt_one_half_three : QAnalogue.qInt (1 / 2 : ℂ) 3 = 7 / 4 := by
  rw [QAnalogue.qInt_succ, qInt_one_half_two]
  norm_num

/-- Counterexample for the missing $(1 - q)^{-n}$ factor in the monomial $q$-derivative formula:
at $q = 1 / 2 \in \mathbb{C}$, $k = 1$, $n = 1$, and $x = 1$, $(D_q^1 X^1)(1) = 1$, whereas
$\frac{(q; q)_1}{(q; q)_0} \cdot 1^0 = 1 / 2$. -/
theorem erratum1_monomial_qDeriv_counterexample :
    ((⇑(QAnalogue.polyQDeriv (1 / 2 : ℂ)))^[1] ((Polynomial.X : Polynomial ℂ) ^ 1)).eval 1 ≠
      (TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) 1 /
        TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) (1 - 1)) * (1 : ℂ) ^ (1 - 1) := by
  rw [iterate_polyQDeriv_X_pow]
  simp [TauCeti.qPochhammer_one, TauCeti.qPochhammer_zero]
  norm_num

/-- Counterexample for the unscaled argument $y$ (instead of $a y$) in the `seqA` expansion:
at $q = 1 / 2 \in \mathbb{C}$, $u = 1 / 3 \in \mathbb{C}$, $a = 2$, $n = 1$, $x = 0$, $y = 1$ on
the $q$-Euler polynomial $\mathrm{E}_{1, q}^{(1)}(x, y; u)$, the left-hand side is $1 / 2$ while
the unscaled sum evaluates to $-1 / 2$. -/
theorem erratum2a_seqA_scaling_unscaled_counterexample :
    deformedBivariateQEuler (1 / 2) (1 / 3) 1 1 0 1 ≠
      ∑ k ∈ Finset.range (1 + 1),
        QAnalogue.qBinom (1 / 2 : ℂ) 1 k * (1 / 3 : ℂ) ^ (k.choose 2) *
          seqA (1 / 2 : ℂ) 2 (1 / 3) k * (1 : ℂ) ^ k *
          deformedBivariateQEuler (1 / 2) (1 / 3) 1 (1 - k) 0 1 := by
  have heval : ∀ m : ℕ, deformedBivariateQEuler (1 / 2) (1 / 3) 1 m 0 1 =
      (deformedQEulerPoly (1 / 2) (1 / 3) 1 m).eval 1 := by
    intro m
    rw [deformedBivariateQEuler_def, deformedBivariateQAppellOrder_def,
      deformedBivariateQAppell_zero_left qFactorial_one_half_ne_zero, deformedQEulerPoly_def,
      deformedQAppellOrder_def]
  have h0 : (deformedQEulerPoly (1 / 2) (1 / 3) 1 0).eval 1 = 1 := by
    rw [eval_deformedQEulerPoly]
    simp
  have h1 : (deformedQEulerPoly (1 / 2) (1 / 3) 1 1).eval 1 = 1 / 2 := by
    rw [eval_deformedQEulerPoly, Finset.sum_range_succ, Finset.sum_range_one]
    simp [qEulerNum_one_one]
    norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [heval, h0, h1, seqA_zero, seqA_one_nat, QAnalogue.qBinom_zero_right,
    QAnalogue.qBinom_self]
  norm_num

/-- Counterexample for the printed closed form of $\mathrm{A}_{3, q}(a; u)$: at
$q = 1 / 2 \in \mathbb{C}$, $u = 1$, and $a = 1$, $\mathrm{A}_{3, 1/2}(1; 1) = (1; 1/2)_3 = 0$,
whereas $1 - [3]_q u^{-2} a - q [3]_q u^{-2} a^2 (1 - a) - [3]_q u^{-2} a^3 = -5 / 2$. -/
theorem erratum2b_seqA_three_printed_counterexample :
    seqA (1 / 2 : ℂ) 1 1 3 ≠
      1 - QAnalogue.qInt (1 / 2 : ℂ) 3 * ((1 : ℂ) ^ 2)⁻¹ * 1 -
        (1 / 2 : ℂ) * QAnalogue.qInt (1 / 2 : ℂ) 3 * ((1 : ℂ) ^ 2)⁻¹ * (1 : ℂ) ^ 2 * (1 - 1) -
        QAnalogue.qInt (1 / 2 : ℂ) 3 * ((1 : ℂ) ^ 2)⁻¹ * (1 : ℂ) ^ 3 := by
  rw [seqA_three_nat, qInt_one_half_three, qInt_one_half_two]
  norm_num

/-- Counterexample for the mismatched deformation parameter $v \ne u$ in the order-addition
formula: at $q = 1 / 2 \in \mathbb{C}$, $u = 1 / 3 \in \mathbb{C}$, $v = 1 / 2 \in \mathbb{C}$,
$\alpha = \beta = 1$, $n = 2$, $x = 0$, $y = 1$ on the $q$-Euler family, replacing $u$ by $v$ on
the right-hand side shifts the value by $u - v = -1 / 6 \ne 0$. -/
theorem erratum3_order_add_mismatched_param_counterexample :
    deformedBivariateQEuler (1 / 2) (1 / 3) (1 + 1) 2 0 1 ≠
      ∑ k ∈ Finset.range (2 + 1),
        QAnalogue.qBinom (1 / 2 : ℂ) 2 k * (qEulerPoly (1 / 2) 1 k).eval 0 *
          (deformedQEulerPoly (1 / 2) (1 / 2) 1 (2 - k)).eval 1 := by
  have h0_eval : ∀ k : ℕ, (qEulerPoly (1 / 2) 1 k).eval 0 = qEulerNum (1 / 2) 1 k := by
    intro k
    rw [qEulerPoly_def, qAppellOrder_def, deformedQAppellOrder_def, eval_deformedQAppellPoly_zero,
      ← qEulerNum_def]
  have hp0 : ∀ u : ℂ, (deformedQEulerPoly (1 / 2) u 1 0).eval 1 = 1 := fun u ↦ by
    rw [eval_deformedQEulerPoly]
    simp
  have hp1 : ∀ u : ℂ, (deformedQEulerPoly (1 / 2) u 1 1).eval 1 = 1 / 2 := fun u ↦ by
    rw [eval_deformedQEulerPoly, Finset.sum_range_succ, Finset.sum_range_one]
    simp [qEulerNum_one_one]
    norm_num
  have hp2 : ∀ u : ℂ, (deformedQEulerPoly (1 / 2) u 1 2).eval 1 = u - 7 / 8 := fun u ↦ by
    rw [eval_deformedQEulerPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, QAnalogue.qBinom_zero_right,
      QAnalogue.qBinom_one_right, QAnalogue.qBinom_self, qInt_one_half_two, qEulerNum_one_zero,
      qEulerNum_one_one, qEulerNum_one_half_one_two]
    norm_num
    ring
  rw [deformedBivariateQEuler_add qFactorial_one_half_ne_zero,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, h0_eval, hp0, hp1, hp2,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_one_right, QAnalogue.qBinom_self,
    qInt_one_half_two, qEulerNum_one_zero, qEulerNum_one_one, qEulerNum_one_half_one_two]
  norm_num

/-- Counterexample for the undeformed factor $\mathrm{e}_q(t x)$ (instead of $\mathrm{e}_q(t x, u)$)
in the generating-function characterization: at $q = 1 / 2 \in \mathbb{C}$ and
$u = 1 / 3 \in \mathbb{C}$, the $u$-deformed $q$-Euler sequence $\mathrm{E}_{n, 1/2}^{(1)}(X; 1/3)$
satisfies `IsDeformedQAppellSeq`, yet no formal series $B \in \mathbb{C}\llbracket t \rrbracket$
generates it via $B(t) \mathrm{e}_q(t x)$. -/
theorem erratum4_charac_undeformed_qExp_counterexample :
    IsDeformedQAppellSeq (1 / 2 : ℂ) (1 / 3) (deformedQEulerPoly (1 / 2) (1 / 3) 1) ∧
      ¬ ∃ B : PowerSeries ℂ, ∀ x : ℂ,
          B * PowerSeries.rescale x (deformedQExpSeries (1 / 2) 1) =
            qEGF (1 / 2) (fun n ↦ (deformedQEulerPoly (1 / 2) (1 / 3) 1 n).eval x) := by
  have heq_poly : deformedQEulerPoly (1 / 2) (1 / 3) 1 =
      deformedQAppellPoly (1 / 2) (1 / 3) (qEulerNum (1 / 2) 1) := by
    funext n
    rw [deformedQEulerPoly_def, deformedQAppellOrder_def, ← funext (qEulerNum_def (1 / 2) 1)]
  refine ⟨?_, ?_⟩
  · rw [heq_poly]
    exact isDeformedQAppellSeq_deformedQAppellPoly (1 / 2) (1 / 3) (by simp)
  · rintro ⟨B, hB⟩
    have hB0 := hB 0
    have hresc0 : PowerSeries.rescale (0 : ℂ) (deformedQExpSeries (1 / 2) 1) = 1 := by
      ext n
      rcases n with _ | m
      · rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp
      · simp
    rw [hresc0, mul_one, heq_poly] at hB0
    have heval0 : (fun n ↦
        (deformedQAppellPoly (1 / 2 : ℂ) (1 / 3) (qEulerNum (1 / 2) 1) n).eval 0) =
        qEulerNum (1 / 2) 1 := funext fun n ↦ eval_deformedQAppellPoly_zero _ _ _ n
    rw [heval0] at hB0
    have hB1 := hB 1
    rw [hB0, qEGF_deformedQAppellPoly qFactorial_one_half_ne_zero 1 (qEulerNum (1 / 2) 1) 1,
      heq_poly] at hB1
    have hc2 := congrArg (PowerSeries.coeff 2) hB1
    rw [coeff_qEGF, coeff_qEGF] at hc2
    have heval2 := (div_left_inj₀ (qFactorial_one_half_ne_zero 2)).mp hc2
    rw [eval_deformedQAppellPoly, eval_deformedQAppellPoly,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at heval2
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, QAnalogue.qBinom_zero_right,
      QAnalogue.qBinom_one_right, QAnalogue.qBinom_self, qInt_one_half_two,
      qEulerNum_one_zero, qEulerNum_one_one, qEulerNum_one_half_one_two] at heval2
    norm_num at heval2

/-- Counterexample showing that the undeformed monomial sequence $\{X^n\}$ is not a $u$-deformed
$q$-Appell sequence when $u \ne 1$: at $q = 1 / 2 \in \mathbb{C}$ and $u = 1 / 3 \in \mathbb{C}$,
`¬ IsDeformedQAppellSeq (1 / 2) (1 / 3) (fun n ↦ X ^ n)`. -/
theorem erratum5a_monomial_not_deformedQAppell_counterexample :
    ¬ IsDeformedQAppellSeq (1 / 2 : ℂ) (1 / 3) (fun n ↦ (Polynomial.X : Polynomial ℂ) ^ n) := by
  rw [isDeformedQAppellSeq_def]
  rintro ⟨_, hderiv⟩
  have h1 := congrArg (fun P ↦ P.eval 1) (hderiv 1)
  rw [QAnalogue.polyQDeriv_X_pow] at h1
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul] at h1
  rw [qInt_one_half_two] at h1
  norm_num at h1

/-- Counterexample showing that $\mathfrak{A}(q; u)$ is not closed under the undeformed ($u = 1$)
umbral product `umbralMul` when $u \ne 1$: at $q = 1 / 2 \in \mathbb{C}$ and
$u = 1 / 3 \in \mathbb{C}$, `deformedAppellId (1 / 3)` belongs to $\mathfrak{A}(1/2; 1/3)$, whereas
its `umbralMul` square does not. -/
theorem erratum5b_undeformed_umbralMul_not_closed_counterexample :
    IsDeformedQAppellSeq (1 / 2 : ℂ) (1 / 3) (deformedAppellId (1 / 3 : ℂ)) ∧
      ¬ IsDeformedQAppellSeq (1 / 2 : ℂ) (1 / 3)
          (umbralMul (deformedAppellId (1 / 3 : ℂ)) (deformedAppellId (1 / 3 : ℂ))) := by
  refine ⟨isDeformedQAppellSeq_deformedAppellId (1 / 2 : ℂ) (1 / 3), ?_⟩
  intro hsq
  rw [isDeformedQAppellSeq_iff_exists_seq qFactorial_one_half_ne_zero] at hsq
  rcases hsq with ⟨a, _, ha⟩
  have ha0 : a 0 = 1 := by
    have h0 := congrArg (fun P ↦ P.eval 0) (ha 0)
    rw [eval_deformedQAppellPoly_zero, umbralMul_def, Finset.sum_range_one] at h0
    simp [deformedAppellId_def] at h0
    exact h0.symm
  have ha2 := congrArg (fun P ↦ P.coeff 2) (ha 2)
  rw [coeff_deformedQAppellPoly_of_le _ _ _ (le_refl 2), Nat.sub_self, QAnalogue.qBinom_zero_right,
    ha0, umbralMul_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at ha2
  simp [deformedAppellId_def, Polynomial.coeff_monomial] at ha2

/-- Counterexample for the missing $u$ scaling on $x$ in
$D_{q, x} \mathrm{Q}_{n, q}^{(\alpha)}(x, y, z; u)$: at $q = 1 / 2 \in \mathbb{C}$,
$u = 1 / 3 \in \mathbb{C}$, $n = 2$, $x = 1$, $y = 1$, $z = 0$ on the $q$-Euler sequence
$\mathrm{E}_{k, 1/2}^{(1)}$, $D_{q, x} \mathrm{Q}_2(x, 1, 0; 1/3)\big|_{x=1} \ne
[2]_q \cdot 1 \cdot \mathrm{Q}_1(1, 1, 0; 1/3)$. -/
theorem erratum6a_trivariate_qDeriv_x_counterexample :
    QCalculus.qDeriv (1 / 2 : ℂ)
        (fun t ↦ trivariateQuasiQAppell (1 / 2) (1 / 3) (qEulerNum (1 / 2) 1) 2 t 1 0) 1 ≠
      QAnalogue.qInt (1 / 2 : ℂ) 2 * 1 *
        trivariateQuasiQAppell (1 / 2) (1 / 3) (qEulerNum (1 / 2) 1) 1 1 1 0 := by
  rw [qDeriv_trivariateQuasiQAppell_x one_half_ne_one_err]
  simp only [trivariateQuasiQAppell_def, Finset.sum_range_succ, eval_deformedQAppellPoly,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, qInt_one_half_two, qEulerNum_one_zero,
    qEulerNum_one_one]
  rw [qEulerNum_one_one]
  norm_num

/-- Counterexample for the printed exponent $u^{1 - 2 n}$ (instead of $u^{1 - n}$) in the
quasi-$q$-Appell comparison identity: at $q = 1 / 2 \in \mathbb{C}$, $u = 1 / 3 \in \mathbb{C}$,
$n = 1$, and $x = 0$ on the $q$-Euler sequence $\mathrm{E}_{k, 1/2}^{(1)}$,
$\mathrm{P}_1(0; 1/3) = -1 / 2$, while $u^{\binom{1}{2}} \mathrm{Q}_1(0, u^{-1}; 1/3) = -3 / 2$. -/
theorem erratum6b_quasi_exponent_counterexample :
    (deformedQAppellPoly (1 / 2 : ℂ) (1 / 3) (qEulerNum (1 / 2) 1) 1).eval 0 ≠
      (1 / 3 : ℂ) ^ (Nat.choose 1 2) *
        homogQuasiQAppell (1 / 2) (1 / 3) (qEulerNum (1 / 2) 1) 1 0
          ((1 / 3 : ℂ) ^ (1 - 2 * (1 : ℤ))) := by
  rw [eval_deformedQAppellPoly_zero, homogQuasiQAppell_def, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, qEulerNum_one_zero,
    qEulerNum_one_one]
  norm_num

/-- Counterexample for the swapped variables $(x, 1, y)$ (instead of $(y, 1, x)$) in the bivariate
quasi-$q$-Appell comparison identity: at $q = 1 / 2 \in \mathbb{C}$, $u = 1 / 3 \in \mathbb{C}$,
$n = 2$, $x = 1$, and $y = 0$ on the $q$-Euler sequence $\mathrm{E}_{k, 1/2}^{(1)}$,
$\mathrm{P}_2(1, 0; 1/3) \ne \mathrm{Q}_2(1, 1, 0; 1/3)$. -/
theorem erratum6c_quasi_bivariate_swap_counterexample :
    deformedBivariateQAppell (1 / 2 : ℂ) (1 / 3) (qEulerNum (1 / 2) 1) 2 1 0 ≠
      trivariateQuasiQAppell (1 / 2 : ℂ) (1 / 3) (qEulerNum (1 / 2) 1) 2 1 1 0 := by
  rw [deformedBivariateQAppell_eq_trivariateQuasiQAppell qFactorial_one_half_ne_zero]
  simp only [trivariateQuasiQAppell_def, Finset.sum_range_succ,
    eval_deformedQAppellPoly, QAnalogue.qBinom_zero_right, QAnalogue.qBinom_one_right,
    QAnalogue.qBinom_self, qInt_one_half_two, qEulerNum_one_zero, qEulerNum_one_one,
    qEulerNum_one_half_one_two]
  norm_num

/-- Counterexample for the extraneous factor $s$ in $\mathrm{e}_q(x y t s, u)$ in the trivariate
quasi-$q$-Appell generating function: at $q = 1 / 2 \in \mathbb{C}$, $u = 1 / 3 \in \mathbb{C}$,
$x = 1$, $y = 1$, $z = 0$, and $s = 2$ on the $q$-Euler sequence $\mathrm{E}_{k, 1/2}^{(1)}$, the
`[t^1]` coefficients differ ($1 / 2$ vs. $3 / 2$). -/
theorem erratum7a_trivariate_gf_extraneous_s_counterexample :
    qEGF (1 / 2 : ℂ)
        (fun n ↦ trivariateQuasiQAppell (1 / 2) (1 / 3) (qEulerNum (1 / 2) 1) n 1 1 0) ≠
      PowerSeries.rescale (0 : ℂ) (deformedQExpSeries (1 / 2) 1) *
        PowerSeries.rescale (1 : ℂ) (qEGF (1 / 2) (qEulerNum (1 / 2) 1)) *
        PowerSeries.rescale (1 * 1 * (2 : ℂ)) (deformedQExpSeries (1 / 2) (1 / 3)) := by
  rw [qEGF_trivariateQuasiQAppell qFactorial_one_half_ne_zero]
  intro h
  have hc1 := congrArg (PowerSeries.coeff 1) h
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, PowerSeries.coeff_rescale, coeff_qEGF, coeff_deformedQExpSeries,
    QAnalogue.qFactorial_zero, QAnalogue.qFactorial_one_right] at hc1
  norm_num at hc1

/-- Counterexample for the printed variable $z$ (instead of $x$) in
$\mathrm{e}_q(q^i u^k y w z t, u)$ in Mehler's formula: at $q = 1 / 2 \in \mathbb{C}$,
$u = 1 / 3 \in \mathbb{C}$, order-$0$ sequence $a_n = b_n = \delta_{n, 0}$ ($a_0 = b_0 = 1 \ne 0$),
$x = 1$, $y = 1$, $z = 0$, and $w = 1$, the `[t^1]` coefficient of the left-hand side is $1$,
whereas replacing $x$ by $z = 0$ in the final $u$-deformed $q$-exponential factor yields `[t^1]`
coefficient $0$. -/
theorem erratum7b_mehler_printed_z_counterexample :
    let a0 : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
    qEGF (1 / 2 : ℂ)
        (fun n ↦ trivariateQuasiQAppell (1 / 2) (1 / 3) a0 n 1 1 0 *
          (qAppellPoly (1 / 2) a0 n).eval 1) ≠
      PowerSeries.rescale ((1 : ℂ) * 0) (deformedQExpSeries (1 / 2) 1) *
        psFormalSumX (fun i ↦
          PowerSeries.C ((1 : ℂ) ^ i / QAnalogue.qFactorial (1 / 2 : ℂ) i) *
            PowerSeries.rescale ((1 : ℂ) * 1) (shiftedQEGF (1 / 2) a0 i) *
            psFormalSumX (fun k ↦
              PowerSeries.C ((1 / 3 : ℂ) ^ (k.choose 2) * ((1 : ℂ) * 1) ^ k /
                  QAnalogue.qFactorial (1 / 2 : ℂ) k) *
                PowerSeries.rescale (0 : ℂ) (shiftedQEGF (1 / 2) a0 (k + i)) *
                psQPochhammer ((1 - (1 / 2 : ℂ)) * 1 * 0) (1 / 2) (k + i) *
                PowerSeries.rescale ((1 / 2 : ℂ) ^ i * (1 / 3) ^ k * 1 * 1 * 0)
                  (deformedQExpSeries (1 / 2) (1 / 3)))) := by
  intro a0 h
  have hc1 := congrArg (PowerSeries.coeff 1) h
  have hlhs : PowerSeries.coeff 1
      (qEGF (1 / 2 : ℂ)
        (fun n ↦ trivariateQuasiQAppell (1 / 2) (1 / 3) a0 n 1 1 0 *
          (qAppellPoly (1 / 2) a0 n).eval 1)) = 1 := by
    rw [coeff_qEGF, trivariateQuasiQAppell_def, qAppellPoly_def,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [eval_deformedQAppellPoly, a0, QAnalogue.qFactorial_one_right]
  have hshift0 : shiftedQEGF (1 / 2 : ℂ) a0 0 = 1 := by
    ext n; rw [coeff_shiftedQEGF]; rcases n with _ | n <;> simp [a0]
  have hshift_pos : ∀ m : ℕ, m ≠ 0 → shiftedQEGF (1 / 2 : ℂ) a0 m = 0 := by
    intro m hm; ext n; rw [coeff_shiftedQEGF]
    have hne : n + m ≠ 0 := by omega
    rw [show a0 (n + m) = 0 from ite_eq_right hne, zero_div, map_zero]
  have hresc0 : ∀ u : ℂ, PowerSeries.rescale (0 : ℂ) (deformedQExpSeries (1 / 2) u) = 1 := by
    intro u; ext n
    rcases n with _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp
    · simp
  have hsum_delta : psFormalSumX (fun n : ℕ ↦ if n = 0 then (1 : PowerSeries ℂ) else 0) = 1 := by
    ext n; rw [coeff_psFormalSumX]
    rcases n with _ | m
    · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · simp
  have hrhs_eq_one :
      PowerSeries.rescale ((1 : ℂ) * 0) (deformedQExpSeries (1 / 2) 1) *
        psFormalSumX (fun i ↦
          PowerSeries.C ((1 : ℂ) ^ i / QAnalogue.qFactorial (1 / 2 : ℂ) i) *
            PowerSeries.rescale ((1 : ℂ) * 1) (shiftedQEGF (1 / 2) a0 i) *
            psFormalSumX (fun k ↦
              PowerSeries.C ((1 / 3 : ℂ) ^ (k.choose 2) * ((1 : ℂ) * 1) ^ k /
                  QAnalogue.qFactorial (1 / 2 : ℂ) k) *
                PowerSeries.rescale (0 : ℂ) (shiftedQEGF (1 / 2) a0 (k + i)) *
                psQPochhammer ((1 - (1 / 2 : ℂ)) * 1 * 0) (1 / 2) (k + i) *
                PowerSeries.rescale ((1 / 2 : ℂ) ^ i * (1 / 3) ^ k * 1 * 1 * 0)
                  (deformedQExpSeries (1 / 2) (1 / 3)))) = 1 := by
    simp only [mul_zero, hresc0, psQPochhammer_zero_left, mul_one, one_mul]
    have houter : (fun i : ℕ ↦
        PowerSeries.C ((1 : ℂ) ^ i / QAnalogue.qFactorial (1 / 2 : ℂ) i) *
          PowerSeries.rescale 1 (shiftedQEGF (1 / 2) a0 i) *
          psFormalSumX (fun k ↦
            PowerSeries.C ((1 / 3 : ℂ) ^ (k.choose 2) * (1 : ℂ) ^ k /
                QAnalogue.qFactorial (1 / 2 : ℂ) k) *
              PowerSeries.rescale (0 : ℂ) (shiftedQEGF (1 / 2) a0 (k + i)))) =
        fun i : ℕ ↦ if i = 0 then (1 : PowerSeries ℂ) else 0 := by
      funext i
      rcases i with _ | i
      · simp only [↓reduceIte, pow_zero, QAnalogue.qFactorial_zero, div_one, map_one, one_mul,
          hshift0, Nat.add_zero]
        have hinner : (fun k : ℕ ↦
            PowerSeries.C ((1 / 3 : ℂ) ^ (k.choose 2) * (1 : ℂ) ^ k /
                QAnalogue.qFactorial (1 / 2 : ℂ) k) *
              PowerSeries.rescale (0 : ℂ) (shiftedQEGF (1 / 2) a0 k)) =
            fun k : ℕ ↦ if k = 0 then (1 : PowerSeries ℂ) else 0 := by
          funext k
          rcases k with _ | k
          · rw [hshift0]; simp
          · rw [hshift_pos (k + 1) (by omega)]; simp
        rw [hinner, hsum_delta]
      · rw [hshift_pos (i + 1) (by omega)]; simp
    rw [houter, hsum_delta]
  rw [hlhs, hrhs_eq_one] at hc1
  simp at hc1

/-- Counterexample for the negative-order $q$-Genocchi generating series and degree-$0$ inverse
convolution: at $q = 1 / 2 \in \mathbb{C}$, `qGenocchiBaseSeries (1 / 2)` is not a unit in
$\mathbb{C}\llbracket t \rrbracket$ (so negative powers do not exist in
$\mathbb{C}\llbracket t \rrbracket$), and at $n = 0$, order $m = 1$, no polynomial sequence
$H : \mathbb{N} \to \mathbb{C}[X]$ satisfies
$\mathrm{R}_0(x, y; u \mid q) =
\sum_{k=0}^0 \binom{0}{k}_q \mathrm{G}_{k, q}^{(1)}(x) H_{0-k}(y)$. -/
theorem erratum8_genocchi_not_unit_and_zero_deg_counterexample (u x y : ℂ)
    (H : ℕ → Polynomial ℂ) :
    ¬ IsUnit (qGenocchiBaseSeries (1 / 2 : ℂ)) ∧
      deformedHomogPoly (1 / 2 : ℂ) u 0 x y ≠
        ∑ k ∈ Finset.range (0 + 1),
          QAnalogue.qBinom (1 / 2 : ℂ) 0 k * (qGenocchiPoly (1 / 2) 1 k).eval x *
            (H (0 - k)).eval y := by
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  · rw [deformedHomogPoly_def, Finset.sum_range_one, Finset.sum_range_one, qGenocchiPoly_def,
      eval_qAppellPoly, Finset.sum_range_one]
    simp [qGenocchiNum_succ_zero]

end Papers.arxiv_2505_22500
