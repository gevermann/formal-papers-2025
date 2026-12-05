module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19983.HalfLineLaplace

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Half-Line Laplace Closed Form, Analytic Continuation, and Branch-Cut Erratum

This module completes Section 5 (Proposition `prop:expression of st st` and Lemma 5, lines
1263–1315 of `main.tex`) of E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in
stochastic kinetic proofreading* (`arXiv:2508.19983`), proving the explicit half-line Laplace
formula `halfLaplaceC_eq_formula`, its analytic continuation across $z_A$ and $-e^\sigma$ on
$\mathbb{C} \setminus (\{0, z_S\} \cup [z_1^*, z_2])$, and the branch-cut erratum counterexample.

## Main declarations

- `Papers.arxiv_2508_19983.one_sub_halfPhiTwo_ne_zero`,
  `Papers.arxiv_2508_19983.halfLaplaceCExt_eq_formula`: algebraic continuation identity
  matching `halfLaplaceCExt` with `halfLaplaceCFormula`.
- `Papers.arxiv_2508_19983.halfLaplaceC_eq_formula`,
  `Papers.arxiv_2508_19983.halfLaplaceC_eq_ext`: Proposition `prop:expression of st st` on
  $\{\mathrm{Re}(z) > 0\}$, including across $z_A$ when $\Delta > \Delta_c$.
- `Papers.arxiv_2508_19983.continuousOn_halfLaplaceC`,
  `Papers.arxiv_2508_19983.differentiableOn_halfLaplaceCExt`,
  `Papers.arxiv_2508_19983.differentiableOn_halfLaplaceCExt_rightHalfPlane`: continuity on the
  right half-plane and holomorphy on $\mathbb{C} \setminus (\{0, z_S\} \cup [z_1^*, z_2])$.
- `Papers.arxiv_2508_19983.real_disc_nonpos_iff_mem_Icc`,
  `Papers.arxiv_2508_19983.lem_analyticity_branch_cut_erratum`: repaired branch cut
  $[z_1^*, z_2]$ and counterexample to the written left endpoint $z_1$ in `\eqref{z_1 and z_2}`.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 5:
- Proposition `prop:expression of st st` (`\eqref{formula entire line}`, lines 1263–1292):
  `halfLaplaceC_eq_formula`, `halfLaplaceC_eq_ext`.
- Lemma 5 (`\eqref{z_1 and z_2}`, lines 1295–1315): `differentiableOn_halfLaplaceCExt`,
  `real_disc_nonpos_iff_mem_Icc`, `lem_analyticity_branch_cut_erratum`.

## Formalization Notes

In Section 5, Lemma 5 (`\eqref{z_1 and z_2}`, lines 1295–1300 of `main.tex`), the left branch
point is written $z_1 = -e^\sigma - \alpha(e^E + e^\Delta)$ rather than
$z_1^* = -e^\sigma - \alpha(e^{E/2} + e^{\Delta/2})^2 < z_1$; for $x \in (z_1^*, z_1)$,
$\Omega(x)^2 - 4\alpha^2 e^{E+\Delta} < 0$ (`lem_analyticity_branch_cut_erratum`). The true
analyticity domain is $\mathbb{C} \setminus (\{0, z_S\} \cup [z_1^*, z_2])$
(`differentiableOn_halfLaplaceCExt`).
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2508_19983

section Section5Analyticity

private lemma one_le_cosh_real_aux (s : ℝ) : 1 ≤ Real.cosh s := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hexp : 0 < Real.exp s := Real.exp_pos s
  rw [le_div_iff₀ two_pos, one_mul]
  have hsq : 0 ≤ (Real.exp s - 1) ^ 2 := sq_nonneg _
  have hprod : Real.exp s * 2 ≤ Real.exp s * (Real.exp s + (Real.exp s)⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ hexp.ne']
    nlinarith
  exact le_of_mul_le_mul_left hprod hexp

private lemma exp_half_sq_aux (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
  rw [sq, ← Real.exp_add, add_halves]

private lemma exp_half_add_sq_aux (E Δ : ℝ) :
    (Real.exp (E / 2) + Real.exp (Δ / 2)) ^ 2 =
      Real.exp E + Real.exp Δ + 2 * Real.exp ((E + Δ) / 2) := by
  have hmul : Real.exp (E / 2) * Real.exp (Δ / 2) = Real.exp ((E + Δ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (E / 2) + Real.exp (Δ / 2)) ^ 2
      = Real.exp (E / 2) ^ 2 + Real.exp (Δ / 2) ^ 2 +
          2 * (Real.exp (E / 2) * Real.exp (Δ / 2)) := by ring
    _ = Real.exp E + Real.exp Δ + 2 * Real.exp ((E + Δ) / 2) := by
          rw [exp_half_sq_aux, exp_half_sq_aux, hmul]

private lemma exp_half_sub_sq_aux (E Δ : ℝ) :
    (Real.exp (E / 2) - Real.exp (Δ / 2)) ^ 2 =
      Real.exp E + Real.exp Δ - 2 * Real.exp ((E + Δ) / 2) := by
  have hmul : Real.exp (E / 2) * Real.exp (Δ / 2) = Real.exp ((E + Δ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (E / 2) - Real.exp (Δ / 2)) ^ 2
      = Real.exp (E / 2) ^ 2 + Real.exp (Δ / 2) ^ 2 -
          2 * (Real.exp (E / 2) * Real.exp (Δ / 2)) := by ring
    _ = Real.exp E + Real.exp Δ - 2 * Real.exp ((E + Δ) / 2) := by
          rw [exp_half_sq_aux, exp_half_sq_aux, hmul]

/-- Nonvanishing of $1 - \varphi_2(z)$ on all of $\mathbb{C}$ when $\alpha > 0$ and
$E + \Delta > 0$. -/
theorem one_sub_halfPhiTwo_ne_zero {α E Δ : ℝ} (hα : 0 < α) (hED : 0 < E + Δ) (σ : ℝ) (z : ℂ) :
    1 - halfPhiTwo α E Δ σ z ≠ 0 := by
  intro h
  have hzA : z = (halfPoleA α E Δ σ : ℂ) := by
    have hsub := sub_halfPoleA_eq_mul hα.ne' E Δ σ z
    rw [h, mul_zero] at hsub
    exact sub_eq_zero.mp hsub
  subst hzA
  have hwA : halfRescaledW α E Δ σ (halfPoleA α E Δ σ : ℂ) = (Real.cosh ((E + Δ) / 2) : ℂ) := by
    rw [halfRescaledW_def, halfOmega_def, halfPoleA_def, Real.cosh_eq]
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hE2 : Complex.exp (((E : ℂ) + (Δ : ℂ)) / 2) ≠ 0 := Complex.exp_ne_zero _
    have hexp_add : Complex.exp (((E : ℂ) + (Δ : ℂ)) / 2) *
        Complex.exp (((E : ℂ) + (Δ : ℂ)) / 2) = Complex.exp (E : ℂ) * Complex.exp (Δ : ℂ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hexp_neg : Complex.exp (-(((E : ℂ) + (Δ : ℂ)) / 2)) *
        Complex.exp (((E : ℂ) + (Δ : ℂ)) / 2) = 1 := by
      rw [← Complex.exp_add]; simp
    have h_id : (α : ℂ) * (Complex.exp (E : ℂ) * Complex.exp (Δ : ℂ) + 1) =
        (α : ℂ) * (Complex.exp (((E : ℂ) + (Δ : ℂ)) / 2) *
          (Complex.exp (((E : ℂ) + (Δ : ℂ)) / 2) +
            Complex.exp (-(((E : ℂ) + (Δ : ℂ)) / 2)))) := by
      congr 1
      rw [mul_add, hexp_add, mul_comm (Complex.exp _) (Complex.exp (-_)), hexp_neg]
    push_cast [Complex.ofReal_exp, Complex.ofReal_add, Complex.ofReal_div]
    field_simp [hαc, hE2]
    have hnum_lhs : (α : ℂ) * (Complex.exp (E : ℂ) - 1) * (Complex.exp (Δ : ℂ) - 1) -
        Complex.exp (σ : ℂ) + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) +
        (α : ℂ) * Complex.exp (E : ℂ) =
        (α : ℂ) * (Complex.exp (E : ℂ) * Complex.exp (Δ : ℂ) + 1) := by ring
    rw [hnum_lhs, h_id]; ring
  have hphi2A : halfPhiTwo α E Δ σ (halfPoleA α E Δ σ : ℂ) = Complex.exp ((E + Δ : ℝ) : ℂ) := by
    rw [halfPhiTwo_def, halfThetaTwo_eq_exp_mul_add_sqrtW2SubOne hα.ne', hwA,
      sqrtW2SubOne_ofReal_of_one_le (one_le_cosh_real_aux _)]
    have hsinh_nn : 0 ≤ Real.sinh ((E + Δ) / 2) := by
      rw [Real.sinh_eq]
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) two_pos.le
    have hsinh : Real.sqrt (Real.cosh ((E + Δ) / 2) ^ 2 - 1) = Real.sinh ((E + Δ) / 2) := by
      rw [show Real.cosh ((E + Δ) / 2) ^ 2 - 1 = Real.sinh ((E + Δ) / 2) ^ 2 by
        linarith [Real.cosh_sq_sub_sinh_sq ((E + Δ) / 2)], Real.sqrt_sq hsinh_nn]
    rw [hsinh, ← Complex.ofReal_add, Real.cosh_add_sinh, Complex.ofReal_exp, ← mul_assoc,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h1 : Complex.exp ((E + Δ : ℝ) : ℂ) = 1 := by
    have := sub_eq_zero.mp h; rw [hphi2A] at this; exact this.symm
  have hre := congrArg Complex.re h1
  rw [Complex.exp_ofReal_re, Complex.one_re] at hre
  exact hED.ne' (Real.exp_injective (by simpa [Real.exp_zero] using hre))

/-- Exact equivalence between `halfLaplaceCExt` and `halfLaplaceCFormula` away from $z_A$ and the
denominator zero of $B(z)$. -/
theorem halfLaplaceCExt_eq_formula {α : ℝ} (hα : α ≠ 0) {E Δ σ : ℝ} {z : ℂ}
    (hzA : z ≠ (halfPoleA α E Δ σ : ℂ))
    (hB : z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) -
      (α : ℂ) * halfPhi α E Δ σ z ≠ 0)
    (h2 : 1 - halfPhiTwo α E Δ σ z ≠ 0) (k : ℕ) :
    halfLaplaceCExt α E Δ σ k z = halfLaplaceCFormula α E Δ σ k z := by
  have hB_id : (1 - halfThetaOne α E Δ σ z) *
      (z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) - (α : ℂ) * halfPhi α E Δ σ z) =
      z + Complex.exp (σ : ℂ) := by
    have hq := halfThetaOne_quadratic hα E Δ σ z
    rw [halfPhi_def]
    rw [halfOmega_def] at hq
    linear_combination hq
  have hratio : (z + Complex.exp (σ : ℂ)) /
      (z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) - (α : ℂ) * halfPhi α E Δ σ z) =
      1 - halfThetaOne α E Δ σ z := (div_eq_iff hB).mpr hB_id.symm
  have hgeom : ∀ m : ℕ, (halfPhi α E Δ σ z - 1) *
      (∑ j ∈ Finset.range m, halfPhi α E Δ σ z ^ j) = halfPhi α E Δ σ z ^ m - 1 := fun m ↦ by
    rw [mul_comm]; exact geom_sum_mul (halfPhi α E Δ σ z) m
  have hfac := sub_halfPoleA_eq_mul hα E Δ σ z
  have hzA' : z - (halfPoleA α E Δ σ : ℂ) ≠ 0 := sub_ne_zero.mpr hzA
  have hbr : (z - (halfPoleA α E Δ σ : ℂ)) *
      (1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
        ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
          Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)) =
      (z + Complex.exp (σ : ℂ)) * (1 + halfCoeffB α E Δ σ z * halfPhi α E Δ σ z ^ k) := by
    have hB_term : (z + Complex.exp (σ : ℂ)) * halfCoeffB α E Δ σ z =
        -(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) * (Complex.exp (E : ℂ) - halfPhi α E Δ σ z) := by
      rw [halfCoeffB_def, mul_div_left_comm, hratio, halfPhi_def]; ring
    rw [mul_add, mul_one, mul_add (z + Complex.exp (σ : ℂ)), mul_one,
      ← mul_assoc (z + Complex.exp (σ : ℂ)), hB_term]
    have hlhs : (z - (halfPoleA α E Δ σ : ℂ)) *
        (((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
          ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
            Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)) =
        (α : ℂ) * (Complex.exp (Δ : ℂ) - 1) *
          ((halfPhi α E Δ σ z ^ (k + 1) - 1) -
            Complex.exp (E : ℂ) * (halfPhi α E Δ σ z ^ k - 1)) := by
      rw [hfac, show (α : ℂ) * (halfPhi α E Δ σ z - 1) * (1 - halfPhiTwo α E Δ σ z) *
          (((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
            ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
              Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)) =
          (α : ℂ) * (Complex.exp (Δ : ℂ) - 1) *
            (((1 - halfPhiTwo α E Δ σ z) / (1 - halfPhiTwo α E Δ σ z)) *
              ((halfPhi α E Δ σ z - 1) * ∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j -
                Complex.exp (E : ℂ) *
                  ((halfPhi α E Δ σ z - 1) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j))) by ring,
        div_self h2, one_mul, hgeom (k + 1), hgeom k]
    rw [hlhs, halfPoleA_def]
    push_cast [Complex.ofReal_exp]
    ring
  rw [halfLaplaceCExt_def, halfLaplaceCFormula_def, halfCoeffA_def, halfLaplaceSFormula_def]
  calc Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / (z * (z - (halfPoleS E σ : ℂ))) *
        (1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
          ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
            Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j))
      = (z - (halfPoleA α E Δ σ : ℂ))⁻¹ *
          ((z - (halfPoleA α E Δ σ : ℂ)) *
            (1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
              ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
                Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j))) *
          (Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / (z * (z - (halfPoleS E σ : ℂ)))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hzA', one_mul]; ring
    _ = (z - (halfPoleA α E Δ σ : ℂ))⁻¹ *
          ((z + Complex.exp (σ : ℂ)) * (1 + halfCoeffB α E Δ σ z * halfPhi α E Δ σ z ^ k)) *
          (Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / (z * (z - (halfPoleS E σ : ℂ)))) := by
          rw [hbr]
    _ = (z - (halfPoleA α E Δ σ : ℂ))⁻¹ *
          ((z + Complex.exp (σ : ℂ)) / (z * (z - (halfPoleS E σ : ℂ)))) *
          Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
          (1 + halfCoeffB α E Δ σ z * halfPhi α E Δ σ z ^ k) := by ring

/-- Proposition `prop:expression of st st` (`\eqref{formula entire line}`): for $\alpha > 0$,
$E > 0$, $\mathrm{Re}(z) > 0$, and $z \neq z_A$,
$\hat{n}_k(z) = A(z) \hat{n}_S(z) e^{-k E} (1 + B(z) \varphi(z)^k)$. -/
theorem halfLaplaceC_eq_formula {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) (hzA : z ≠ (halfPoleA α E Δ σ : ℂ)) :
    halfLaplaceC α E Δ σ k z = halfLaplaceCFormula α E Δ σ k z := by
  have hz_neg : -Real.exp σ < z.re := (neg_lt_zero.mpr (Real.exp_pos σ)).trans hz
  have ht1 := norm_halfThetaOne_lt_one hα E Δ σ hz_neg
  have ht2 := one_lt_norm_halfThetaTwo hα E Δ σ hz_neg
  have hne : halfThetaOne α E Δ σ z ≠ halfThetaTwo α E Δ σ z := fun h ↦ by rw [h] at ht1; linarith
  let d : ℕ → ℂ := fun m ↦ halfLaplaceC α E Δ σ m z - halfLaplacePart α E Δ σ m z
  have hd : ∀ m : ℕ, halfOmega α E Δ σ z * d (m + 1) =
      (α : ℂ) * Complex.exp (E : ℂ) * d (m + 2) + (α : ℂ) * Complex.exp (Δ : ℂ) * d m := fun m ↦ by
    have h1 := halfLaplaceC_succ_eq (Δ := Δ) (σ := σ) hα.le hE m hz
    rw [halfLaplaceS_eq_formula hα.le hE hz] at h1
    have h2 := halfLaplacePart_satisfies_difference (α := α) (E := E) (Δ := Δ) (σ := σ) hzA m
    simp only [d, halfOmega_def] at h2 ⊢
    linear_combination h1 - h2
  obtain ⟨C, D, hCD⟩ := hom_recurrence_eq_linear_comb hα.ne' hne hd
  have hD0 : D = 0 := by
    have hd_tend : Tendsto d atTop (𝓝 0) := by
      have hC_tend : Tendsto (fun m : ℕ ↦ halfLaplaceC α E Δ σ m z) atTop (𝓝 0) :=
        (summable_halfLaplaceC hα.le hE hz).tendsto_atTop_zero
      have hP_tend : Tendsto (fun m : ℕ ↦ halfLaplacePart α E Δ σ m z) atTop (𝓝 0) := by
        have hexp : Tendsto (fun m : ℕ ↦ Complex.exp (-((m : ℕ) : ℂ) * (E : ℂ))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hreal : Tendsto (fun m : ℕ ↦ Real.exp (-E) ^ m) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
              (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hE))
          refine hreal.congr fun m ↦ ?_
          rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1; simp
        simpa [halfLaplacePart_def] using
          (hexp.const_mul (halfCoeffA α E Δ σ z)).mul_const (halfLaplaceSFormula E σ z)
      simpa [d] using hC_tend.sub hP_tend
    have hC1_tend : Tendsto (fun m : ℕ ↦ C * halfThetaOne α E Δ σ z ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht1).const_mul C
    have hD_tend : Tendsto (fun m : ℕ ↦ D * halfThetaTwo α E Δ σ z ^ m) atTop (𝓝 0) := by
      have heq : (fun m : ℕ ↦ D * halfThetaTwo α E Δ σ z ^ m) =
          fun m ↦ d m - C * halfThetaOne α E Δ σ z ^ m := funext fun m ↦ by
        rw [hCD m]; ring
      rw [heq]; simpa using hd_tend.sub hC1_tend
    by_contra hDne
    have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp hD_tend
    have hge : ∀ m : ℕ, ‖D‖ ≤ ‖D * halfThetaTwo α E Δ σ z ^ m‖ := fun m ↦ by
      rw [norm_mul, norm_pow]
      exact le_mul_of_one_le_right (norm_nonneg D) (one_le_pow₀ ht2.le)
    have hle0 : ‖D‖ ≤ 0 := ge_of_tendsto' hnorm hge
    exact hDne (norm_le_zero_iff.mp hle0)
  have hC_sol : ∀ m : ℕ, halfLaplaceC α E Δ σ m z =
      halfLaplacePart α E Δ σ m z + C * halfThetaOne α E Δ σ z ^ m := fun m ↦ by
    have hm := hCD m; rw [hD0, zero_mul, add_zero] at hm; linear_combination hm
  have h0eq := halfLaplaceC_zero_eq (α := α) (E := E) (Δ := Δ) (σ := σ) hα.le hE hz
  rw [halfLaplaceS_eq_formula hα.le hE hz, hC_sol 0, hC_sol 1] at h0eq
  simp only [pow_zero, mul_one, pow_one, halfLaplacePart_def, Nat.cast_zero, neg_zero, zero_mul,
    Complex.exp_zero, Nat.cast_one, neg_mul, one_mul] at h0eq
  have hexpE : Complex.exp (E : ℂ) * Complex.exp (-(E : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hBden : z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) -
      (α : ℂ) * halfPhi α E Δ σ z ≠ 0 :=
    halfCoeffB_denom_ne_zero_of_gt_neg_exp hα E Δ σ hz_neg
  have hA1 : halfCoeffA α E Δ σ z * (z - (halfPoleA α E Δ σ : ℂ)) = 1 :=
    inv_mul_cancel₀ (sub_ne_zero.mpr hzA)
  have hC_eq : (z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) -
      (α : ℂ) * halfPhi α E Δ σ z) * C =
      -((α : ℂ) * Complex.exp (E : ℂ) * (Complex.exp (Δ : ℂ) - 1)) *
        halfCoeffA α E Δ σ z * halfLaplaceSFormula E σ z := by
    have h1 : (α : ℂ) * Complex.exp (E : ℂ) *
        (halfCoeffA α E Δ σ z * Complex.exp (-(E : ℂ)) * halfLaplaceSFormula E σ z) =
        (α : ℂ) * halfCoeffA α E Δ σ z * halfLaplaceSFormula E σ z := by
      calc _ = (α : ℂ) * halfCoeffA α E Δ σ z * (Complex.exp (E : ℂ) * Complex.exp (-(E : ℂ))) *
            halfLaplaceSFormula E σ z := by ring
        _ = (α : ℂ) * halfCoeffA α E Δ σ z * halfLaplaceSFormula E σ z := by rw [hexpE, mul_one]
    rw [mul_add, mul_add ((α : ℂ) * Complex.exp (E : ℂ)), h1] at h0eq
    have h2 : (z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) -
        (α : ℂ) * halfPhi α E Δ σ z) * C =
        halfLaplaceSFormula E σ z * (1 + halfCoeffA α E Δ σ z *
          ((α : ℂ) - (Complex.exp (σ : ℂ) + z + (α : ℂ) * Complex.exp (Δ : ℂ)))) := by
      rw [halfPhi_def]; linear_combination h0eq
    have h3 : 1 + halfCoeffA α E Δ σ z *
        ((α : ℂ) - (Complex.exp (σ : ℂ) + z + (α : ℂ) * Complex.exp (Δ : ℂ))) =
        -((α : ℂ) * Complex.exp (E : ℂ) * (Complex.exp (Δ : ℂ) - 1)) * halfCoeffA α E Δ σ z := by
      have hdiff : (z - (halfPoleA α E Δ σ : ℂ)) +
          ((α : ℂ) - (Complex.exp (σ : ℂ) + z + (α : ℂ) * Complex.exp (Δ : ℂ))) =
          -((α : ℂ) * Complex.exp (E : ℂ) * (Complex.exp (Δ : ℂ) - 1)) := by
        rw [halfPoleA_def]; push_cast [Complex.ofReal_exp]; ring
      linear_combination -hA1 + halfCoeffA α E Δ σ z * hdiff
    rw [h2, h3]; ring
  have hC_val : C = halfCoeffA α E Δ σ z * halfLaplaceSFormula E σ z * halfCoeffB α E Δ σ z := by
    rw [halfCoeffB_def]
    have := (eq_div_iff_mul_eq hBden).mpr (by rw [mul_comm, hC_eq])
    rw [this]; ring
  rw [hC_sol k, hC_val, halfLaplacePart_def, halfLaplaceCFormula_def]
  have hpow : Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) * halfPhi α E Δ σ z ^ k =
      halfThetaOne α E Δ σ z ^ k := by
    rw [halfPhi_def, mul_pow, ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have h0 : -((k : ℕ) : ℂ) * (E : ℂ) + (k : ℕ) * (E : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [mul_add, mul_one, ← hpow]; ring

/-- Continuity of $\hat{n}_k(z)$ on $\{\mathrm{Re}(z) > 0\}$. -/
theorem continuousOn_halfLaplaceC {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (k : ℕ) :
    ContinuousOn (halfLaplaceC α E Δ σ k) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.re := hz₀
  have hfn : halfLaplaceC α E Δ σ k = fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ),
      Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) k : ℂ) :=
    funext (halfLaplaceC_def α E Δ σ k)
  rw [hfn]
  refine ContinuousAt.continuousWithinAt ?_
  have hcont_at : ContinuousAt (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ),
      Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) k : ℂ)) z₀ := by
    refine continuousAt_of_dominated (bound := fun t : ℝ ↦ Real.exp (-(z₀.re / 2) * t)) ?_ ?_
      (exp_neg_integrableOn_Ioi 0 (half_pos hz₀_pos)) (Eventually.of_forall fun t ↦ by fun_prop)
    · filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hz₀_pos)] with z hz
      have hzre : 0 < z.re := by
        have hd : ‖z - z₀‖ < z₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have := (abs_le.mp ((Complex.abs_re_le_norm (z - z₀)).trans hd.le)).1
        simp only [sub_re] at this; linarith
      exact (integrableOn_halfLaplaceC hα hE k hzre).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hz₀_pos)] with z hz
      have hzre : z₀.re / 2 ≤ z.re := by
        have hd : ‖z - z₀‖ < z₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have := (abs_le.mp ((Complex.abs_re_le_norm (z - z₀)).trans hd.le)).1
        simp only [sub_re] at this; linarith
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (halfC_halfLineSol_nonneg hα hE ht.le k)]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]
      calc Real.exp (-z.re * t) * halfC (halfLineSol α E Δ σ t) k
          ≤ Real.exp (-z.re * t) * 1 :=
            mul_le_mul_of_nonneg_left (halfC_halfLineSol_le_one hα hE ht.le k) (Real.exp_pos _).le
        _ ≤ Real.exp (-(z₀.re / 2) * t) := by
            rw [mul_one]; exact Real.exp_le_exp.mpr (by nlinarith)
  exact hcont_at

/-- Repaired Lemma 5 (Analyticity, lines 1295–1301 of `main.tex`): `halfLaplaceCExt` is
holomorphic on $\mathbb{C} \setminus (\{0, z_S\} \cup [z_1^*, z_2])$. -/
theorem differentiableOn_halfLaplaceCExt {α E Δ : ℝ} (hα : 0 < α) (hED : 0 < E + Δ)
    (σ : ℝ) (k : ℕ) :
    DifferentiableOn ℂ (halfLaplaceCExt α E Δ σ k)
      (({(0 : ℂ), (halfPoleS E σ : ℂ)} ∪
        Complex.ofReal '' Set.Icc (halfBranchZ1Star α E Δ σ) (halfBranchZ2 α E Δ σ))ᶜ) := by
  intro z hz
  simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hz
  obtain ⟨⟨hz0, hzS⟩, hcut⟩ := hz
  have hw_cut : halfRescaledW α E Δ σ z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
    rwa [halfRescaledW_mem_Icc_iff hα E Δ σ z]
  have hd_omega : DifferentiableAt ℂ (halfOmega α E Δ σ) z := by
    rw [show halfOmega α E Δ σ = fun u ↦ u + Complex.exp (σ : ℂ) +
        (α : ℂ) * Complex.exp (Δ : ℂ) + (α : ℂ) * Complex.exp (E : ℂ) from
      funext (halfOmega_def α E Δ σ)]
    fun_prop
  have hd_w : DifferentiableAt ℂ (halfRescaledW α E Δ σ) z :=
    hd_omega.div_const _
  have hd_sqrt : DifferentiableAt ℂ (halfSqrtDisc α E Δ σ) z :=
    ((differentiableAt_sqrtW2SubOne hw_cut).comp z hd_w).const_mul _
  have hd_phi : DifferentiableAt ℂ (halfPhi α E Δ σ) z := by
    have : halfPhi α E Δ σ =
        fun u ↦ (halfOmega α E Δ σ u - halfSqrtDisc α E Δ σ u) / (2 * (α : ℂ)) :=
      funext (halfPhi_eq α E Δ σ)
    rw [this]; exact (hd_omega.sub hd_sqrt).div_const _
  have hd_phi2 : DifferentiableAt ℂ (halfPhiTwo α E Δ σ) z := by
    have : halfPhiTwo α E Δ σ =
        fun u ↦ (halfOmega α E Δ σ u + halfSqrtDisc α E Δ σ u) / (2 * (α : ℂ)) :=
      funext (halfPhiTwo_eq α E Δ σ)
    rw [this]; exact (hd_omega.add hd_sqrt).div_const _
  have hden1 : z * (z - (halfPoleS E σ : ℂ)) ≠ 0 := mul_ne_zero hz0 (sub_ne_zero.mpr hzS)
  have hden2 : 1 - halfPhiTwo α E Δ σ z ≠ 0 := one_sub_halfPhiTwo_ne_zero hα hED σ z
  have hd_pref : DifferentiableAt ℂ
      (fun u : ℂ ↦ Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / (u * (u - (halfPoleS E σ : ℂ)))) z :=
    (differentiableAt_const _).div
      (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const _))) hden1
  have hd_sum : ∀ m : ℕ, DifferentiableAt ℂ
      (fun u : ℂ ↦ ∑ j ∈ Finset.range m, halfPhi α E Δ σ u ^ j) z := fun m ↦
    DifferentiableAt.fun_sum fun j _ ↦ hd_phi.pow j
  have hd_all : DifferentiableAt ℂ (halfLaplaceCExt α E Δ σ k) z := by
    rw [show halfLaplaceCExt α E Δ σ k = fun u : ℂ ↦
        Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / (u * (u - (halfPoleS E σ : ℂ))) *
          (1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ u)) *
            ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ u ^ j) -
              Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ u ^ j)) from
      funext (halfLaplaceCExt_def α E Δ σ k)]
    exact hd_pref.mul ((differentiableAt_const 1).add
      (((differentiableAt_const _).div ((differentiableAt_const 1).sub hd_phi2) hden2).mul
        ((hd_sum (k + 1)).sub ((hd_sum k).const_mul _))))
  exact hd_all.differentiableWithinAt

/-- Holomorphy of `halfLaplaceCExt` on the entire open right half-plane $\{\mathrm{Re}(z) > 0\}$. -/
theorem differentiableOn_halfLaplaceCExt_rightHalfPlane {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hED : 0 < E + Δ) (σ : ℝ) (k : ℕ) :
    DifferentiableOn ℂ (halfLaplaceCExt α E Δ σ k) {z : ℂ | 0 < z.re} := by
  refine (differentiableOn_halfLaplaceCExt hα hED σ k).mono fun z hz ↦ ?_
  simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨⟨fun h ↦ by simp [h] at hz, fun h ↦ ?_⟩, ?_⟩
  · have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this
    linarith [halfPoleS_neg hE σ, Set.mem_ofPred.mp hz]
  · rintro ⟨x, ⟨_, hx2⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re] at hz
    linarith [halfBranchZ2_neg hα.le E Δ σ]

/-- Full Proposition `prop:expression of st st` on $\{\mathrm{Re}(z) > 0\}$, including across the
removable singularity $z = z_A$ when $\Delta > \Delta_c$. -/
theorem halfLaplaceC_eq_ext {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E) (hED : 0 < E + Δ) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) :
    halfLaplaceC α E Δ σ k z = halfLaplaceCExt α E Δ σ k z := by
  by_cases hzA : z = (halfPoleA α E Δ σ : ℂ)
  · have hseq : Tendsto (fun n : ℕ ↦ z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 z) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
            tendsto_natCast_atTop_atTop))
      simpa using tendsto_const_nhds.add h0
    have hmem : ∀ n : ℕ, 0 < (z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)).re := fun n ↦ by
      simp only [add_re, Complex.ofReal_re]
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      linarith [hz]
    have hopen : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 := ((continuousOn_halfLaplaceC (Δ := Δ) (σ := σ) hα.le hE k).continuousAt
      (hopen.mem_nhds hz)).tendsto.comp hseq
    have h2 := ((differentiableOn_halfLaplaceCExt_rightHalfPlane hα hE hED σ
      k).continuousOn.continuousAt (hopen.mem_nhds hz)).tendsto.comp hseq
    have hagree : ∀ n : ℕ,
        halfLaplaceC α E Δ σ k (z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) =
          halfLaplaceCExt α E Δ σ k (z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) := fun n ↦ by
      have hne : z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ (halfPoleA α E Δ σ : ℂ) := by
        rw [hzA]; intro h
        have h0 : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) = 0 := by linear_combination h
        exact (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne'
          (Complex.ofReal_eq_zero.mp h0)
      rw [halfLaplaceC_eq_formula hα hE k (hmem n) hne,
        ← halfLaplaceCExt_eq_formula hα.ne' hne
          (halfCoeffB_denom_ne_zero_of_gt_neg_exp hα E Δ σ
            ((neg_lt_zero.mpr (Real.exp_pos σ)).trans (hmem n)))
          (one_sub_halfPhiTwo_ne_zero hα hED σ _) k]
    exact tendsto_nhds_unique (h1.congr fun n ↦ hagree n) h2
  · rw [halfLaplaceC_eq_formula hα hE k hz hzA,
      ← halfLaplaceCExt_eq_formula hα.ne' hzA
        (halfCoeffB_denom_ne_zero_of_gt_neg_exp hα E Δ σ
          ((neg_lt_zero.mpr (Real.exp_pos σ)).trans hz))
        (one_sub_halfPhiTwo_ne_zero hα hED σ z) k]

/-- Exact real branch-cut characterization: $\Omega(x)^2 - 4\alpha^2 e^{E+\Delta} \le 0$ iff
$x \in [z_1^*, z_2]$. -/
theorem real_disc_nonpos_iff_mem_Icc {α : ℝ} (hα : 0 < α) (E Δ σ x : ℝ) :
    (x + Real.exp σ + α * Real.exp Δ + α * Real.exp E) ^ 2 - 4 * α ^ 2 * Real.exp (E + Δ) ≤ 0 ↔
      x ∈ Set.Icc (halfBranchZ1Star α E Δ σ) (halfBranchZ2 α E Δ σ) := by
  have hfac : (x + Real.exp σ + α * Real.exp Δ + α * Real.exp E) ^ 2 -
      4 * α ^ 2 * Real.exp (E + Δ) =
      (x - halfBranchZ1Star α E Δ σ) * (x - halfBranchZ2 α E Δ σ) := by
    rw [halfBranchZ1Star_def, halfBranchZ2_def, exp_half_add_sq_aux, exp_half_sub_sq_aux]
    have hcsq : (2 * α * Real.exp ((E + Δ) / 2)) ^ 2 = 4 * α ^ 2 * Real.exp (E + Δ) := by
      calc _ = 4 * α ^ 2 * Real.exp ((E + Δ) / 2) ^ 2 := by ring
        _ = 4 * α ^ 2 * Real.exp (E + Δ) := by rw [exp_half_sq_aux]
    nlinarith [hcsq]
  have hlt : halfBranchZ1Star α E Δ σ < halfBranchZ2 α E Δ σ :=
    (halfBranchZ1Star_lt_written hα E Δ σ).trans (halfBranchZ1Written_lt_z2 hα E Δ σ)
  rw [hfac, mul_nonpos_iff, Set.mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨by linarith, by linarith⟩

/-- Erratum counterexample for Lemma 5 (`\eqref{z_1 and z_2}`, lines 1295–1300 of `main.tex`):
for every $\alpha > 0$, $z_1^* < z_1$, and there exists $x \notin [z_1, z_2]$ where the
discriminant $\Omega(x)^2 - 4\alpha^2 e^{E+\Delta}$ is strictly negative. -/
theorem lem_analyticity_branch_cut_erratum {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    halfBranchZ1Star α E Δ σ < halfBranchZ1Written α E Δ σ ∧
      ∃ x : ℝ, x ∉ Set.Icc (halfBranchZ1Written α E Δ σ) (halfBranchZ2 α E Δ σ) ∧
        (x + Real.exp σ + α * Real.exp Δ + α * Real.exp E) ^ 2 -
          4 * α ^ 2 * Real.exp (E + Δ) < 0 := by
  have hlt1 := halfBranchZ1Star_lt_written hα E Δ σ
  have hlt2 := halfBranchZ1Written_lt_z2 hα E Δ σ
  refine ⟨hlt1, (halfBranchZ1Star α E Δ σ + halfBranchZ1Written α E Δ σ) / 2, ?_, ?_⟩
  · simp only [Set.mem_Icc, not_and_or, not_le]; left; linarith
  · set x := (halfBranchZ1Star α E Δ σ + halfBranchZ1Written α E Δ σ) / 2
    have hfac : (x + Real.exp σ + α * Real.exp Δ + α * Real.exp E) ^ 2 -
        4 * α ^ 2 * Real.exp (E + Δ) =
        (x - halfBranchZ1Star α E Δ σ) * (x - halfBranchZ2 α E Δ σ) := by
      rw [halfBranchZ1Star_def, halfBranchZ2_def, exp_half_add_sq_aux, exp_half_sub_sq_aux]
      have hcsq : (2 * α * Real.exp ((E + Δ) / 2)) ^ 2 = 4 * α ^ 2 * Real.exp (E + Δ) := by
        calc _ = 4 * α ^ 2 * Real.exp ((E + Δ) / 2) ^ 2 := by ring
          _ = 4 * α ^ 2 * Real.exp (E + Δ) := by rw [exp_half_sq_aux]
      nlinarith [hcsq]
    rw [hfac]
    exact mul_neg_of_pos_of_neg (by dsimp [x]; linarith) (by dsimp [x]; linarith)

end Section5Analyticity

end Papers.arxiv_2508_19983
