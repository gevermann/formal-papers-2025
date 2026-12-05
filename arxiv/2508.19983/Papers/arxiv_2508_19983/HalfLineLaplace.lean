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

public import Papers.arxiv_2508_19983.HalfLineODE
public import Papers.arxiv_2508_19983.HalfLineSqrtBranch

/-!
# Half-Line Characteristic Roots, Explicit Transform Formulas, and Lemmas 1–4

This module formalizes the characteristic roots $\theta_1(z), \theta_2(z)$, spatial multipliers
$\varphi(z), \varphi_2(z)$, boundary-matching coefficient $B(z)$, explicit transform formulas
(`halfLaplaceCFormula`, `halfLaplaceCExt`), and Section 5 Lemmas 1–4 of E. Franco and
J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic proofreading*
(`arXiv:2508.19983`), including the vertical-line bound `norm_halfPhi_le_real` and the
erratum counterexample to Lemma `lem: theta_1 small teta_2 large`.

## Main declarations

- `Papers.arxiv_2508_19983.halfThetaOne`, `Papers.arxiv_2508_19983.halfThetaTwo`,
  `Papers.arxiv_2508_19983.halfPhi`, `Papers.arxiv_2508_19983.halfPhiTwo`,
  `Papers.arxiv_2508_19983.halfPhiReal`, `Papers.arxiv_2508_19983.halfCoeffB`,
  `Papers.arxiv_2508_19983.halfLaplacePart`,
  `Papers.arxiv_2508_19983.halfLaplaceCFormula`,
  `Papers.arxiv_2508_19983.halfLaplaceCExt`: characteristic roots, explicit transforms, and
  removable-singularity continuation across $z_A$ and $-e^\sigma$.
- `Papers.arxiv_2508_19983.halfLaplaceS_eq_formula`,
  `Papers.arxiv_2508_19983.differentiableOn_halfLaplaceSFormula`: Lemma 1.
- `Papers.arxiv_2508_19983.halfLaplacePart_satisfies_difference`: Lemma 2.
- `Papers.arxiv_2508_19983.halfThetaOne_pow_hom`,
  `Papers.arxiv_2508_19983.halfThetaTwo_pow_hom`,
  `Papers.arxiv_2508_19983.hom_recurrence_eq_linear_comb`: Lemma 3 and recurrence solution.
- `Papers.arxiv_2508_19983.lem_theta_bound_written_erratum`,
  `Papers.arxiv_2508_19983.one_lt_norm_halfThetaTwo`,
  `Papers.arxiv_2508_19983.norm_halfThetaOne_lt_one`: Lemma 4 (`lem: theta_1 small teta_2 large`),
  repaired domain $\{\mathrm{Re}(z) > -e^\sigma\}$, and counterexample on $\mathbb{C}$.
- `Papers.arxiv_2508_19983.norm_halfPhi_le_real`: sharp vertical-line bound for $\varphi$.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 5 (lines 1119–1275):
- Lemma 1 (`\eqref{zS}`, `\eqref{n_S roof}`): `halfLaplaceS_eq_formula`,
  `differentiableOn_halfLaplaceSFormula`.
- Lemma 2 (`\eqref{Laplace part}`, `\eqref{Laplace difference}`):
  `halfLaplacePart_satisfies_difference`.
- Lemma 3 (`\eqref{hom}`, `\eqref{teta1 and teta2}`): `halfThetaOne_pow_hom`,
  `halfThetaTwo_pow_hom`, `hom_recurrence_eq_linear_comb`.
- Lemma 4: `lem_theta_bound_written_erratum`,
  `one_lt_norm_halfThetaTwo`, `norm_halfThetaOne_lt_one`.
- Proposition `prop:expression of st st` terms: `halfPhi`, `halfCoeffB`,
  `halfLaplaceCFormula`, `halfLaplaceCExt`.

## Formalization Notes

In Section 5, Lemma `lem: theta_1 small teta_2 large` (lines 1203–1209 of `main.tex`), the
inequalities $|\theta_1(z)| \le 1$ and $|\theta_2(z)| \ge 1$ are stated for all $z \in \mathbb{C}$,
which fails at the branch point $z_2$, where $\sqrt{\Omega^2 - 4\alpha^2 e^{E+\Delta}} = 0$ and
$|\theta_1(z_2)| = |\theta_2(z_2)| = e^{(\Delta - E)/2}$ (`lem_theta_bound_written_erratum`). The
strict bounds $|\theta_1(z)| < 1 < |\theta_2(z)|$ hold on the right half-plane
$\{\mathrm{Re}(z) > -e^\sigma\}$ (`norm_halfThetaOne_lt_one`, `one_lt_norm_halfThetaTwo`).
-/

@[expose] public section

open Complex Filter Set Topology

namespace Papers.arxiv_2508_19983

/-! ### Characteristic Roots, Spatial Multipliers, and Explicit Transform Formulas -/

section LaplaceFormulas

private lemma exp_half_sq (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
  rw [sq, ← Real.exp_add, add_halves]

private lemma exp_half_sub_sq (E Δ : ℝ) :
    (Real.exp (E / 2) - Real.exp (Δ / 2)) ^ 2 =
      Real.exp E + Real.exp Δ - 2 * Real.exp ((E + Δ) / 2) := by
  have hmul : Real.exp (E / 2) * Real.exp (Δ / 2) = Real.exp ((E + Δ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (E / 2) - Real.exp (Δ / 2)) ^ 2
      = Real.exp (E / 2) ^ 2 + Real.exp (Δ / 2) ^ 2 -
          2 * (Real.exp (E / 2) * Real.exp (Δ / 2)) := by ring
    _ = Real.exp E + Real.exp Δ - 2 * Real.exp ((E + Δ) / 2) := by
          rw [exp_half_sq, exp_half_sq, hmul]

/-- Smaller characteristic root $\theta_1(z)$ (`\eqref{teta1 and teta2}`). -/
noncomputable def halfThetaOne (α E Δ σ : ℝ) (z : ℂ) : ℂ :=
  (halfOmega α E Δ σ z - halfSqrtDisc α E Δ σ z) / (2 * (α : ℂ) * Complex.exp (E : ℂ))

theorem halfThetaOne_def (α E Δ σ : ℝ) (z : ℂ) :
    halfThetaOne α E Δ σ z =
      (halfOmega α E Δ σ z - halfSqrtDisc α E Δ σ z) / (2 * (α : ℂ) * Complex.exp (E : ℂ)) :=
  rfl

/-- Larger characteristic root $\theta_2(z)$ (`\eqref{teta1 and teta2}`). -/
noncomputable def halfThetaTwo (α E Δ σ : ℝ) (z : ℂ) : ℂ :=
  (halfOmega α E Δ σ z + halfSqrtDisc α E Δ σ z) / (2 * (α : ℂ) * Complex.exp (E : ℂ))

theorem halfThetaTwo_def (α E Δ σ : ℝ) (z : ℂ) :
    halfThetaTwo α E Δ σ z =
      (halfOmega α E Δ σ z + halfSqrtDisc α E Δ σ z) / (2 * (α : ℂ) * Complex.exp (E : ℂ)) :=
  rfl

/-- Spatial multiplier $\varphi(z) = e^E \theta_1(z)$ (Proposition `prop:expression of st st`). -/
noncomputable def halfPhi (α E Δ σ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (E : ℂ) * halfThetaOne α E Δ σ z

theorem halfPhi_def (α E Δ σ : ℝ) (z : ℂ) :
    halfPhi α E Δ σ z = Complex.exp (E : ℂ) * halfThetaOne α E Δ σ z := rfl

/-- Companion spatial multiplier $\varphi_2(z) = e^E \theta_2(z)$. -/
noncomputable def halfPhiTwo (α E Δ σ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (E : ℂ) * halfThetaTwo α E Δ σ z

theorem halfPhiTwo_def (α E Δ σ : ℝ) (z : ℂ) :
    halfPhiTwo α E Δ σ z = Complex.exp (E : ℂ) * halfThetaTwo α E Δ σ z := rfl

/-- Explicit closed form $\varphi(z) = \frac{1}{2\alpha}(\Omega(z) - \sqrt{\Omega(z)^2 -
4\alpha^2 e^{E+\Delta}})$ matching line 1272 of `main.tex`. -/
theorem halfPhi_eq (α E Δ σ : ℝ) (z : ℂ) :
    halfPhi α E Δ σ z = (halfOmega α E Δ σ z - halfSqrtDisc α E Δ σ z) / (2 * (α : ℂ)) := by
  rw [halfPhi, halfThetaOne]; field_simp [Complex.exp_ne_zero]

theorem halfPhiTwo_eq (α E Δ σ : ℝ) (z : ℂ) :
    halfPhiTwo α E Δ σ z = (halfOmega α E Δ σ z + halfSqrtDisc α E Δ σ z) / (2 * (α : ℂ)) := by
  rw [halfPhiTwo, halfThetaTwo]; field_simp [Complex.exp_ne_zero]

private lemma halfOmega_eq_mul_rescaledW {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) :
    halfOmega α E Δ σ z =
      2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) * halfRescaledW α E Δ σ z := by
  rw [halfRescaledW_def]
  have hc : 2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα)) (Complex.exp_ne_zero _)
  exact (mul_div_cancel₀ _ hc).symm

theorem halfThetaTwo_eq_exp_mul_add_sqrtW2SubOne {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) :
    halfThetaTwo α E Δ σ z =
      Complex.exp (((Δ - E) / 2 : ℝ) : ℂ) *
        (halfRescaledW α E Δ σ z + sqrtW2SubOne (halfRescaledW α E Δ σ z)) := by
  rw [halfThetaTwo, halfOmega_eq_mul_rescaledW hα, halfSqrtDisc_def, ← mul_add]
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hratio : Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) / Complex.exp (E : ℂ) =
      Complex.exp (((Δ - E) / 2 : ℝ) : ℂ) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  rw [← hratio]; field_simp [hαc, Complex.exp_ne_zero]

theorem halfThetaOne_eq_exp_div_add_sqrtW2SubOne {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) :
    halfThetaOne α E Δ σ z =
      Complex.exp (((Δ - E) / 2 : ℝ) : ℂ) /
        (halfRescaledW α E Δ σ z + sqrtW2SubOne (halfRescaledW α E Δ σ z)) := by
  have hsub : halfThetaOne α E Δ σ z =
      Complex.exp (((Δ - E) / 2 : ℝ) : ℂ) *
        (halfRescaledW α E Δ σ z - sqrtW2SubOne (halfRescaledW α E Δ σ z)) := by
    rw [halfThetaOne, halfOmega_eq_mul_rescaledW hα, halfSqrtDisc_def, ← mul_sub]
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    have hratio : Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) / Complex.exp (E : ℂ) =
        Complex.exp (((Δ - E) / 2 : ℝ) : ℂ) := by
      rw [← Complex.exp_sub]; congr 1; push_cast; ring
    rw [← hratio]; field_simp [hαc, Complex.exp_ne_zero]
  rw [hsub, eq_div_iff (add_sqrtW2SubOne_ne_zero _), mul_assoc,
    mul_comm (halfRescaledW α E Δ σ z - _), add_sqrtW2SubOne_mul_sub, mul_one]

/-- Rationalized form $\varphi(z) = \frac{e^{(E+\Delta)/2}}{w(z) + \sqrt{w(z)^2 - 1}}$ matching
line 1372 of `main.tex`. -/
theorem halfPhi_eq_exp_div_add_sqrtW2SubOne {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) :
    halfPhi α E Δ σ z =
      Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) /
        (halfRescaledW α E Δ σ z + sqrtW2SubOne (halfRescaledW α E Δ σ z)) := by
  rw [halfPhi, halfThetaOne_eq_exp_div_add_sqrtW2SubOne hα, mul_div_assoc', ← Complex.exp_add]
  congr 2; push_cast; ring

theorem halfPhi_add_halfPhiTwo {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) :
    halfPhi α E Δ σ z + halfPhiTwo α E Δ σ z = halfOmega α E Δ σ z / (α : ℂ) := by
  rw [halfPhi_eq, halfPhiTwo_eq]; field_simp [Complex.ofReal_ne_zero.mpr hα]; ring

theorem halfPhi_mul_halfPhiTwo {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) :
    halfPhi α E Δ σ z * halfPhiTwo α E Δ σ z = Complex.exp ((E + Δ : ℝ) : ℂ) := by
  rw [halfPhi_eq, halfPhiTwo_eq]
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  calc _ = (halfOmega α E Δ σ z ^ 2 - halfSqrtDisc α E Δ σ z ^ 2) / (4 * (α : ℂ) ^ 2) := by ring
    _ = (4 * (α : ℂ) ^ 2 * Complex.exp ((E + Δ : ℝ) : ℂ)) / (4 * (α : ℂ) ^ 2) := by
          rw [halfSqrtDisc_sq hα]; ring
    _ = Complex.exp ((E + Δ : ℝ) : ℂ) := by field_simp [hαc]

/-- Real-valued spatial multiplier $\varphi_{\mathbb{R}}(x)$ for real $x \ge z_2$. -/
noncomputable def halfPhiReal (α E Δ σ x : ℝ) : ℝ :=
  (x + Real.exp σ + α * Real.exp Δ + α * Real.exp E -
    Real.sqrt ((x + Real.exp σ + α * Real.exp Δ + α * Real.exp E) ^ 2 -
      4 * α ^ 2 * Real.exp (E + Δ))) / (2 * α)

theorem halfPhiReal_def (α E Δ σ x : ℝ) :
    halfPhiReal α E Δ σ x =
      (x + Real.exp σ + α * Real.exp Δ + α * Real.exp E -
        Real.sqrt ((x + Real.exp σ + α * Real.exp Δ + α * Real.exp E) ^ 2 -
          4 * α ^ 2 * Real.exp (E + Δ))) / (2 * α) := rfl

theorem halfPhiReal_zero (α E Δ σ : ℝ) : halfPhiReal α E Δ σ 0 = phiRate α E Δ σ := by
  rw [halfPhiReal_def, phiRate_def, omegaDisc_def, omegaZero_def]; congr 2 <;> ring_nf

theorem halfPhi_ofReal {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {x : ℝ}
    (hx : halfBranchZ2 α E Δ σ ≤ x) :
    halfPhi α E Δ σ (x : ℂ) = (halfPhiReal α E Δ σ x : ℂ) := by
  rw [halfPhi_eq, halfSqrtDisc_def, halfPhiReal_def]
  set c : ℝ := 2 * α * Real.exp ((E + Δ) / 2)
  have hc_pos : 0 < c := by positivity
  set s : ℝ := x + Real.exp σ + α * Real.exp Δ + α * Real.exp E
  have hw_eq : halfRescaledW α E Δ σ (x : ℂ) = ((s / c : ℝ) : ℂ) := by
    rw [halfRescaledW_def, halfOmega_def]; push_cast [Complex.ofReal_exp]; simp [s, c]
  have hw_ge : 1 ≤ s / c := by
    rw [one_le_div hc_pos]; rw [halfBranchZ2_def, exp_half_sub_sq] at hx; dsimp [s, c]; linarith
  have hsqrt_eq : c * Real.sqrt ((s / c) ^ 2 - 1) =
      Real.sqrt (s ^ 2 - 4 * α ^ 2 * Real.exp (E + Δ)) := by
    have hcsq : c ^ 2 = 4 * α ^ 2 * Real.exp (E + Δ) := by
      calc c ^ 2 = 4 * α ^ 2 * Real.exp ((E + Δ) / 2) ^ 2 := by dsimp [c]; ring
        _ = 4 * α ^ 2 * Real.exp (E + Δ) := by rw [exp_half_sq]
    calc c * Real.sqrt ((s / c) ^ 2 - 1)
        = Real.sqrt (c ^ 2) * Real.sqrt ((s / c) ^ 2 - 1) := by rw [Real.sqrt_sq hc_pos.le]
      _ = Real.sqrt (c ^ 2 * ((s / c) ^ 2 - 1)) := (Real.sqrt_mul (sq_nonneg c) _).symm
      _ = Real.sqrt (s ^ 2 - 4 * α ^ 2 * Real.exp (E + Δ)) := by
            rw [mul_sub, div_pow, mul_div_cancel₀ _ (sq_pos_of_pos hc_pos).ne', mul_one, hcsq]
  rw [hw_eq, sqrtW2SubOne_ofReal_of_one_le hw_ge, halfOmega_def,
    show 2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) *
        (Real.sqrt ((s / c) ^ 2 - 1) : ℂ) =
      (Real.sqrt (s ^ 2 - 4 * α ^ 2 * Real.exp (E + Δ)) : ℂ) by
      rw [← hsqrt_eq]; simp only [c]; push_cast [Complex.ofReal_exp]; ring]
  push_cast [Complex.ofReal_exp]; simp only [s]; push_cast; ring

theorem halfPhi_zero {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    halfPhi α E Δ σ 0 = (phiRate α E Δ σ : ℂ) := by
  simpa [halfPhiReal_zero] using halfPhi_ofReal hα E Δ σ (halfBranchZ2_neg hα.le E Δ σ).le

/-- Boundary-matching coefficient $B(z) = -\frac{\alpha e^E (e^\Delta - 1)}{z + e^\sigma +
\alpha e^\Delta - \alpha \varphi(z)}$ (Proposition `prop:expression of st st`). -/
noncomputable def halfCoeffB (α E Δ σ : ℝ) (z : ℂ) : ℂ :=
  -((α : ℂ) * Complex.exp (E : ℂ) * (Complex.exp (Δ : ℂ) - 1)) /
    (z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) - (α : ℂ) * halfPhi α E Δ σ z)

theorem halfCoeffB_def (α E Δ σ : ℝ) (z : ℂ) :
    halfCoeffB α E Δ σ z =
      -((α : ℂ) * Complex.exp (E : ℂ) * (Complex.exp (Δ : ℂ) - 1)) /
        (z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) -
          (α : ℂ) * halfPhi α E Δ σ z) := rfl

theorem halfCoeffB_zero {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    halfCoeffB α E Δ σ 0 = (coeffBZero α E Δ σ : ℂ) := by
  rw [halfCoeffB, halfPhi_zero hα, coeffBZero_def]; push_cast [Complex.ofReal_exp]; ring

/-- Particular solution $\hat{n}_k^{(p)}(z) = A(z) e^{-k E} \hat{n}_S(z)$
(`\eqref{Laplace part}`). -/
noncomputable def halfLaplacePart (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  halfCoeffA α E Δ σ z * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) * halfLaplaceSFormula E σ z

theorem halfLaplacePart_def (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) :
    halfLaplacePart α E Δ σ k z =
      halfCoeffA α E Δ σ z * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
        halfLaplaceSFormula E σ z := rfl

/-- Explicit Laplace transform formula
$\hat{n}_k(z) = A(z) \hat{n}_S(z) e^{-k E} (1 + B(z) \varphi(z)^k)$
(`\eqref{formula entire line}`). -/
noncomputable def halfLaplaceCFormula (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  halfCoeffA α E Δ σ z * halfLaplaceSFormula E σ z * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
    (1 + halfCoeffB α E Δ σ z * halfPhi α E Δ σ z ^ k)

theorem halfLaplaceCFormula_def (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) :
    halfLaplaceCFormula α E Δ σ k z =
      halfCoeffA α E Δ σ z * halfLaplaceSFormula E σ z * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
        (1 + halfCoeffB α E Δ σ z * halfPhi α E Δ σ z ^ k) := rfl

/-- Exact algebraic analytic continuation of `halfLaplaceCFormula` across the removable
singularities $z_A$ and $z_B = -e^\sigma$:
$$\frac{e^{-k E}}{z(z - z_S)} \left(1 + \frac{e^\Delta - 1}{1 - \varphi_2(z)}
  \left(\sum_{j=0}^k \varphi(z)^j - e^E \sum_{j=0}^{k-1} \varphi(z)^j\right)\right).$$ -/
noncomputable def halfLaplaceCExt (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / (z * (z - (halfPoleS E σ : ℂ))) *
    (1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
      ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
        Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j))

theorem halfLaplaceCExt_def (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) :
    halfLaplaceCExt α E Δ σ k z =
      Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / (z * (z - (halfPoleS E σ : ℂ))) *
        (1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
          ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
            Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)) := rfl

end LaplaceFormulas

/-! ### Section 5 Lemmas 1–4 and Vertical-Line Bounds -/

section Section5Lemmas

/-- Abstract Lemma 1 (`\eqref{zS}`, `\eqref{n_S roof}`): any solution of the first equation of
`\eqref{Laplace ODE half line}` satisfying $z(\hat{n}_S + \sum_k \hat{n}_k) = 1$ obeys
$\hat{n}_S(z) = \frac{z + e^\sigma}{z(z - z_S)}$. -/
theorem halfLaplaceS_eq_formula_of_system {E σ : ℝ} {z nS S : ℂ}
    (hz0 : z ≠ 0) (hzS : z ≠ (halfPoleS E σ : ℂ))
    (heq : (z + ((1 - Real.exp (-E))⁻¹ : ℂ)) * nS = 1 + Complex.exp (σ : ℂ) * S)
    (hmass : z * (nS + S) = 1) :
    nS = halfLaplaceSFormula E σ z := by
  have hS : S = z⁻¹ - nS := by
    have h1 : nS + S = z⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hmass)
    linear_combination h1
  have hden : z - (halfPoleS E σ : ℂ) ≠ 0 := sub_ne_zero.mpr hzS
  have hcoef : z + ((1 - Real.exp (-E))⁻¹ : ℂ) + Complex.exp (σ : ℂ) =
      z - (halfPoleS E σ : ℂ) := by
    rw [halfPoleS_def]; push_cast [Complex.ofReal_exp]; ring
  have hmul : (z - (halfPoleS E σ : ℂ)) * nS = (z + Complex.exp (σ : ℂ)) / z := by
    rw [hS] at heq
    rw [← hcoef]
    have h1 : (z + ((1 - Real.exp (-E))⁻¹ : ℂ) + Complex.exp (σ : ℂ)) * nS =
        1 + Complex.exp (σ : ℂ) * z⁻¹ := by linear_combination heq
    rw [h1]; field_simp [hz0]
  rw [halfLaplaceSFormula_def]
  field_simp [hz0, hden]
  have h2 := congrArg (· * z) hmul
  rw [div_mul_cancel₀ _ hz0] at h2
  linear_combination h2

/-- Concrete Lemma 1: for $\alpha \ge 0$, $E > 0$, and $\mathrm{Re}(z) > 0$,
$\hat{n}_S(z) = \frac{z + e^\sigma}{z(z - z_S)}$. -/
theorem halfLaplaceS_eq_formula {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
    {z : ℂ} (hz : 0 < z.re) :
    halfLaplaceS α E Δ σ z = halfLaplaceSFormula E σ z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hzS : z ≠ (halfPoleS E σ : ℂ) := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re] at this
    linarith [halfPoleS_neg hE σ]
  exact halfLaplaceS_eq_formula_of_system hz0 hzS (halfLaplaceS_eq hα hE hz)
    (halfLaplace_mass hα hE hz)

/-- Analyticity part of Lemma 1: $\hat{n}_S(z)$ is holomorphic on
$\mathbb{C} \setminus \{0, z_S\}$. -/
theorem differentiableOn_halfLaplaceSFormula (E σ : ℝ) :
    DifferentiableOn ℂ (halfLaplaceSFormula E σ) ({(0 : ℂ), (halfPoleS E σ : ℂ)}ᶜ) := by
  intro z hz
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  have hden : z * (z - (halfPoleS E σ : ℂ)) ≠ 0 :=
    mul_ne_zero hz.1 (sub_ne_zero.mpr hz.2)
  exact ((differentiableAt_id.add (differentiableAt_const _)).div
    ((differentiableAt_id : DifferentiableAt ℂ id z).mul
      ((differentiableAt_id : DifferentiableAt ℂ id z).sub (differentiableAt_const _)))
    hden).differentiableWithinAt

/-- Lemma 2 (`\eqref{Laplace part}`, `\eqref{Laplace difference}`): the particular sequence
$\hat{n}_k^{(p)}(z) = A(z) e^{-k E} \hat{n}_S(z)$ solves the inhomogeneous recurrence
`\eqref{Laplace difference}` for all $z \neq z_A$. -/
theorem halfLaplacePart_satisfies_difference {α E Δ σ : ℝ} {z : ℂ}
    (hzA : z ≠ (halfPoleA α E Δ σ : ℂ)) (k : ℕ) :
    halfOmega α E Δ σ z * halfLaplacePart α E Δ σ (k + 1) z =
      halfLaplaceSFormula E σ z * Complex.exp (-((k + 1 : ℕ) : ℂ) * (E : ℂ)) +
        (α : ℂ) * Complex.exp (E : ℂ) * halfLaplacePart α E Δ σ (k + 2) z +
        (α : ℂ) * Complex.exp (Δ : ℂ) * halfLaplacePart α E Δ σ k z := by
  rw [halfLaplacePart, halfLaplacePart, halfLaplacePart]
  have hA : halfCoeffA α E Δ σ z *
      (halfOmega α E Δ σ z - (α : ℂ) * (1 + Complex.exp ((E + Δ : ℝ) : ℂ))) = 1 := by
    rw [halfCoeffA_eq_inv_omega_sub, inv_mul_cancel₀]
    rw [halfOmega_sub_eq_sub_halfPoleA]; exact sub_ne_zero.mpr hzA
  have hexp2 : Complex.exp (E : ℂ) * Complex.exp (-((k + 2 : ℕ) : ℂ) * (E : ℂ)) =
      Complex.exp (-((k + 1 : ℕ) : ℂ) * (E : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp0 : Complex.exp (Δ : ℂ) * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) =
      Complex.exp ((E + Δ : ℝ) : ℂ) * Complex.exp (-((k + 1 : ℕ) : ℂ) * (E : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcomb : halfOmega α E Δ σ z *
        (halfCoeffA α E Δ σ z * Complex.exp (-((k + 1 : ℕ) : ℂ) * (E : ℂ)) *
          halfLaplaceSFormula E σ z) -
      (halfLaplaceSFormula E σ z * Complex.exp (-((k + 1 : ℕ) : ℂ) * (E : ℂ)) +
        (α : ℂ) * Complex.exp (E : ℂ) *
          (halfCoeffA α E Δ σ z * Complex.exp (-((k + 2 : ℕ) : ℂ) * (E : ℂ)) *
            halfLaplaceSFormula E σ z) +
        (α : ℂ) * Complex.exp (Δ : ℂ) *
          (halfCoeffA α E Δ σ z * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
            halfLaplaceSFormula E σ z)) =
      (halfCoeffA α E Δ σ z *
          (halfOmega α E Δ σ z - (α : ℂ) * (1 + Complex.exp ((E + Δ : ℝ) : ℂ))) - 1) *
        Complex.exp (-((k + 1 : ℕ) : ℂ) * (E : ℂ)) * halfLaplaceSFormula E σ z := by
    have h1 : (α : ℂ) * Complex.exp (E : ℂ) *
        (halfCoeffA α E Δ σ z * Complex.exp (-((k + 2 : ℕ) : ℂ) * (E : ℂ)) *
          halfLaplaceSFormula E σ z) =
        (α : ℂ) * halfCoeffA α E Δ σ z *
          (Complex.exp (E : ℂ) * Complex.exp (-((k + 2 : ℕ) : ℂ) * (E : ℂ))) *
          halfLaplaceSFormula E σ z := by ring
    have h2 : (α : ℂ) * Complex.exp (Δ : ℂ) *
        (halfCoeffA α E Δ σ z * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
          halfLaplaceSFormula E σ z) =
        (α : ℂ) * halfCoeffA α E Δ σ z *
          (Complex.exp (Δ : ℂ) * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ))) *
          halfLaplaceSFormula E σ z := by ring
    rw [h1, hexp2, h2, hexp0]; ring
  rw [hA, sub_self, zero_mul, zero_mul] at hcomb
  exact sub_eq_zero.mp hcomb

/-- Characteristic quadratic equation `\eqref{polinomio hom}` for $\theta_1(z)$. -/
theorem halfThetaOne_quadratic {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) :
    (α : ℂ) * Complex.exp (E : ℂ) * halfThetaOne α E Δ σ z ^ 2 -
      halfOmega α E Δ σ z * halfThetaOne α E Δ σ z + (α : ℂ) * Complex.exp (Δ : ℂ) = 0 := by
  have hsum := halfPhi_add_halfPhiTwo hα E Δ σ z
  have hprod := halfPhi_mul_halfPhiTwo hα E Δ σ z
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hE : Complex.exp (E : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hsum' : (α : ℂ) * (halfPhi α E Δ σ z + halfPhiTwo α E Δ σ z) = halfOmega α E Δ σ z := by
    rw [hsum, mul_div_cancel₀ _ hαc]
  have hprod' : Complex.exp (E : ℂ) * Complex.exp (Δ : ℂ) =
      halfPhi α E Δ σ z * halfPhiTwo α E Δ σ z := by
    rw [hprod, ← Complex.exp_add]; push_cast; rfl
  have hquad : (α : ℂ) * halfPhi α E Δ σ z ^ 2 - halfOmega α E Δ σ z * halfPhi α E Δ σ z +
      (α : ℂ) * (Complex.exp (E : ℂ) * Complex.exp (Δ : ℂ)) = 0 := by
    rw [← hsum', hprod']; ring
  have hmul : Complex.exp (E : ℂ) * ((α : ℂ) * Complex.exp (E : ℂ) * halfThetaOne α E Δ σ z ^ 2 -
      halfOmega α E Δ σ z * halfThetaOne α E Δ σ z + (α : ℂ) * Complex.exp (Δ : ℂ)) =
      (α : ℂ) * halfPhi α E Δ σ z ^ 2 - halfOmega α E Δ σ z * halfPhi α E Δ σ z +
        (α : ℂ) * (Complex.exp (E : ℂ) * Complex.exp (Δ : ℂ)) := by
    rw [halfPhi]; ring
  rw [hquad] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hE

/-- Characteristic quadratic equation `\eqref{polinomio hom}` for $\theta_2(z)$. -/
theorem halfThetaTwo_quadratic {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) :
    (α : ℂ) * Complex.exp (E : ℂ) * halfThetaTwo α E Δ σ z ^ 2 -
      halfOmega α E Δ σ z * halfThetaTwo α E Δ σ z + (α : ℂ) * Complex.exp (Δ : ℂ) = 0 := by
  have hsum := halfPhi_add_halfPhiTwo hα E Δ σ z
  have hprod := halfPhi_mul_halfPhiTwo hα E Δ σ z
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hE : Complex.exp (E : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hsum' : (α : ℂ) * (halfPhi α E Δ σ z + halfPhiTwo α E Δ σ z) = halfOmega α E Δ σ z := by
    rw [hsum, mul_div_cancel₀ _ hαc]
  have hprod' : Complex.exp (E : ℂ) * Complex.exp (Δ : ℂ) =
      halfPhi α E Δ σ z * halfPhiTwo α E Δ σ z := by
    rw [hprod, ← Complex.exp_add]; push_cast; rfl
  have hquad : (α : ℂ) * halfPhiTwo α E Δ σ z ^ 2 - halfOmega α E Δ σ z * halfPhiTwo α E Δ σ z +
      (α : ℂ) * (Complex.exp (E : ℂ) * Complex.exp (Δ : ℂ)) = 0 := by
    rw [← hsum', hprod']; ring
  have hmul : Complex.exp (E : ℂ) * ((α : ℂ) * Complex.exp (E : ℂ) * halfThetaTwo α E Δ σ z ^ 2 -
      halfOmega α E Δ σ z * halfThetaTwo α E Δ σ z + (α : ℂ) * Complex.exp (Δ : ℂ)) =
      (α : ℂ) * halfPhiTwo α E Δ σ z ^ 2 - halfOmega α E Δ σ z * halfPhiTwo α E Δ σ z +
        (α : ℂ) * (Complex.exp (E : ℂ) * Complex.exp (Δ : ℂ)) := by
    rw [halfPhiTwo]; ring
  rw [hquad] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hE

/-- Lemma 3 (`\eqref{hom}`, `\eqref{teta1 and teta2}`): $k \mapsto \theta_1(z)^k$ solves the
homogeneous recurrence `\eqref{hom}`. -/
theorem halfThetaOne_pow_hom {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) (k : ℕ) :
    halfOmega α E Δ σ z * halfThetaOne α E Δ σ z ^ (k + 1) =
      (α : ℂ) * Complex.exp (E : ℂ) * halfThetaOne α E Δ σ z ^ (k + 2) +
        (α : ℂ) * Complex.exp (Δ : ℂ) * halfThetaOne α E Δ σ z ^ k := by
  have hq := halfThetaOne_quadratic hα E Δ σ z
  rw [pow_add, pow_add, pow_one]
  linear_combination -halfThetaOne α E Δ σ z ^ k * hq

/-- Lemma 3 (`\eqref{hom}`, `\eqref{teta1 and teta2}`): $k \mapsto \theta_2(z)^k$ solves the
homogeneous recurrence `\eqref{hom}`. -/
theorem halfThetaTwo_pow_hom {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) (k : ℕ) :
    halfOmega α E Δ σ z * halfThetaTwo α E Δ σ z ^ (k + 1) =
      (α : ℂ) * Complex.exp (E : ℂ) * halfThetaTwo α E Δ σ z ^ (k + 2) +
        (α : ℂ) * Complex.exp (Δ : ℂ) * halfThetaTwo α E Δ σ z ^ k := by
  have hq := halfThetaTwo_quadratic hα E Δ σ z
  rw [pow_add, pow_add, pow_one]
  linear_combination -halfThetaTwo α E Δ σ z ^ k * hq

/-- General solution representation of the second-order homogeneous recurrence `\eqref{hom}` when
$\theta_1(z) \neq \theta_2(z)$. -/
theorem hom_recurrence_eq_linear_comb {α : ℝ} (hα : α ≠ 0) {E Δ σ : ℝ} {z : ℂ}
    (hne : halfThetaOne α E Δ σ z ≠ halfThetaTwo α E Δ σ z) {d : ℕ → ℂ}
    (hd : ∀ k : ℕ, halfOmega α E Δ σ z * d (k + 1) =
      (α : ℂ) * Complex.exp (E : ℂ) * d (k + 2) + (α : ℂ) * Complex.exp (Δ : ℂ) * d k) :
    ∃ C D : ℂ, ∀ k : ℕ, d k = C * halfThetaOne α E Δ σ z ^ k + D * halfThetaTwo α E Δ σ z ^ k := by
  set t1 := halfThetaOne α E Δ σ z
  set t2 := halfThetaTwo α E Δ σ z
  have hdiff : t2 - t1 ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨(t2 * d 0 - d 1) / (t2 - t1), (d 1 - t1 * d 0) / (t2 - t1), ?_⟩
  set C := (t2 * d 0 - d 1) / (t2 - t1)
  set D := (d 1 - t1 * d 0) / (t2 - t1)
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp only [pow_zero, mul_one, C, D]; field_simp [hdiff]; ring
  | one => simp only [pow_one, C, D]; field_simp [hdiff]; ring
  | more k ih0 ih1 =>
    have hαE : (α : ℂ) * Complex.exp (E : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) (Complex.exp_ne_zero _)
    have hrec := hd k
    have h1 := halfThetaOne_pow_hom hα E Δ σ z k
    have h2 := halfThetaTwo_pow_hom hα E Δ σ z k
    have hmul : (α : ℂ) * Complex.exp (E : ℂ) * d (k + 2) =
        (α : ℂ) * Complex.exp (E : ℂ) * (C * t1 ^ (k + 2) + D * t2 ^ (k + 2)) := by
      have hk1 : d (k + 1) = C * t1 ^ (k + 1) + D * t2 ^ (k + 1) := ih1
      have hk0 : d k = C * t1 ^ k + D * t2 ^ k := ih0
      linear_combination -hrec + halfOmega α E Δ σ z * hk1 -
        (α : ℂ) * Complex.exp (Δ : ℂ) * hk0 + C * h1 + D * h2
    exact mul_left_cancel₀ hαE hmul

private lemma one_le_cosh_real (s : ℝ) : 1 ≤ Real.cosh s := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hexp : 0 < Real.exp s := Real.exp_pos s
  rw [le_div_iff₀ two_pos, one_mul]
  have hsq : 0 ≤ (Real.exp s - 1) ^ 2 := sq_nonneg _
  have hprod : Real.exp s * 2 ≤ Real.exp s * (Real.exp s + (Real.exp s)⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ hexp.ne']
    nlinarith
  exact le_of_mul_le_mul_left hprod hexp

private lemma exp_lt_add_sqrt_of_cosh_lt {s x : ℝ} (hx : Real.cosh s < x) :
    Real.exp s < x + Real.sqrt (x ^ 2 - 1) := by
  have hcosh_ge : 1 ≤ Real.cosh s := one_le_cosh_real s
  have hsq : Real.sinh s ^ 2 < x ^ 2 - 1 := by
    have hcs := Real.cosh_sq_sub_sinh_sq s
    nlinarith
  have hsinh : Real.sinh s < Real.sqrt (x ^ 2 - 1) := by
    calc Real.sinh s ≤ |Real.sinh s| := le_abs_self _
      _ = Real.sqrt (Real.sinh s ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ < Real.sqrt (x ^ 2 - 1) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith [Real.cosh_add_sinh s]

private lemma cosh_lt_halfRescaledW_re {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : -Real.exp σ < z.re) :
    Real.cosh ((E - Δ) / 2) < (halfRescaledW α E Δ σ z).re := by
  have hc : 0 < 2 * α * Real.exp ((E + Δ) / 2) := by positivity
  rw [halfRescaledW_re, Real.cosh_eq, div_lt_div_iff₀ two_pos hc]
  have h1 : Real.exp ((E - Δ) / 2) * Real.exp ((E + Δ) / 2) = Real.exp E := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-((E - Δ) / 2)) * Real.exp ((E + Δ) / 2) = Real.exp Δ := by
    rw [← Real.exp_add]; congr 1; ring
  have hcalc : (Real.exp ((E - Δ) / 2) + Real.exp (-((E - Δ) / 2))) *
      (2 * α * Real.exp ((E + Δ) / 2)) = 2 * (α * Real.exp E + α * Real.exp Δ) := by
    calc (Real.exp ((E - Δ) / 2) + Real.exp (-((E - Δ) / 2))) *
          (2 * α * Real.exp ((E + Δ) / 2))
        = 2 * (α * (Real.exp ((E - Δ) / 2) * Real.exp ((E + Δ) / 2)) +
            α * (Real.exp (-((E - Δ) / 2)) * Real.exp ((E + Δ) / 2))) := by ring
      _ = 2 * (α * Real.exp E + α * Real.exp Δ) := by rw [h1, h2]
  rw [hcalc]; linarith

/-- Erratum counterexample for Lemma `lem: theta_1 small teta_2 large` (lines 1203–1209 of
`main.tex`): the global bounds $|\theta_1(z)| \le 1$ and $|\theta_2(z)| \ge 1$ fail on
$\mathbb{C}$ (specifically at the branch point $z_2$, where
$\sqrt{\Omega^2 - 4\alpha^2 e^{E+\Delta}} = 0$ and $|\theta_1(z_2)| = |\theta_2(z_2)| =
e^{(\Delta - E)/2}$). -/
theorem lem_theta_bound_written_erratum :
    (1 < ‖halfThetaOne 1 1 3 0 (halfBranchZ2 1 1 3 0 : ℂ)‖) ∧
      (‖halfThetaTwo 1 3 1 0 (halfBranchZ2 1 3 1 0 : ℂ)‖ < 1) := by
  have hw : ∀ E Δ : ℝ, halfRescaledW 1 E Δ 0 (halfBranchZ2 1 E Δ 0 : ℂ) = 1 := fun E Δ ↦ by
    rw [halfRescaledW_def, halfOmega_def, halfBranchZ2_def, exp_half_sub_sq]
    push_cast [Complex.ofReal_exp, Complex.ofReal_add, Complex.ofReal_div]
    have hne : (2 : ℂ) * Complex.exp (((E : ℂ) + (Δ : ℂ)) / 2) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
    have hnum : -(Complex.exp (0 : ℂ)) -
        (Complex.exp (E : ℂ) + Complex.exp (Δ : ℂ) -
          2 * Complex.exp (((E : ℂ) + (Δ : ℂ)) / 2)) +
        Complex.exp (0 : ℂ) + Complex.exp (Δ : ℂ) + Complex.exp (E : ℂ) =
        2 * Complex.exp (((E : ℂ) + (Δ : ℂ)) / 2) := by ring
    simp only [one_mul, mul_one]
    rw [hnum, div_self hne]
  have hs1 : sqrtW2SubOne 1 = 0 := by
    simpa using sqrtW2SubOne_ofReal_of_one_le (le_refl 1)
  constructor
  · rw [halfThetaOne_eq_exp_div_add_sqrtW2SubOne one_ne_zero, hw 1 3, hs1, add_zero, div_one,
      Complex.norm_exp, Complex.ofReal_re]
    norm_num
  · rw [halfThetaTwo_eq_exp_mul_add_sqrtW2SubOne one_ne_zero, hw 3 1, hs1, add_zero, mul_one,
      Complex.norm_exp, Complex.ofReal_re]
    norm_num

/-- Repaired Lemma 4: for $\alpha > 0$ and
$\mathrm{Re}(z) > -e^\sigma$, $1 < \|\theta_2(z)\|$. -/
theorem one_lt_norm_halfThetaTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : -Real.exp σ < z.re) :
    1 < ‖halfThetaTwo α E Δ σ z‖ := by
  have hcosh := cosh_lt_halfRescaledW_re hα E Δ σ hz
  have hw1 : 1 < (halfRescaledW α E Δ σ z).re := (one_le_cosh_real _).trans_lt hcosh
  have hge := norm_add_sqrtW2SubOne_ge hw1
  have hexp := exp_lt_add_sqrt_of_cosh_lt hcosh
  rw [halfThetaTwo_eq_exp_mul_add_sqrtW2SubOne hα.ne', norm_mul, Complex.norm_exp,
    Complex.ofReal_re]
  calc (1 : ℝ) = Real.exp ((Δ - E) / 2) * Real.exp ((E - Δ) / 2) := by
          rw [← Real.exp_add, show (Δ - E) / 2 + (E - Δ) / 2 = 0 by ring, Real.exp_zero]
    _ < Real.exp ((Δ - E) / 2) * ‖halfRescaledW α E Δ σ z +
          sqrtW2SubOne (halfRescaledW α E Δ σ z)‖ :=
        mul_lt_mul_of_pos_left (hexp.trans_le hge) (Real.exp_pos _)

/-- Repaired Lemma 4: for $\alpha > 0$ and
$\mathrm{Re}(z) > -e^\sigma$, $\|\theta_1(z)\| < 1$. -/
theorem norm_halfThetaOne_lt_one {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : -Real.exp σ < z.re) :
    ‖halfThetaOne α E Δ σ z‖ < 1 := by
  have hcosh := cosh_lt_halfRescaledW_re hα E Δ σ hz
  have hcosh' : Real.cosh ((Δ - E) / 2) < (halfRescaledW α E Δ σ z).re := by
    rwa [show (Δ - E) / 2 = -((E - Δ) / 2) by ring, Real.cosh_neg]
  have hw1 : 1 < (halfRescaledW α E Δ σ z).re := (one_le_cosh_real _).trans_lt hcosh
  have hge := norm_add_sqrtW2SubOne_ge hw1
  have hexp := exp_lt_add_sqrt_of_cosh_lt hcosh'
  rw [halfThetaOne_eq_exp_div_add_sqrtW2SubOne hα.ne', norm_div, Complex.norm_exp,
    Complex.ofReal_re, div_lt_one (lt_trans (Real.exp_pos _) (hexp.trans_le hge))]
  exact hexp.trans_le hge

/-- Vertical-line modulus bound for $\varphi$: for $\alpha > 0$, $\sigma_1 > z_2$, and $y \in
\mathbb{R}$, $\|\varphi(\sigma_1 + i y)\| \le \varphi_{\mathbb{R}}(\sigma_1)$. -/
theorem norm_halfPhi_le_real {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {σ₁ : ℝ}
    (hσ₁ : halfBranchZ2 α E Δ σ < σ₁) (y : ℝ) :
    ‖halfPhi α E Δ σ ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ halfPhiReal α E Δ σ σ₁ := by
  set z : ℂ := (σ₁ : ℂ) + (y : ℂ) * Complex.I
  have hz_re : z.re = σ₁ := by simp [z]
  have hw1 : 1 < (halfRescaledW α E Δ σ z).re :=
    (one_lt_halfRescaledW_re_iff hα E Δ σ z).mpr (hz_re ▸ hσ₁)
  set xr : ℝ := (halfRescaledW α E Δ σ z).re
  have hxr_eq : halfRescaledW α E Δ σ (σ₁ : ℂ) = (xr : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]; dsimp [xr]; rw [halfRescaledW_re, halfRescaledW_re, hz_re,
        Complex.ofReal_re]
    · rw [Complex.ofReal_im, halfRescaledW_def, halfOmega_def]
      have hden : 2 * (α : ℂ) * Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) =
          ((2 * α * Real.exp ((E + Δ) / 2) : ℝ) : ℂ) := by push_cast [Complex.ofReal_exp]; ring
      rw [hden, Complex.div_ofReal_im]; simp [Complex.exp_ofReal_im]
  have hreal_norm : ‖halfPhi α E Δ σ (σ₁ : ℂ)‖ =
      Real.exp ((E + Δ) / 2) / (xr + Real.sqrt (xr ^ 2 - 1)) := by
    rw [halfPhi_eq_exp_div_add_sqrtW2SubOne hα.ne', hxr_eq,
      sqrtW2SubOne_ofReal_of_one_le hw1.le, ← Complex.ofReal_add, norm_div, Complex.norm_exp,
      Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [Real.sqrt_nonneg (xr ^ 2 - 1)])]
  have hreal_pos : 0 ≤ halfPhiReal α E Δ σ σ₁ := by
    have h1 := halfPhi_ofReal hα E Δ σ hσ₁.le
    have h2 : halfPhi α E Δ σ (σ₁ : ℂ) =
        ((Real.exp ((E + Δ) / 2) / (xr + Real.sqrt (xr ^ 2 - 1)) : ℝ) : ℂ) := by
      rw [halfPhi_eq_exp_div_add_sqrtW2SubOne hα.ne', hxr_eq,
        sqrtW2SubOne_ofReal_of_one_le hw1.le]
      push_cast [Complex.ofReal_exp]; rfl
    have h3 : halfPhiReal α E Δ σ σ₁ = Real.exp ((E + Δ) / 2) / (xr + Real.sqrt (xr ^ 2 - 1)) :=
      Complex.ofReal_injective (h1.symm.trans h2)
    rw [h3]; exact div_nonneg (Real.exp_pos _).le (by linarith [Real.sqrt_nonneg (xr ^ 2 - 1)])
  have hnorm_real : ‖halfPhi α E Δ σ (σ₁ : ℂ)‖ = halfPhiReal α E Δ σ σ₁ := by
    rw [halfPhi_ofReal hα E Δ σ hσ₁.le, Complex.norm_real, Real.norm_of_nonneg hreal_pos]
  rw [← hnorm_real, hreal_norm, halfPhi_eq_exp_div_add_sqrtW2SubOne hα.ne', norm_div,
    Complex.norm_exp, Complex.ofReal_re]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le
    (by linarith [Real.sqrt_nonneg (xr ^ 2 - 1)]) (norm_add_sqrtW2SubOne_ge hw1)

/-- Denominator identity $z + e^\sigma + \alpha e^\Delta - \alpha \varphi(z) =
\alpha e^E (\theta_2(z) - 1)$. -/
theorem halfCoeffB_denom_eq {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) :
    z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) - (α : ℂ) * halfPhi α E Δ σ z =
      (α : ℂ) * Complex.exp (E : ℂ) * (halfThetaTwo α E Δ σ z - 1) := by
  have hsum : (α : ℂ) * (halfPhi α E Δ σ z + halfPhiTwo α E Δ σ z) = halfOmega α E Δ σ z := by
    rw [halfPhi_add_halfPhiTwo hα, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hα)]
  rw [halfOmega_def, halfPhiTwo] at hsum
  linear_combination -hsum

/-- Nonvanishing of the $B(z)$ denominator on $\{\mathrm{Re}(z) > -e^\sigma\}$. -/
theorem halfCoeffB_denom_ne_zero_of_gt_neg_exp {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : -Real.exp σ < z.re) :
    z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) - (α : ℂ) * halfPhi α E Δ σ z ≠ 0 := by
  rw [halfCoeffB_denom_eq hα.ne']
  refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne') (Complex.exp_ne_zero _)) ?_
  intro h
  have h1 : ‖halfThetaTwo α E Δ σ z‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
  linarith [one_lt_norm_halfThetaTwo hα E Δ σ hz]

/-- Factorization $z - z_A = \alpha (\varphi(z) - 1)(1 - \varphi_2(z))$. -/
theorem sub_halfPoleA_eq_mul {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (z : ℂ) :
    z - (halfPoleA α E Δ σ : ℂ) =
      (α : ℂ) * (halfPhi α E Δ σ z - 1) * (1 - halfPhiTwo α E Δ σ z) := by
  have hsum : (α : ℂ) * (halfPhi α E Δ σ z + halfPhiTwo α E Δ σ z) = halfOmega α E Δ σ z := by
    rw [halfPhi_add_halfPhiTwo hα, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hα)]
  have hprod := halfPhi_mul_halfPhiTwo hα E Δ σ z
  rw [← halfOmega_sub_eq_sub_halfPoleA, ← hsum, ← hprod]; ring

end Section5Lemmas

end Papers.arxiv_2508_19983
