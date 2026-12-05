module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhe Shu, Mingpei Lin, "Analysis of
   pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body problem",
   arXiv:2503.17838, https://arxiv.org/abs/2503.17838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17838.LegendreExpansion
public import Papers.arxiv_2503_17838.Homological
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Source Discrepancies and Counterexamples for `arXiv:2503.17838`

This module formalizes compiling counterexamples on genuine elliptic restricted three-body problem
(ERTBP) trajectories and Lindstedt-Poincaré series coefficients for the two algebraic/differential
equation discrepancies in Haozhe Shu and Mingpei Lin, *Analysis of pitchfork bifurcations and
symmetry breaking in the elliptic restricted three-body problem* (`arXiv:2503.17838`), together
with their exact mathematical repairs. All proofs hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17838.IsPrintedLocalERTBPSolution`: the centered system (`\label{ERTBP2}`,
  `main.tex:116–119`) with the printed third equation `z'' = (1 / \gamma_i^2) \partial \Omega /
  \partial z` omitting `+ z`.
* `Papers.arxiv_2503_17838.z_eq_zero_of_isPrintedLocalERTBPSolution`,
  `not_isPrintedLocalERTBPSolution_of_exists_z_ne_zero`, and
  `printed_expanded_z_rhs_discrepancy`: proof that no trajectory with non-zero vertical excursion
  `z(f) \neq 0` (in particular, no halo, quasi-halo, vertical Lyapunov, or axial orbit) can
  simultaneously satisfy `\label{ERTBP1}` (`main.tex:70`) and the printed `\label{ERTBP2}`
  (`main.tex:118`), and that the inherited `-c_2 z (-e)^i \cos^i f` term in `\label{ERTBP3}`
  (`main.tex:130`) disagrees with `(1 - c_2) z (-e)^i \cos^i f` (`main.tex:165`) whenever
  `e \neq 0`, `z \neq 0`, and `\cos f \neq 0`.
* `Papers.arxiv_2503_17838.case3HyperbolicTermCoeff`, `case3HyperbolicTermCoeff_eq`, and
  `case3_gamma_sign_counterexample`: exact Taylor-coefficient identity for `-\lambda^2 \partial^2 x
  / \partial \theta_3^2` in Appendix Case 3 (`main.tex:745–778`), proving that moving the known
  `(n - 1)`-th order convolution `\Gamma_{ijk-1m}` of `\lambda^2` to the right-hand side yields
  `-\Gamma_{ijk-1m}` rather than `+\Gamma_{ijk-1m}`.

## Source correspondence

* Centered `z`-equation omission (`main.tex:118`) and inherited `-c_2 z` series
  coefficient (`main.tex:130, 203, 268`, `(7.1)`, `(7.2)`):
  `IsPrintedLocalERTBPSolution`, `z_eq_zero_of_isPrintedLocalERTBPSolution`,
  `not_isPrintedLocalERTBPSolution_of_exists_z_ne_zero`, `printed_expanded_z_rhs_discrepancy`.
* Appendix Case 3 right-hand side sign of `\Gamma_{ijk-1m}` (`main.tex:745–778`):
  `case3HyperbolicTermCoeff`, `case3HyperbolicTermCoeff_eq`, `case3_gamma_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2503_17838

open Set

/-! ### Erratum 1: Omitted `+ z` in `\label{ERTBP2}` and `-c_2 z` in `\label{ERTBP3}` -/

/-- The centered governing equations as printed in `main.tex:116–119`, where
the third equation is printed as `z'' = (1 / \gamma_i^2) \partial \Omega / \partial z` without
`+ z`. -/
structure IsPrintedLocalERTBPSolution (idx : LibrationIndex) (μ e : ℝ) (x y z : ℝ → ℝ) : Prop
    extends IsLocalERTBPSolution idx μ e x y z where
  /-- Printed third equation omitting `+ z` on the left-hand side. -/
  printed_eq_z : ∀ f, deriv (deriv z) f =
    (1 / (librationDist idx μ) ^ 2) *
      deriv (fun w ↦ localPotential idx μ e (x f) (y f) w f) (z f)

/-- Any trajectory satisfying both the true transformed system `IsLocalERTBPSolution` (equivalent
to `\label{ERTBP1}` under `Z = \gamma_i z`) and the printed `IsPrintedLocalERTBPSolution`
(`main.tex:118`) is forced to have `z(f) = 0` for every true anomaly `f`. -/
theorem z_eq_zero_of_isPrintedLocalERTBPSolution {idx : LibrationIndex} {μ e : ℝ}
    {x y z : ℝ → ℝ} (h : IsPrintedLocalERTBPSolution idx μ e x y z) (f : ℝ) : z f = 0 := by
  have htrue := h.toIsLocalERTBPSolution.eq_z f
  have hprint := h.printed_eq_z f
  linarith

/-- Consequently, for any mass ratio `\mu \in (0, 1)`, collinear libration point `L_i`, and
eccentricity `e`, no genuine spatial trajectory `(X, Y, Z)` of `\label{ERTBP1}` with
non-zero out-of-plane coordinate (`\exists f, Z(f) \neq 0`, such as any halo, quasi-halo,
vertical Lyapunov, or axial orbit) can satisfy the printed centered system
`IsPrintedLocalERTBPSolution` (`main.tex:118`). -/
theorem not_isPrintedLocalERTBPSolution_of_exists_z_ne_zero (idx : LibrationIndex) {μ e : ℝ}
    (hμ : μ ∈ Ioo 0 1) {X Y Z : ℝ → ℝ}
    (hsol : IsERTBPSolution μ e X Y Z) (hz_ne : ∃ f, Z f ≠ 0) :
    let γ := librationDist idx μ
    let x := fun f ↦ match idx with
      | .L1 => -(X f - μ + 1 - γ) / γ
      | .L2 => -(X f - μ + 1 + γ) / γ
      | .L3 => (X f - μ - γ) / γ
    let y := fun f ↦ match idx with | .L1 | .L2 => -Y f / γ | .L3 => Y f / γ
    let z := fun f ↦ Z f / γ
    IsLocalERTBPSolution idx μ e x y z ∧ ¬ IsPrintedLocalERTBPSolution idx μ e x y z := by
  intro γ x y z
  have hγ : librationDist idx μ ≠ 0 := (librationDist_pos idx hμ).ne'
  have hX : X = fun f ↦ synodicX idx μ (x f) := by
    ext f
    cases idx <;>
      simp only [x, synodicX_L1, synodicX_L2, synodicX_L3, γ] <;>
      field_simp [hγ] <;> ring
  have hY : Y = fun f ↦ synodicY idx μ (y f) := by
    ext f
    cases idx <;>
      simp only [y, synodicY_L1, synodicY_L2, synodicY_L3, γ] <;>
      field_simp [hγ]
  have hZ : Z = fun f ↦ synodicZ idx μ (z f) := by
    ext f; simp only [z, synodicZ_apply, γ]; field_simp [hγ]
  have hloc : IsLocalERTBPSolution idx μ e x y z :=
    (isLocalERTBPSolution_iff idx hμ x y z).mpr (hX ▸ hY ▸ hZ ▸ hsol)
  refine ⟨hloc, fun hprint ↦ ?_⟩
  rcases hz_ne with ⟨f, hf⟩
  have hz0 : z f = 0 := z_eq_zero_of_isPrintedLocalERTBPSolution hprint f
  have hZf0 : Z f = 0 := (div_eq_zero_iff.mp hz0).resolve_right hγ
  exact hf hZf0

/-- In `main.tex:130`, `main.tex:203` (`(7.1)`), and `main.tex:268` (`(7.2)`),
the first right-hand side series of the `z`-equation is printed as
`\sum_{i \ge 1} [-c_2 z (-e)^i \cos^i f]` instead of
`\sum_{i \ge 1} [(1 - c_2) z (-e)^i \cos^i f]` (which is printed correctly in the linearized
system `\label{non-autonomous_linear_sol}` at `main.tex:165`). For every `|e| < 1`, the discrepancy
between the true and printed series equals `z \cdot (-e \cos f) / (1 + e \cos f)`, which is
non-zero whenever `e \neq 0`, `\cos f \neq 0`, and `z \neq 0`. -/
theorem printed_expanded_z_rhs_discrepancy {e : ℝ} (he : |e| < 1) (c2 z f : ℝ) :
    (∑' i : ℕ, (1 - c2) * z * (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) -
        (∑' i : ℕ, -c2 * z * (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) =
      z * (-e * Real.cos f / (1 + e * Real.cos f)) := by
  have hk := keplerFactor_sub_one_eq_tsum he f
  have h1 : (∑' i : ℕ, (1 - c2) * z * (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) =
      ((1 - c2) * z) * (∑' i : ℕ, (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun i ↦ by ring
  have h2 : (∑' i : ℕ, -c2 * z * (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) =
      (-c2 * z) * (∑' i : ℕ, (-e) ^ (i + 1) * (Real.cos f) ^ (i + 1)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun i ↦ by ring
  have hden : 1 + e * Real.cos f ≠ 0 := by
    have hle : |e * Real.cos f| ≤ |e| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg e) (Real.abs_cos_le_one f)
    have hgt : -1 < e * Real.cos f := (abs_lt.mp (lt_of_le_of_lt hle he)).1
    linarith
  rw [h1, h2, ← hk]
  field_simp [hden]
  ring

/-- Concrete non-vanishing instance of the `\label{ERTBP3}` `z`-series discrepancy at `f = 0` for
any `e \in (-1, 1)` with `e \neq 0` and any `z \neq 0`. -/
theorem printed_expanded_z_rhs_ne_at_zero {e : ℝ} (he : |e| < 1) (he0 : e ≠ 0) (c2 : ℝ)
    {z : ℝ} (hz0 : z ≠ 0) :
    (∑' i : ℕ, (1 - c2) * z * (-e) ^ (i + 1) * (Real.cos 0) ^ (i + 1)) ≠
      (∑' i : ℕ, -c2 * z * (-e) ^ (i + 1) * (Real.cos 0) ^ (i + 1)) := by
  intro h
  have hdiff := printed_expanded_z_rhs_discrepancy he c2 z 0
  rw [sub_eq_zero.mpr h, Real.cos_zero, mul_one, mul_one] at hdiff
  have h1e : 1 + e ≠ 0 := by linarith [(abs_lt.mp he).1]
  have hprod : z * (-e) = 0 := by
    have := congr_arg (· * (1 + e)) hdiff.symm
    simp only [zero_mul] at this
    rwa [mul_div_assoc', div_mul_cancel₀ _ h1e] at this
  rcases mul_eq_zero.mp hprod with hz | hne
  · exact hz0 hz
  · exact he0 (neg_eq_zero.mp hne)

/-! ### Erratum 2: Right-hand side sign of `\Gamma_{ijk-1m}` in Appendix Case 3 -/

/-- Exact coefficient of `s^2` in `+\lambda(s)^2` where `\lambda(s) = \lambda_0 + \lambda_1 s +
\lambda_2 s^2` arises from `-\lambda(s)^2 \partial^2 (\cos \theta_3) / \partial \theta_3^2 =
+\lambda(s)^2 \cos \theta_3` on the left-hand side of the Case-3 homological equations
(`main.tex:617, 726–778`). -/
def case3HyperbolicTermCoeff (lam0 lam1 lam2 : ℝ) : ℝ :=
  2 * lam0 * lam2 + lam1 ^ 2

theorem case3HyperbolicTermCoeff_def (lam0 lam1 lam2 : ℝ) :
    case3HyperbolicTermCoeff lam0 lam1 lam2 = 2 * lam0 * lam2 + lam1 ^ 2 := by rfl

/-- Polynomial expansion identity showing that `\lambda(s)^2` has `s^2`-coefficient
`2 \lambda_0 \lambda_2 + \Gamma`, where `\Gamma = \lambda_1^2` is the known `(n - 1)`-th order
convolution of `\lambda^2`. Moving `\Gamma` from the left-hand side to the right-hand side
therefore yields `-\Gamma` (`-\Gamma_{ijk-1m}`), opposite to `+\Gamma_{ijk-1m}` printed in
`main.tex:745–778`. -/
theorem case3HyperbolicTermCoeff_eq (lam0 lam1 lam2 s : ℝ) :
    (lam0 + lam1 * s + lam2 * s ^ 2) ^ 2 =
      lam0 ^ 2 + (2 * lam0 * lam1) * s + case3HyperbolicTermCoeff lam0 lam1 lam2 * s ^ 2 +
        (2 * lam1 * lam2) * s ^ 3 + lam2 ^ 2 * s ^ 4 := by
  rw [case3HyperbolicTermCoeff_def]
  ring

/-- Explicit order-3 counterexample (`\lambda_1 = 1`, so `\Gamma_{0020} = \lambda_1^2 = 1`)
showing that the known convolution `\Gamma_{0020}` moved to the right-hand side is `-1` rather
than `+1`. -/
theorem case3_gamma_sign_counterexample (lam0 lam2 : ℝ) :
    let Γ := (1 : ℝ) ^ 2
    case3HyperbolicTermCoeff lam0 1 lam2 - 2 * lam0 * lam2 = Γ ∧ -Γ ≠ Γ := by
  dsimp only [case3HyperbolicTermCoeff]
  norm_num

end Papers.arxiv_2503_17838
