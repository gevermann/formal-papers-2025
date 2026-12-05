module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Thin-Film Kinematic Boundary Condition Counterexample (`arXiv:2502.17205v2`)

Formal machine-checked counterexample for `main.tex:619, 737–738` (`eq: 2.4d`), proved under
standard Lean axioms; see `## Formalization Notes` in `Papers/arxiv_2502_17205/README.md`:

* `erratum_eq_2_4d_kinematic_upper`: printed free-surface kinematic BC omits $f$, yielding
  $g_t + Q_{2,x} \ne 0$ under depth integration.

## References

* Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a
  perfectly soluble anti-surfactant*, `arXiv:2502.17205v2`, DOI `10.1137/25m1736992`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

/-! ### Free-surface kinematic boundary condition (`main.tex:619, 737–738`, `eq: 2.4d`) -/

/-- Counterexample to `main.tex:619, 737–738` (`eq: 2.4d`): using the printed free-surface
kinematic BC $\partial_t g + u_2 \partial_x g = w_2$ on $\{z = f + g\}$ (omitting $f$) alongside
incompressibility (`eq: 2.3a`), no-slip/penetration and interface continuity
(`eq: 2.4a`–`eq: 2.4b`), and the interface kinematic BC (`eq: 2.4c`) yields
$\partial_t g + \partial_x Q_2 = -f_t - u_2(f+g) f_x$, explicitly $\frac{1}{2} \ne 0$ for smooth
positive profiles $f(x, t) = 1 + \frac{1}{2}x$, $g(x, t) = 1$, $u_1 = (1 - x)z$,
$w_1 = \frac{1}{2}z^2$, $u_2 = 1 + \frac{1}{2}x$, $w_2 = 1 - \frac{1}{2}z$ at $(x, t) = (0, 0)$. -/
theorem erratum_eq_2_4d_kinematic_upper :
    ∃ (f g : ℝ → ℝ → ℝ) (u1 w1 u2 w2 : ℝ → ℝ → ℝ → ℝ),
      let Q2 : ℝ → ℝ → ℝ := fun x t ↦ ∫ z in (f x t)..(f x t + g x t), u2 x t z
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ f p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ g p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ u1 p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ w1 p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ u2 p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ w2 p.1 p.2.1 p.2.2) ∧
      DifferentiableAt ℝ (fun y ↦ Q2 y 0) 0 ∧
      0 < f 0 0 ∧ 0 < g 0 0 ∧
      u1 0 0 0 = 0 ∧ w1 0 0 0 = 0 ∧
      (∀ z : ℝ, deriv (fun y ↦ u1 y 0 z) 0 + deriv (fun ζ ↦ w1 0 0 ζ) z = 0) ∧
      (∀ z : ℝ, deriv (fun y ↦ u2 y 0 z) 0 + deriv (fun ζ ↦ w2 0 0 ζ) z = 0) ∧
      u1 0 0 (f 0 0) = u2 0 0 (f 0 0) ∧ w1 0 0 (f 0 0) = w2 0 0 (f 0 0) ∧
      deriv (fun τ ↦ f 0 τ) 0 + u1 0 0 (f 0 0) * deriv (fun y ↦ f y 0) 0 = w1 0 0 (f 0 0) ∧
      deriv (fun τ ↦ g 0 τ) 0 + u2 0 0 (f 0 0 + g 0 0) * deriv (fun y ↦ g y 0) 0 =
        w2 0 0 (f 0 0 + g 0 0) ∧
      deriv (fun τ ↦ g 0 τ) 0 + deriv (fun y ↦ Q2 y 0) 0 ≠ 0 := by
  let f : ℝ → ℝ → ℝ := fun x _ ↦ 1 + (1 / 2 : ℝ) * x
  let g : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let u1 : ℝ → ℝ → ℝ → ℝ := fun x _ z ↦ (1 - x) * z
  let w1 : ℝ → ℝ → ℝ → ℝ := fun _ _ z ↦ (1 / 2 : ℝ) * z ^ 2
  let u2 : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ 1 + (1 / 2 : ℝ) * x
  let w2 : ℝ → ℝ → ℝ → ℝ := fun _ _ z ↦ 1 - (1 / 2 : ℝ) * z
  refine ⟨f, g, u1, w1, u2, w2, ?_⟩
  have hcf : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ f p.1 p.2) :=
    contDiff_const.add (contDiff_const.mul contDiff_fst)
  have hcg : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ g p.1 p.2) := contDiff_const
  have hcu1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ u1 p.1 p.2.1 p.2.2) :=
    (contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd)
  have hcw1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ w1 p.1 p.2.1 p.2.2) :=
    contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)
  have hcu2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ u2 p.1 p.2.1 p.2.2) :=
    contDiff_const.add (contDiff_const.mul contDiff_fst)
  have hcw2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ w2 p.1 p.2.1 p.2.2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  have hdu1 : ∀ z, HasDerivAt (fun y ↦ u1 y 0 z) (-z) 0 := fun z ↦ by
    simpa [u1] using (((hasDerivAt_const (0 : ℝ) 1).fun_sub (hasDerivAt_id 0)).mul_const z)
  have hdw1 : ∀ z, HasDerivAt (fun ζ ↦ w1 0 0 ζ) z z := fun z ↦ by
    simpa [w1] using (((hasDerivAt_id z).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by simp)
  have hdu2 : ∀ z, HasDerivAt (fun y ↦ u2 y 0 z) (1 / 2 : ℝ) 0 := fun z ↦ by
    simpa [u2] using ((hasDerivAt_const (0 : ℝ) 1).fun_add
      ((hasDerivAt_id 0).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hdw2 : ∀ z, HasDerivAt (fun ζ ↦ w2 0 0 ζ) (-(1 / 2 : ℝ)) z := fun z ↦ by
    simpa [w2] using ((hasDerivAt_const z 1).fun_sub
      ((hasDerivAt_id z).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hft : HasDerivAt (fun τ ↦ f 0 τ) 0 0 := hasDerivAt_const (0 : ℝ) _
  have hfx : HasDerivAt (fun y ↦ f y 0) (1 / 2 : ℝ) 0 := by
    simpa [f] using ((hasDerivAt_const (0 : ℝ) 1).fun_add
      ((hasDerivAt_id 0).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hgt : HasDerivAt (fun τ ↦ g 0 τ) 0 0 := hasDerivAt_const (0 : ℝ) _
  have hQ2_eq : (fun y ↦ ∫ z in (f y 0)..(f y 0 + g y 0), u2 y 0 z) =
      fun y ↦ 1 + (1 / 2 : ℝ) * y := by
    ext y
    simp only [u2, intervalIntegral.integral_const, smul_eq_mul, f, g]
    ring
  have hQ2x : HasDerivAt (fun y ↦ ∫ z in (f y 0)..(f y 0 + g y 0), u2 y 0 z) (1 / 2 : ℝ) 0 := by
    rw [hQ2_eq]
    simpa using ((hasDerivAt_const (0 : ℝ) 1).fun_add
      ((hasDerivAt_id 0).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  refine ⟨hcf, hcg, hcu1, hcw1, hcu2, hcw2, hQ2x.differentiableAt,
    by norm_num [f], by norm_num [g], by norm_num [u1], by norm_num [w1],
    fun z ↦ by rw [(hdu1 z).deriv, (hdw1 z).deriv]; ring,
    fun z ↦ by rw [(hdu2 z).deriv, (hdw2 z).deriv]; ring,
    by norm_num [u1, u2, f], by norm_num [w1, w2, f], ?_, ?_, ?_⟩
  · rw [hft.deriv, hfx.deriv]; norm_num [f, u1, w1]
  · rw [hgt.deriv]; norm_num [f, g, u2, w2]
  · rw [hgt.deriv, hQ2x.deriv]; norm_num

end Papers.arxiv_2502_17205
