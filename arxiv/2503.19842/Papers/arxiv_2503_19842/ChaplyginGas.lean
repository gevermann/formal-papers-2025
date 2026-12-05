module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred M. Grundland, Javier de Lucas,
   Bartosz M. Zawora, "Stability analysis of the $(1+1)$-dimensional Nambu-Goto action gas
   models", arXiv:2503.19842 (v1), https://arxiv.org/abs/2503.19842. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2503_19842.EnergyCasimir
public import Papers.arxiv_2503_19842.PoissonVariational

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stability Analysis of the $(1+1)$-Dimensional Chaplygin Gas Model

Formalization of Section 4 (lines 380–522) of Grundland, de Lucas, and Zawora,
*"Stability analysis of the $(1+1)$-dimensional Nambu-Goto action gas models"*
(`arXiv:2503.19842v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Lagrangian formulation (Subsection 4.1)**: `chaplyginLagrangianDensity`,
  `chaplyginLagrangian`, `IsChaplyginEulerLagrangeSol`, and `chaplygin_eliminated_eq`.
- **Hamiltonian formulation and Poisson structure (Subsections 4.2–4.3)**:
  `chaplyginHamiltonianDensity`, `chaplyginHamiltonian`, `chaplyginDeltaH_p`,
  `chaplyginDeltaH_rho`, `firstVariationAt_chaplyginHamiltonian`, `chaplyginHamVecField`,
  `hydroBracketPairing_chaplyginHam`, and `chaplyginHamVecField_eq_zero_of_leaf`.
- **Casimir invariants and equilibrium (Subsection 4.3)**: `chaplyginGenCasimir`,
  `chaplyginGenCasimirDelta_p`, `chaplyginGenCasimirDelta_rho`,
  `firstVariationAt_chaplyginGenCasimir`, `chaplyginGenCasimir_identity_one`,
  `chaplyginGenCasimir_identity_two`, `hydroBracketPairing_chaplyginGenCasimir_hamiltonian`,
  `chaplyginCasimir`, `chaplyginDeltaC_p`, `chaplyginDeltaC_rho`,
  `firstVariationAt_chaplyginCasimir`, `chaplyginEqP`, `chaplyginEqRho`, `chaplyginEqConfig`,
  and `chaplygin_critical_point_tangent`.
- **Second-order remainders, errata verification, and Lyapunov stability (Subsection 4.3)**:
  `chaplyginH_second_remainder_general`, `chaplyginH_second_remainder_leaf`,
  `chaplygin_erratum_p_div_rho_remainder`, `chaplygin_erratum_p_div_rho_not_critical`,
  `chaplyginC_second_remainder_pointwise`, `chaplyginC_second_remainder_leaf`, `chaplyginBilin`,
  `chaplyginQ2`, `chaplyginLeafSet`, `chaplyginQ2_pos_on_leaf`,
  `chaplyginC_two_sided_bounds_on_leaf`, `chaplygin_energyCasimir_two_sided_bounds_on_leaf`,
  `chaplyginStabilitySubmodule`, and `chaplygin_lyapunov_stability`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.19842v1`):

- Subsection 4.1 (lines 386–409): `chaplyginLagrangianDensity`, `chaplyginLagrangian`,
  `IsChaplyginEulerLagrangeSol`, and `chaplygin_eliminated_eq` (eqs. (4.1)–(4.2)).
- Subsection 4.2 (lines 413–429): `chaplyginHamiltonianDensity`, `chaplyginHamiltonian`, and
  `chaplyginHamVecField` (eq. (4.3)).
- Subsection 4.3 (lines 431–485): `firstVariationAt_chaplyginHamiltonian`,
  `hydroBracketPairing_chaplyginHam`, `chaplyginHamVecField_eq_zero_of_leaf`,
  `chaplyginGenCasimir`, `firstVariationAt_chaplyginGenCasimir`,
  `hydroBracketPairing_chaplyginGenCasimir_hamiltonian`, `chaplyginCasimir`,
  `firstVariationAt_chaplyginCasimir`, `chaplyginEqP`, `chaplyginEqRho`, and
  `chaplygin_critical_point_tangent` (eqs. (4.4)–(4.10)).
- Subsection 4.3 (lines 486–522): `chaplyginH_second_remainder_general`,
  `chaplyginH_second_remainder_leaf`, `chaplyginC_second_remainder_leaf`, `chaplyginQ2`,
  `chaplyginC_two_sided_bounds_on_leaf`, `chaplygin_energyCasimir_two_sided_bounds_on_leaf`, and
  `chaplygin_lyapunov_stability` (eqs. (4.11)–(4.12)).

## Formalization Notes

- In line 471 of `main.tex`, $H_C$ is printed with $f(p/\rho)$, whereas the Casimir family on
  line 463, the first variation on line 479, and the chosen Casimir $C = \int (\rho/p)\,dx$ on
  line 483 all use $f(\rho/p)$.
- In lines 498–502 of `main.tex`, the second-order expansion is computed for $\int (p/\rho)\,dx$
  rather than $C = \int (\rho/p)\,dx$, and line 502 omits a factor of $\rho_e$ in the denominator
  (printing $\frac{\sqrt{2\lambda}}{\rho_e \rho}(\frac{1}{\rho_e} + \frac{1}{\rho})$ instead of
  $\frac{\sqrt{2\lambda}}{\rho_e^2 \rho}(\frac{1}{\rho_e} + \frac{1}{\rho})$). Moreover,
  $\int (p/\rho)\,dx$ fails the critical-point equation at
  $(p_e, \rho_e) = (2^{1/3}, \sqrt{2\lambda}/2^{1/3})$ (`chaplygin_erratum_p_div_rho_not_critical`),
  whereas the actual Casimir $C = \int (\rho/p)\,dx$ of line 483 satisfies both the
  critical-point condition and the sharp two-sided quadratic bounds with $a_2 = \beta/\alpha$
  (`chaplyginC_two_sided_bounds_on_leaf`), yielding nonlinear Lyapunov stability.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2503_19842

/-! ### 4.1 Lagrangian Formulation of the $(1+1)$-Dimensional Chaplygin Gas Model -/

section LagrangianFormulation

/-- Lagrangian density
$\mathcal{L} = \theta \rho_t - \frac{1}{2}\rho \theta_x^2 - \frac{\lambda}{\rho}$
of the $(1+1)$-dimensional Chaplygin gas model. -/
noncomputable def chaplyginLagrangianDensity (lam theta _theta_t theta_x rho rho_t : ℝ) : ℝ :=
  theta * rho_t - rho * theta_x ^ 2 / 2 - lam / rho

/-- Definitional unfolding of `chaplyginLagrangianDensity`. -/
theorem chaplyginLagrangianDensity_def (lam theta theta_t theta_x rho rho_t : ℝ) :
    chaplyginLagrangianDensity lam theta theta_t theta_x rho rho_t =
      theta * rho_t - rho * theta_x ^ 2 / 2 - lam / rho := rfl

/-- Evaluation of `chaplyginLagrangianDensity`. -/
@[simp, grind =]
theorem chaplyginLagrangianDensity_apply (lam theta theta_t theta_x rho rho_t : ℝ) :
    chaplyginLagrangianDensity lam theta theta_t theta_x rho rho_t =
      theta * rho_t - rho * theta_x ^ 2 / 2 - lam / rho := rfl

/-- Spatial interval Lagrangian $L[\theta, \rho](t) = \int_a^b \mathcal{L}\,dx$ at time `t`. -/
noncomputable def chaplyginLagrangian (a b lam : ℝ) (theta rho : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in a..b, chaplyginLagrangianDensity lam (theta x t) (deriv (theta x) t)
    (deriv (fun y ↦ theta y t) x) (rho x t) (deriv (rho x) t)

/-- Definitional unfolding of `chaplyginLagrangian`. -/
theorem chaplyginLagrangian_def (a b lam : ℝ) (theta rho : ℝ → ℝ → ℝ) (t : ℝ) :
    chaplyginLagrangian a b lam theta rho t =
      ∫ x in a..b, chaplyginLagrangianDensity lam (theta x t) (deriv (theta x) t)
        (deriv (fun y ↦ theta y t) x) (rho x t) (deriv (rho x) t) := rfl

/-- Over a degenerate spatial interval `[a, a]`, `chaplyginLagrangian` vanishes. -/
@[simp, grind =]
theorem chaplyginLagrangian_same (a lam : ℝ) (theta rho : ℝ → ℝ → ℝ) (t : ℝ) :
    chaplyginLagrangian a a lam theta rho t = 0 := intervalIntegral.integral_same

/-- Classical solution predicate for the $(1+1)$-dimensional Chaplygin gas Euler–Lagrange
system with momentum $p = \partial_x \theta$, positive density $\rho > 0$, continuity equation
$\partial_t \rho = -\partial_x(p\rho)$, momentum equation
$\partial_t p = -\partial_x(p^2/2 - \lambda/\rho^2)$, and Bernoulli law
$\partial_t \theta + p^2/2 = \lambda/\rho^2$. -/
noncomputable def IsChaplyginEulerLagrangeSol (lam : ℝ) (theta rho : ℝ → ℝ → ℝ) : Prop :=
  let p : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ theta y t) x
  (∀ x t, 0 < rho x t) ∧
    (∀ x t, deriv (rho x) t = -deriv (fun y ↦ p y t * rho y t) x) ∧
    (∀ x t, deriv (p x) t = -deriv (fun y ↦ p y t ^ 2 / 2 - lam / rho y t ^ 2) x) ∧
    (∀ x t, deriv (theta x) t + p x t ^ 2 / 2 = lam / rho x t ^ 2)

/-- Definitional unfolding of `IsChaplyginEulerLagrangeSol`. -/
theorem isChaplyginEulerLagrangeSol_def (lam : ℝ) (theta rho : ℝ → ℝ → ℝ) :
    IsChaplyginEulerLagrangeSol lam theta rho =
      let p : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ theta y t) x
      ((∀ x t, 0 < rho x t) ∧
        (∀ x t, deriv (rho x) t = -deriv (fun y ↦ p y t * rho y t) x) ∧
        (∀ x t, deriv (p x) t = -deriv (fun y ↦ p y t ^ 2 / 2 - lam / rho y t ^ 2) x) ∧
        (∀ x t, deriv (theta x) t + p x t ^ 2 / 2 = lam / rho x t ^ 2)) := rfl

/-- Characterization of `IsChaplyginEulerLagrangeSol`. -/
@[simp, grind =]
theorem isChaplyginEulerLagrangeSol_iff (lam : ℝ) (theta rho : ℝ → ℝ → ℝ) :
    IsChaplyginEulerLagrangeSol lam theta rho ↔
      let p : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ theta y t) x
      (∀ x t, 0 < rho x t) ∧
        (∀ x t, deriv (rho x) t = -deriv (fun y ↦ p y t * rho y t) x) ∧
        (∀ x t, deriv (p x) t = -deriv (fun y ↦ p y t ^ 2 / 2 - lam / rho y t ^ 2) x) ∧
        (∀ x t, deriv (theta x) t + p x t ^ 2 / 2 = lam / rho x t ^ 2) := Iff.rfl

/-- Elimination of $\rho$ yields the $(1+1)$-dimensional Chaplygin equation (eq. (4.2)):
$\partial_t\bigl((\partial_t\theta + \tfrac{1}{2}p^2)^{-1/2}\bigr)
+ \partial_x\bigl(p\,(\partial_t\theta + \tfrac{1}{2}p^2)^{-1/2}\bigr) = 0$. -/
theorem chaplygin_eliminated_eq {lam : ℝ} {theta rho : ℝ → ℝ → ℝ}
    (hlam : 0 < lam) (hsol : IsChaplyginEulerLagrangeSol lam theta rho) (x t : ℝ) :
    let p : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ theta z s) y
    deriv (fun s ↦ 1 / Real.sqrt (deriv (theta x) s + p x s ^ 2 / 2)) t +
      deriv (fun y ↦ p y t / Real.sqrt (deriv (theta y) t + p y t ^ 2 / 2)) x = 0 := by
  rcases (isChaplyginEulerLagrangeSol_iff lam theta rho).mp hsol with ⟨hpos, hcont, _, hbern⟩
  have hsqrt : ∀ y s, Real.sqrt (deriv (theta y) s + deriv (fun z ↦ theta z s) y ^ 2 / 2) =
      Real.sqrt lam / rho y s := by
    intro y s
    rw [hbern y s, Real.sqrt_div hlam.le, Real.sqrt_sq (hpos y s).le]
  have ht_fun :
      (fun s ↦ 1 / Real.sqrt (deriv (theta x) s + deriv (fun z ↦ theta z s) x ^ 2 / 2)) =
      fun s ↦ (1 / Real.sqrt lam) * rho x s := by
    ext s; rw [hsqrt x s, one_div_div, one_div_mul_eq_div]
  have hx_fun : (fun y ↦ deriv (fun z ↦ theta z t) y /
      Real.sqrt (deriv (theta y) t + deriv (fun z ↦ theta z t) y ^ 2 / 2)) =
      fun y ↦ (1 / Real.sqrt lam) * (deriv (fun z ↦ theta z t) y * rho y t) := by
    ext y; rw [hsqrt y t, div_div_eq_mul_div, one_div_mul_eq_div]
  dsimp only
  rw [ht_fun, hx_fun, deriv_const_mul_field, deriv_const_mul_field, hcont x t]
  ring

end LagrangianFormulation

/-! ### 4.2 & 4.3 Hamiltonian Formulation, Poisson Structure, and Casimir Invariants -/

section HamiltonianAndCasimir

/-- Hamiltonian density $\mathcal{H}(p, \rho) = \frac{1}{2}\rho p^2 + \frac{\lambda}{\rho}$
of the $(1+1)$-dimensional Chaplygin gas model (eq. (4.3)). -/
noncomputable def chaplyginHamiltonianDensity (lam p rho : ℝ) : ℝ :=
  (1 / 2) * rho * p ^ 2 + lam / rho

/-- Definitional unfolding of `chaplyginHamiltonianDensity`. -/
theorem chaplyginHamiltonianDensity_def (lam p rho : ℝ) :
    chaplyginHamiltonianDensity lam p rho = (1 / 2) * rho * p ^ 2 + lam / rho := rfl

/-- Evaluation of `chaplyginHamiltonianDensity`. -/
@[simp, grind =]
theorem chaplyginHamiltonianDensity_apply (lam p rho : ℝ) :
    chaplyginHamiltonianDensity lam p rho = (1 / 2) * rho * p ^ 2 + lam / rho := rfl

/-- Hamiltonian functional
$H(p, \rho) = \int_a^b \left(\frac{1}{2}\rho p^2 + \frac{\lambda}{\rho}\right)\,dx$
on continuous field pairs `(p, ρ) : C(ℝ, ℝ) × C(ℝ, ℝ)`. -/
noncomputable def chaplyginHamiltonian (a b lam : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) : ℝ :=
  ∫ x in a..b, chaplyginHamiltonianDensity lam (u.1 x) (u.2 x)

/-- Definitional unfolding of `chaplyginHamiltonian`. -/
theorem chaplyginHamiltonian_def (a b lam : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    chaplyginHamiltonian a b lam u =
      ∫ x in a..b, chaplyginHamiltonianDensity lam (u.1 x) (u.2 x) := rfl

/-- Evaluation of `chaplyginHamiltonian`. -/
@[simp, grind =]
theorem chaplyginHamiltonian_apply (a b lam : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    chaplyginHamiltonian a b lam u =
      ∫ x in a..b, chaplyginHamiltonianDensity lam (u.1 x) (u.2 x) := rfl

/-- Over a degenerate interval `[a, a]`, `chaplyginHamiltonian` vanishes. -/
theorem chaplyginHamiltonian_same (a lam : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    chaplyginHamiltonian a a lam u = 0 := intervalIntegral.integral_same

/-- Variational derivative $\frac{\delta H}{\delta p}(x) = \rho(x)\,p(x)$. -/
def chaplyginDeltaH_p (p rho : ℝ → ℝ) (x : ℝ) : ℝ := rho x * p x

/-- Definitional unfolding of `chaplyginDeltaH_p`. -/
theorem chaplyginDeltaH_p_def (p rho : ℝ → ℝ) (x : ℝ) :
    chaplyginDeltaH_p p rho x = rho x * p x := rfl

/-- Evaluation of `chaplyginDeltaH_p`. -/
@[simp, grind =]
theorem chaplyginDeltaH_p_apply (p rho : ℝ → ℝ) (x : ℝ) :
    chaplyginDeltaH_p p rho x = rho x * p x := rfl

/-- Variational derivative
$\frac{\delta H}{\delta \rho}(x) = \frac{1}{2}p(x)^2 - \frac{\lambda}{\rho(x)^2}$. -/
noncomputable def chaplyginDeltaH_rho (lam : ℝ) (p rho : ℝ → ℝ) (x : ℝ) : ℝ :=
  p x ^ 2 / 2 - lam / rho x ^ 2

/-- Definitional unfolding of `chaplyginDeltaH_rho`. -/
theorem chaplyginDeltaH_rho_def (lam : ℝ) (p rho : ℝ → ℝ) (x : ℝ) :
    chaplyginDeltaH_rho lam p rho x = p x ^ 2 / 2 - lam / rho x ^ 2 := rfl

/-- Evaluation of `chaplyginDeltaH_rho`. -/
@[simp, grind =]
theorem chaplyginDeltaH_rho_apply (lam : ℝ) (p rho : ℝ → ℝ) (x : ℝ) :
    chaplyginDeltaH_rho lam p rho x = p x ^ 2 / 2 - lam / rho x ^ 2 := rfl

private noncomputable def clampToIcc (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (max a (min b x))

private theorem clampToIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    max a (min b x) ∈ Set.Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_left b x)⟩

private theorem clampToIcc_eq_of_mem {a b : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampToIcc a b g x = g x := by
  simp [clampToIcc, min_eq_right hx.2, max_eq_right hx.1]

private theorem continuous_clampToIcc (a b : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (clampToIcc a b g) :=
  hg.comp (continuous_const.max (continuous_const.min continuous_id))

private theorem firstVariationAt_interval_prod_on {a b : ℝ} (hab : a ≤ b)
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) {f : ℝ → ℝ → ℝ} {df : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : ∀ q ∈ S, HasFDerivAt (fun z : ℝ × ℝ ↦ f z.1 z.2) (df q) q)
    (hdf_cont : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ df w.1 w.2) (S ×ˢ univ))
    {u δu : C(ℝ, ℝ) × C(ℝ, ℝ)} (huS : ∀ x ∈ Set.Icc a b, (u.1 x, u.2 x) ∈ S) :
    firstVariationAt (fun w : C(ℝ, ℝ) × C(ℝ, ℝ) ↦ ∫ x in a..b, f (w.1 x) (w.2 x)) u δu =
      ∫ x in a..b, (deriv (fun s ↦ f s (u.2 x)) (u.1 x) * δu.1 x +
        deriv (fun r ↦ f (u.1 x) r) (u.2 x) * δu.2 x) := by
  let pc : ℝ → ℝ := clampToIcc a b u.1
  let ρc : ℝ → ℝ := clampToIcc a b u.2
  let δpc : ℝ → ℝ := clampToIcc a b δu.1
  let δρc : ℝ → ℝ := clampToIcc a b δu.2
  have hpc_cont : Continuous pc := continuous_clampToIcc a b u.1.continuous
  have hρc_cont : Continuous ρc := continuous_clampToIcc a b u.2.continuous
  have hδpc_cont : Continuous δpc := continuous_clampToIcc a b δu.1.continuous
  have hδρc_cont : Continuous δρc := continuous_clampToIcc a b δu.2.continuous
  let K₀ : Set (ℝ × ℝ) := (fun x ↦ (u.1 x, u.2 x)) '' Set.Icc a b
  have hK₀_comp : IsCompact K₀ :=
    isCompact_Icc.image (u.1.continuous.prodMk u.2.continuous)
  have hK₀_sub : K₀ ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact huS x hx
  obtain ⟨r, hr_pos, hr_sub⟩ := hK₀_comp.exists_thickening_subset_open hS hK₀_sub
  obtain ⟨Mδ, hMδ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((δu.1.continuous.prodMk δu.2.continuous).continuousOn)
  let δ : ℝ := r / (2 * (|Mδ| + 1))
  have hδ : 0 < δ := by positivity
  have hmem : ∀ x, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      (pc x + ε • δpc x, ρc x + ε • δρc x) ∈ S := by
    intro x ε hε
    have hxIcc : max a (min b x) ∈ Set.Icc a b := clampToIcc_mem hab x
    have hε_abs : |ε| < δ := by simpa [Real.dist_eq] using hε
    have hδ_le : ‖(δpc x, δρc x)‖ ≤ |Mδ| + 1 :=
      (hMδ _ hxIcc).trans ((le_abs_self Mδ).trans (le_add_of_nonneg_right zero_le_one))
    have hdist : dist (pc x + ε • δpc x, ρc x + ε • δρc x)
        (u.1 (max a (min b x)), u.2 (max a (min b x))) < r := by
      have hsub_eq : (pc x + ε • δpc x, ρc x + ε • δρc x) -
          (u.1 (max a (min b x)), u.2 (max a (min b x))) = ε • (δpc x, δρc x) := by
        ext <;> simp [pc, ρc, clampToIcc, smul_eq_mul]
      rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs]
      have h1 : |ε| * ‖(δpc x, δρc x)‖ ≤ δ * (|Mδ| + 1) :=
        mul_le_mul hε_abs.le hδ_le (norm_nonneg _) hδ.le
      have h2 : δ * (|Mδ| + 1) = r / 2 := by
        dsimp [δ]; field_simp [show |Mδ| + 1 ≠ 0 by positivity]
      linarith
    exact hr_sub (Metric.mem_thickening_iff.mpr
      ⟨_, ⟨max a (min b x), hxIcc, rfl⟩, hdist⟩)
  let K : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (fun p : ℝ × ℝ ↦ ((pc p.2 + p.1 * δpc p.2, ρc p.2 + p.1 * δρc p.2),
      (δpc p.2, δρc p.2))) '' (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ Set.Icc a b)
  have hK_comp : IsCompact K :=
    ((isCompact_closedBall (0 : ℝ) (δ / 2)).prod isCompact_Icc).image
      (((hpc_cont.comp continuous_snd).add (continuous_fst.mul (hδpc_cont.comp continuous_snd))
        |>.prodMk ((hρc_cont.comp continuous_snd).add
          (continuous_fst.mul (hδρc_cont.comp continuous_snd)))).prodMk
        ((hδpc_cont.comp continuous_snd).prodMk (hδρc_cont.comp continuous_snd)))
  have hK_sub : K ⊆ S ×ˢ univ := by
    rintro _ ⟨⟨ε, x⟩, ⟨hε, _⟩, rfl⟩
    exact ⟨hmem x ε (Metric.closedBall_subset_ball (half_lt_self hδ) hε), mem_univ _⟩
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn (hdf_cont.mono hK_sub)
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := by positivity
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hbound : ∀ x, ∀ ε ∈ Metric.ball (0 : ℝ) δ',
      ‖df (pc x + ε • δpc x, ρc x + ε • δρc x) (δpc x, δρc x)‖ ≤ |B| := by
    intro x ε hε
    let x' : ℝ := max a (min b x)
    have hx' : x' ∈ Set.Icc a b := clampToIcc_mem hab x
    have hmemK : ((pc x + ε * δpc x, ρc x + ε * δρc x), (δpc x, δρc x)) ∈ K := by
      refine ⟨(ε, x'), ⟨Metric.ball_subset_closedBall hε, hx'⟩, ?_⟩
      simp only [pc, ρc, δpc, δρc, clampToIcc_eq_of_mem hx']
      rfl
    exact (hB _ hmemK).trans (le_abs_self B)
  have hdf_x_cont : Continuous (fun x ↦ df (pc x, ρc x) (δpc x, δρc x)) :=
    hdf_cont.comp_continuous ((hpc_cont.prodMk hρc_cont).prodMk (hδpc_cont.prodMk hδρc_cont))
      fun x ↦ ⟨by simpa using hmem x 0 (Metric.mem_ball_self hδ), mem_univ _⟩
  have hf_cont : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) S :=
    fun q hq ↦ (hf q hq).continuousAt.continuousWithinAt
  have hint_cont : Continuous (fun x ↦ f (pc x) (ρc x)) :=
    hf_cont.comp_continuous (hpc_cont.prodMk hρc_cont)
      fun x ↦ by simpa using hmem x 0 (Metric.mem_ball_self hδ)
  have hline : (fun ε : ℝ ↦ ∫ x in a..b, f ((u + ε • δu).1 x) ((u + ε • δu).2 x)) =
      fun ε : ℝ ↦ localFunctional μ (fun z : ℝ × ℝ ↦ f z.1 z.2)
        ((fun x ↦ (pc x, ρc x)) + ε • (fun x ↦ (δpc x, δρc x))) := by
    ext ε
    rw [localFunctional_def, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hxIcc : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
    simp [pc, ρc, δpc, δρc, clampToIcc_eq_of_mem hxIcc]
  rw [firstVariationAt_def, hline, ← firstVariationAt_def,
    firstVariationAt_localFunctional_prod_on μ hS hf hpc_cont.aestronglyMeasurable
      hρc_cont.aestronglyMeasurable hδpc_cont.aestronglyMeasurable
      hδρc_cont.aestronglyMeasurable hdf_x_cont.aestronglyMeasurable hδ'
      (fun x ε hε ↦ hmem x ε (Metric.ball_subset_ball (half_le_self hδ.le) hε)) hbound
      hint_cont.integrableOn_Ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
    intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  have hxIcc : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
  simp [pc, ρc, δpc, δρc, clampToIcc_eq_of_mem hxIcc]

private theorem hasFDerivAt_chaplyginHamiltonianDensity (lam : ℝ) {q : ℝ × ℝ} (hq : 0 < q.2) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ chaplyginHamiltonianDensity lam z.1 z.2)
      ((q.2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q.1 ^ 2 / 2 - lam / q.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have hfst2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2)
      ((2 • q.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    HasFDerivAt.pow hfst 2
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * z.2 * z.1 ^ 2)
      (((1 / 2 : ℝ) * q.2) • ((2 • q.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (q.1 ^ 2) • ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (hsnd.const_mul (1 / 2 : ℝ)).mul hfst2
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ lam * z.2⁻¹)
      (lam • (-(q.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    have hd : lam • ((ContinuousLinearMap.toSpanSingleton ℝ (-(q.2 ^ 2)⁻¹)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        lam • (-(q.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      ext <;> simp
    rw [← hd]
    exact ((hasFDerivAt_inv (𝕜 := ℝ) hq.ne').comp q hsnd).const_mul lam
  have heq_fun : (fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * z.2 * z.1 ^ 2 + lam * z.2⁻¹) =
      fun z : ℝ × ℝ ↦ chaplyginHamiltonianDensity lam z.1 z.2 := by
    ext z; simp [chaplyginHamiltonianDensity_apply, div_eq_mul_inv]
  have hd_sum : (((1 / 2 : ℝ) * q.2) • ((2 • q.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (q.1 ^ 2) • ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
      lam • (-(q.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (q.2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q.1 ^ 2 / 2 - lam / q.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext <;> simp [div_eq_mul_inv] <;> ring
  rw [← heq_fun, ← hd_sum]
  exact h1.add h2

/-- Gateaux first variation of `chaplyginHamiltonian` at a strictly positive density configuration
on `[a, b]`, proved via `firstVariationAt_localFunctional_prod_on`. -/
theorem firstVariationAt_chaplyginHamiltonian {a b lam : ℝ} (hab : a ≤ b)
    {u δu : C(ℝ, ℝ) × C(ℝ, ℝ)} (hu_pos : ∀ x ∈ Set.Icc a b, 0 < u.2 x) :
    firstVariationAt (chaplyginHamiltonian a b lam) u δu =
      ∫ x in a..b, (chaplyginDeltaH_p u.1 u.2 x * δu.1 x +
        chaplyginDeltaH_rho lam u.1 u.2 x * δu.2 x) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_snd
  let df : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun q ↦
    (q.2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (q.1 ^ 2 / 2 - lam / q.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf : ∀ q ∈ S, HasFDerivAt (fun z : ℝ × ℝ ↦ chaplyginHamiltonianDensity lam z.1 z.2)
      (df q) q := fun _ hq ↦ hasFDerivAt_chaplyginHamiltonianDensity lam hq
  have hdf_cont : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ df w.1 w.2) (S ×ˢ univ) := by
    have hmap : ∀ w : (ℝ × ℝ) × (ℝ × ℝ), df w.1 w.2 =
        (w.1.2 * w.1.1) * w.2.1 + (w.1.1 ^ 2 / 2 - lam / w.1.2 ^ 2) * w.2.2 := by
      intro w; simp [df]
    have hc : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (w.1.2 * w.1.1) * w.2.1 + (w.1.1 ^ 2 / 2 - lam / w.1.2 ^ 2) * w.2.2) (S ×ˢ univ) :=
      (((continuous_snd.comp continuous_fst).mul (continuous_fst.comp continuous_fst)
        |>.mul (continuous_fst.comp continuous_snd)).continuousOn).add
        (((((continuous_fst.comp continuous_fst).pow 2).div_const 2).continuousOn.sub
          (continuous_const.continuousOn.div
            ((continuous_snd.comp continuous_fst).pow 2).continuousOn
            fun w (hw : w ∈ S ×ˢ univ) ↦ pow_ne_zero 2 hw.1.ne')).mul
          (continuous_snd.comp continuous_snd).continuousOn)
    exact hc.congr fun w _ ↦ hmap w
  have hfun : chaplyginHamiltonian a b lam =
      fun w : C(ℝ, ℝ) × C(ℝ, ℝ) ↦ ∫ x in a..b, chaplyginHamiltonianDensity lam (w.1 x) (w.2 x) :=
    rfl
  rw [hfun, firstVariationAt_interval_prod_on (f := chaplyginHamiltonianDensity lam)
    hab hS hf hdf_cont (fun x hx ↦ hu_pos x hx)]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hab] at hx
  have hxS : (u.1 x, u.2 x) ∈ S := hu_pos x hx
  have h1 : deriv (fun s ↦ chaplyginHamiltonianDensity lam s (u.2 x)) (u.1 x) =
      chaplyginDeltaH_p u.1 u.2 x := by
    have hd := hasFDerivAt_prod_real_apply (hf (u.1 x, u.2 x) hxS) 1 0
    simp only [mul_one, mul_zero, add_zero] at hd
    rw [← hd]; simp [df]
  have h2 : deriv (fun r ↦ chaplyginHamiltonianDensity lam (u.1 x) r) (u.2 x) =
      chaplyginDeltaH_rho lam u.1 u.2 x := by
    have hd := hasFDerivAt_prod_real_apply (hf (u.1 x, u.2 x) hxS) 0 1
    simp only [mul_zero, mul_one, zero_add] at hd
    rw [← hd]; simp [df]
  rw [h1, h2]

/-- Hamiltonian vector field
$X_H(p, \rho) = \left(-\partial_x\left(\frac{p^2}{2} - \frac{\lambda}{\rho^2}\right),
-\partial_x(p\rho)\right)$ of the $(1+1)$-dimensional Chaplygin gas model (eq. (4.6)). -/
noncomputable def chaplyginHamVecField (lam : ℝ) (p rho : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ -deriv (fun y ↦ p y ^ 2 / 2 - lam / rho y ^ 2) x,
   fun x ↦ -deriv (fun y ↦ p y * rho y) x)

/-- Definitional unfolding of `chaplyginHamVecField`. -/
theorem chaplyginHamVecField_def (lam : ℝ) (p rho : ℝ → ℝ) :
    chaplyginHamVecField lam p rho =
      (fun x ↦ -deriv (fun y ↦ p y ^ 2 / 2 - lam / rho y ^ 2) x,
       fun x ↦ -deriv (fun y ↦ p y * rho y) x) := rfl

/-- Evaluation of `chaplyginHamVecField`. -/
@[simp, grind =]
theorem chaplyginHamVecField_apply (lam : ℝ) (p rho : ℝ → ℝ) :
    chaplyginHamVecField lam p rho =
      (fun x ↦ -deriv (fun y ↦ p y ^ 2 / 2 - lam / rho y ^ 2) x,
       fun x ↦ -deriv (fun y ↦ p y * rho y) x) := rfl

/-- Pairing any functional with variational derivatives `(α, β)` against `chaplyginHamiltonian`
via `hydroBracketPairing` reproduces the Hamiltonian evolution equations (eqs. (4.3)–(4.5)). -/
theorem hydroBracketPairing_chaplyginHam {a b lam : ℝ} {α β p rho : ℝ → ℝ} :
    hydroBracketPairing a b α β (chaplyginDeltaH_p p rho) (chaplyginDeltaH_rho lam p rho) =
      ∫ x in a..b, (α x * (chaplyginHamVecField lam p rho).1 x +
        β x * (chaplyginHamVecField lam p rho).2 x) := by
  simp only [hydroBracketPairing_def, chaplyginHamVecField_apply]
  have h1 : deriv (chaplyginDeltaH_p p rho) = deriv (fun y ↦ p y * rho y) := by
    congr 1; ext y; simp [chaplyginDeltaH_p_apply, mul_comm]
  have h2 : deriv (chaplyginDeltaH_rho lam p rho) =
      deriv (fun y ↦ p y ^ 2 / 2 - lam / rho y ^ 2) := rfl
  rw [h1, h2, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-- Every configuration `(p, ρ)` satisfying $p(x)\rho(x) = \sqrt{2\lambda}$ with $\lambda > 0$
and $\rho(x) \ne 0$ is an equilibrium point of `chaplyginHamVecField` (line 459). -/
theorem chaplyginHamVecField_eq_zero_of_leaf {lam : ℝ} {p rho : ℝ → ℝ}
    (hlam : 0 < lam) (hrho : ∀ x, rho x ≠ 0) (hleaf : ∀ x, p x * rho x = Real.sqrt (2 * lam)) :
    chaplyginHamVecField lam p rho = 0 := by
  have hpr : (fun y ↦ p y * rho y) = fun _ ↦ Real.sqrt (2 * lam) := funext hleaf
  have hber : (fun y ↦ p y ^ 2 / 2 - lam / rho y ^ 2) = 0 := by
    ext y
    have hp : p y = Real.sqrt (2 * lam) / rho y := eq_div_of_mul_eq (hrho y) (hleaf y)
    rw [Pi.zero_apply, hp, div_pow, Real.sq_sqrt (by positivity), sub_eq_zero]
    ring
  ext x <;> simp [chaplyginHamVecField_apply, hpr, hber]

/-- General Casimir functional candidate $C_f(p, \rho) = \int_a^b f(\rho(x)/p(x))\,dx$
on continuous field pairs `(p, ρ) : C(ℝ, ℝ) × C(ℝ, ℝ)` (eq. (4.7)). -/
noncomputable def chaplyginGenCasimir (a b : ℝ) (f : ℝ → ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) : ℝ :=
  ∫ x in a..b, f (u.2 x / u.1 x)

/-- Definitional unfolding of `chaplyginGenCasimir`. -/
theorem chaplyginGenCasimir_def (a b : ℝ) (f : ℝ → ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    chaplyginGenCasimir a b f u = ∫ x in a..b, f (u.2 x / u.1 x) := rfl

/-- Evaluation of `chaplyginGenCasimir`. -/
@[simp, grind =]
theorem chaplyginGenCasimir_apply (a b : ℝ) (f : ℝ → ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    chaplyginGenCasimir a b f u = ∫ x in a..b, f (u.2 x / u.1 x) := rfl

/-- Variational derivative
$\frac{\delta C_f}{\delta p}(x) = -\frac{\rho(x)}{p(x)^2} f'(\rho(x)/p(x))$. -/
noncomputable def chaplyginGenCasimirDelta_p (f : ℝ → ℝ) (p rho : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(rho x / p x ^ 2) * deriv f (rho x / p x)

/-- Definitional unfolding of `chaplyginGenCasimirDelta_p`. -/
theorem chaplyginGenCasimirDelta_p_def (f : ℝ → ℝ) (p rho : ℝ → ℝ) (x : ℝ) :
    chaplyginGenCasimirDelta_p f p rho x = -(rho x / p x ^ 2) * deriv f (rho x / p x) := rfl

/-- Evaluation of `chaplyginGenCasimirDelta_p`. -/
@[simp, grind =]
theorem chaplyginGenCasimirDelta_p_apply (f : ℝ → ℝ) (p rho : ℝ → ℝ) (x : ℝ) :
    chaplyginGenCasimirDelta_p f p rho x = -(rho x / p x ^ 2) * deriv f (rho x / p x) := rfl

/-- Variational derivative
$\frac{\delta C_f}{\delta \rho}(x) = \frac{1}{p(x)} f'(\rho(x)/p(x))$. -/
noncomputable def chaplyginGenCasimirDelta_rho (f : ℝ → ℝ) (p rho : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / p x) * deriv f (rho x / p x)

/-- Definitional unfolding of `chaplyginGenCasimirDelta_rho`. -/
theorem chaplyginGenCasimirDelta_rho_def (f : ℝ → ℝ) (p rho : ℝ → ℝ) (x : ℝ) :
    chaplyginGenCasimirDelta_rho f p rho x = (1 / p x) * deriv f (rho x / p x) := rfl

/-- Evaluation of `chaplyginGenCasimirDelta_rho`. -/
@[simp, grind =]
theorem chaplyginGenCasimirDelta_rho_apply (f : ℝ → ℝ) (p rho : ℝ → ℝ) (x : ℝ) :
    chaplyginGenCasimirDelta_rho f p rho x = (1 / p x) * deriv f (rho x / p x) := rfl

private theorem hasFDerivAt_div_prod {q : ℝ × ℝ} (hq : q.1 ≠ 0) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 / z.1)
      ((-q.2 / q.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have hmul := hsnd.mul ((hasFDerivAt_inv (𝕜 := ℝ) hq).comp q hfst)
  have heq : (fun z : ℝ × ℝ ↦ z.2 * z.1⁻¹) = fun z : ℝ × ℝ ↦ z.2 / z.1 := by
    ext z; simp [div_eq_mul_inv]
  have hd_mul : q.2 • ((ContinuousLinearMap.toSpanSingleton ℝ (-(q.1 ^ 2)⁻¹)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) + q.1⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ =
      (-q.2 / q.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [div_eq_mul_inv]
    ring
  rw [← heq, ← hd_mul]
  exact hmul

/-- Gateaux first variation of `chaplyginGenCasimir` for `C¹` functions `f` at a strictly
positive momentum configuration on `[a, b]`. -/
theorem firstVariationAt_chaplyginGenCasimir {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) {u δu : C(ℝ, ℝ) × C(ℝ, ℝ)}
    (hu_pos : ∀ x ∈ Set.Icc a b, 0 < u.1 x) :
    firstVariationAt (chaplyginGenCasimir a b f) u δu =
      ∫ x in a..b, (chaplyginGenCasimirDelta_p f u.1 u.2 x * δu.1 x +
        chaplyginGenCasimirDelta_rho f u.1 u.2 x * δu.2 x) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_fst
  let df : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun q ↦
    deriv f (q.2 / q.1) • ((-q.2 / q.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hf : ∀ q ∈ S, HasFDerivAt (fun z : ℝ × ℝ ↦ f (z.2 / z.1)) (df q) q := by
    intro q hq
    have h1d : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv f (q.2 / q.1))) (q.2 / q.1) :=
      (hf_c1.differentiable one_ne_zero (q.2 / q.1)).hasDerivAt.hasFDerivAt
    have hd_comp : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (q.2 / q.1))).comp
        ((-q.2 / q.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) = df q := by
      ext <;> simp [df] <;> ring
    rw [← hd_comp]
    exact h1d.comp q (hasFDerivAt_div_prod hq.ne')
  have hdf_cont : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ df w.1 w.2) (S ×ˢ univ) := by
    have hdiv : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 / q.1) S :=
      continuous_snd.continuousOn.div continuous_fst.continuousOn fun _ hq ↦ hq.ne'
    have hderiv : ContinuousOn (fun q : ℝ × ℝ ↦ deriv f (q.2 / q.1)) S :=
      (hf_c1.continuous_deriv le_rfl).comp_continuousOn hdiv
    have hc1 : ContinuousOn (fun q : ℝ × ℝ ↦ -q.2 / q.1 ^ 2) S :=
      continuous_snd.neg.continuousOn.div (continuous_fst.pow 2).continuousOn fun _ hq ↦
        pow_ne_zero 2 hq.ne'
    have hc2 : ContinuousOn (fun q : ℝ × ℝ ↦ 1 / q.1) S :=
      continuous_const.continuousOn.div continuous_fst.continuousOn fun _ hq ↦ hq.ne'
    have hmap : ∀ w : (ℝ × ℝ) × (ℝ × ℝ), df w.1 w.2 =
        deriv f (w.1.2 / w.1.1) * ((-w.1.2 / w.1.1 ^ 2) * w.2.1 + (1 / w.1.1) * w.2.2) := by
      intro w; simp [df]; ring
    have hc : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        deriv f (w.1.2 / w.1.1) * ((-w.1.2 / w.1.1 ^ 2) * w.2.1 + (1 / w.1.1) * w.2.2))
        (S ×ˢ univ) :=
      (hderiv.comp continuousOn_fst fun w (hw : w ∈ S ×ˢ univ) ↦ hw.1).mul
        (((hc1.comp continuousOn_fst fun w (hw : w ∈ S ×ˢ univ) ↦ hw.1).mul
            (continuous_fst.comp continuous_snd).continuousOn).add
          ((hc2.comp continuousOn_fst fun w (hw : w ∈ S ×ˢ univ) ↦ hw.1).mul
            (continuous_snd.comp continuous_snd).continuousOn))
    exact hc.congr fun w _ ↦ hmap w
  have hfun : chaplyginGenCasimir a b f =
      fun w : C(ℝ, ℝ) × C(ℝ, ℝ) ↦ ∫ x in a..b, f (w.2 x / w.1 x) := rfl
  rw [hfun, firstVariationAt_interval_prod_on (f := fun p r ↦ f (r / p))
    hab hS hf hdf_cont (fun x hx ↦ hu_pos x hx)]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hab] at hx
  have hxS : (u.1 x, u.2 x) ∈ S := hu_pos x hx
  have h1 : deriv (fun s ↦ f (u.2 x / s)) (u.1 x) = chaplyginGenCasimirDelta_p f u.1 u.2 x := by
    have hd := hasFDerivAt_prod_real_apply (f := fun p r ↦ f (r / p)) (hf (u.1 x, u.2 x) hxS) 1 0
    simp only [mul_one, mul_zero, add_zero] at hd
    rw [← hd]
    simp [df, chaplyginGenCasimirDelta_p_apply]; ring
  have h2 : deriv (fun r ↦ f (r / u.1 x)) (u.2 x) = chaplyginGenCasimirDelta_rho f u.1 u.2 x := by
    have hd := hasFDerivAt_prod_real_apply (f := fun p r ↦ f (r / p)) (hf (u.1 x, u.2 x) hxS) 0 1
    simp only [mul_zero, mul_one, zero_add] at hd
    rw [← hd]
    simp [df, chaplyginGenCasimirDelta_rho_apply]; ring
  rw [h1, h2]

/-- First algebraic Casimir identity (line 467):
$p(x)\frac{\delta C_f}{\delta p}(x) + \rho(x)\frac{\delta C_f}{\delta \rho}(x) = 0$. -/
theorem chaplyginGenCasimir_identity_one (f : ℝ → ℝ) {p rho : ℝ → ℝ} {x : ℝ} (hp : p x ≠ 0) :
    p x * chaplyginGenCasimirDelta_p f p rho x +
      rho x * chaplyginGenCasimirDelta_rho f p rho x = 0 := by
  simp only [chaplyginGenCasimirDelta_p_apply, chaplyginGenCasimirDelta_rho_apply]
  field_simp [hp]
  ring

/-- Second algebraic Casimir identity on the leaf $p\rho = \sqrt{2\lambda}$ (line 467):
$\frac{2\lambda}{\rho(x)^3}\frac{\delta C_f}{\delta p}(x) + p(x)\frac{\delta C_f}{\delta \rho}(x)
= \left(1 - \frac{2\lambda}{\rho(x)^2 p(x)^2}\right) f'(\rho(x)/p(x)) = 0$. -/
theorem chaplyginGenCasimir_identity_two {lam : ℝ} (f : ℝ → ℝ) {p rho : ℝ → ℝ} {x : ℝ}
    (hlam : 0 < lam) (hp : p x ≠ 0) (hrho : rho x ≠ 0) (hleaf : p x * rho x = Real.sqrt (2 * lam)) :
    (2 * lam / rho x ^ 3) * chaplyginGenCasimirDelta_p f p rho x +
      p x * chaplyginGenCasimirDelta_rho f p rho x = 0 := by
  simp only [chaplyginGenCasimirDelta_p_apply, chaplyginGenCasimirDelta_rho_apply]
  have hsq : (p x * rho x) ^ 2 = 2 * lam := by
    rw [hleaf, Real.sq_sqrt (by positivity)]
  have h2lam : 2 * lam = p x ^ 2 * rho x ^ 2 := by
    linarith [show (p x * rho x) ^ 2 = p x ^ 2 * rho x ^ 2 by ring]
  rw [h2lam]
  field_simp [hp, hrho]
  ring

/-- On the invariant leaf $p\rho = \sqrt{2\lambda}$, every functional $C_f = \int_a^b f(\rho/p)\,dx$
has vanishing `hydroBracketPairing` against `chaplyginHamiltonian` (line 467). -/
theorem hydroBracketPairing_chaplyginGenCasimir_hamiltonian {a b lam : ℝ} (f : ℝ → ℝ)
    {p rho : ℝ → ℝ} (hlam : 0 < lam) (hrho : ∀ x, rho x ≠ 0)
    (hleaf : ∀ x, p x * rho x = Real.sqrt (2 * lam)) :
    hydroBracketPairing a b (chaplyginGenCasimirDelta_p f p rho)
      (chaplyginGenCasimirDelta_rho f p rho)
      (chaplyginDeltaH_p p rho) (chaplyginDeltaH_rho lam p rho) = 0 := by
  rw [hydroBracketPairing_chaplyginHam, chaplyginHamVecField_eq_zero_of_leaf hlam hrho hleaf]
  simp

/-- Chosen Casimir functional $C(p, \rho) = \int_a^b \frac{\rho(x)}{p(x)}\,dx$ (eq. (4.9)). -/
noncomputable def chaplyginCasimir (a b : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) : ℝ :=
  ∫ x in a..b, u.2 x / u.1 x

/-- Definitional unfolding of `chaplyginCasimir`. -/
theorem chaplyginCasimir_def (a b : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    chaplyginCasimir a b u = ∫ x in a..b, u.2 x / u.1 x := rfl

/-- Evaluation of `chaplyginCasimir`. -/
@[simp, grind =]
theorem chaplyginCasimir_apply (a b : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    chaplyginCasimir a b u = ∫ x in a..b, u.2 x / u.1 x := rfl

/-- Over a degenerate interval `[a, a]`, `chaplyginCasimir` vanishes. -/
theorem chaplyginCasimir_same (a : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    chaplyginCasimir a a u = 0 := intervalIntegral.integral_same

/-- Variational derivative $\frac{\delta C}{\delta p}(x) = -\frac{\rho(x)}{p(x)^2}$. -/
noncomputable def chaplyginDeltaC_p (p rho : ℝ → ℝ) (x : ℝ) : ℝ := -(rho x / p x ^ 2)

/-- Definitional unfolding of `chaplyginDeltaC_p`. -/
theorem chaplyginDeltaC_p_def (p rho : ℝ → ℝ) (x : ℝ) :
    chaplyginDeltaC_p p rho x = -(rho x / p x ^ 2) := rfl

/-- Evaluation of `chaplyginDeltaC_p`. -/
@[simp, grind =]
theorem chaplyginDeltaC_p_apply (p rho : ℝ → ℝ) (x : ℝ) :
    chaplyginDeltaC_p p rho x = -(rho x / p x ^ 2) := rfl

/-- Variational derivative $\frac{\delta C}{\delta \rho}(x) = \frac{1}{p(x)}$. -/
noncomputable def chaplyginDeltaC_rho (p : ℝ → ℝ) (x : ℝ) : ℝ := 1 / p x

/-- Definitional unfolding of `chaplyginDeltaC_rho`. -/
theorem chaplyginDeltaC_rho_def (p : ℝ → ℝ) (x : ℝ) :
    chaplyginDeltaC_rho p x = 1 / p x := rfl

/-- Evaluation of `chaplyginDeltaC_rho`. -/
@[simp, grind =]
theorem chaplyginDeltaC_rho_apply (p : ℝ → ℝ) (x : ℝ) :
    chaplyginDeltaC_rho p x = 1 / p x := rfl

/-- Gateaux first variation of `chaplyginCasimir` at a strictly positive momentum configuration
on `[a, b]`. -/
theorem firstVariationAt_chaplyginCasimir {a b : ℝ} (hab : a ≤ b)
    {u δu : C(ℝ, ℝ) × C(ℝ, ℝ)} (hu_pos : ∀ x ∈ Set.Icc a b, 0 < u.1 x) :
    firstVariationAt (chaplyginCasimir a b) u δu =
      ∫ x in a..b, (chaplyginDeltaC_p u.1 u.2 x * δu.1 x +
        chaplyginDeltaC_rho u.1 x * δu.2 x) := by
  have hcas : chaplyginCasimir a b = chaplyginGenCasimir a b id := rfl
  rw [hcas, firstVariationAt_chaplyginGenCasimir hab contDiff_id hu_pos]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp [chaplyginGenCasimirDelta_p_apply, chaplyginGenCasimirDelta_rho_apply]

/-- Equilibrium momentum $p_e = 2^{1/3}$ (eq. (4.10)). -/
noncomputable def chaplyginEqP : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `chaplyginEqP`. -/
theorem chaplyginEqP_def : chaplyginEqP = (2 : ℝ) ^ ((1 : ℝ) / 3) := rfl

/-- Positivity of `chaplyginEqP`. -/
theorem chaplyginEqP_pos : 0 < chaplyginEqP := Real.rpow_pos_of_pos zero_lt_two _

/-- Non-vanishing of `chaplyginEqP`. -/
theorem chaplyginEqP_ne_zero : chaplyginEqP ≠ 0 := chaplyginEqP_pos.ne'

/-- Cube identity $p_e^3 = 2$. -/
theorem chaplyginEqP_pow_three : chaplyginEqP ^ 3 = 2 := by
  rw [chaplyginEqP_def, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  norm_num

/-- Equilibrium density $\rho_e = \sqrt{2\lambda}/2^{1/3}$ (eq. (4.10)). -/
noncomputable def chaplyginEqRho (lam : ℝ) : ℝ := Real.sqrt (2 * lam) / chaplyginEqP

/-- Definitional unfolding of `chaplyginEqRho`. -/
theorem chaplyginEqRho_def (lam : ℝ) :
    chaplyginEqRho lam = Real.sqrt (2 * lam) / chaplyginEqP := rfl

/-- Positivity of `chaplyginEqRho lam` when `0 < lam`. -/
theorem chaplyginEqRho_pos {lam : ℝ} (hlam : 0 < lam) : 0 < chaplyginEqRho lam :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) chaplyginEqP_pos

/-- Non-vanishing of `chaplyginEqRho lam` when `0 < lam`. -/
theorem chaplyginEqRho_ne_zero {lam : ℝ} (hlam : 0 < lam) : chaplyginEqRho lam ≠ 0 :=
  (chaplyginEqRho_pos hlam).ne'

/-- Leaf relation $p_e \rho_e = \sqrt{2\lambda}$. -/
theorem chaplyginEqP_mul_chaplyginEqRho (lam : ℝ) :
    chaplyginEqP * chaplyginEqRho lam = Real.sqrt (2 * lam) :=
  mul_div_cancel₀ _ chaplyginEqP_ne_zero

/-- Constant equilibrium configuration `(chaplyginEqP, chaplyginEqRho lam)` in
`C(ℝ, ℝ) × C(ℝ, ℝ)`. -/
noncomputable def chaplyginEqConfig (lam : ℝ) : C(ℝ, ℝ) × C(ℝ, ℝ) :=
  (ContinuousMap.const ℝ chaplyginEqP, ContinuousMap.const ℝ (chaplyginEqRho lam))

/-- Definitional unfolding of `chaplyginEqConfig`. -/
theorem chaplyginEqConfig_def (lam : ℝ) :
    chaplyginEqConfig lam =
      (ContinuousMap.const ℝ chaplyginEqP, ContinuousMap.const ℝ (chaplyginEqRho lam)) := rfl

/-- Constrained critical-point condition $\delta(H + C)(u_e)(\delta p, \delta\rho) = 0$
along variations tangent to the leaf $p\rho = \sqrt{2\lambda}$, i.e.
$p_e\,\delta\rho(x) + \rho_e\,\delta p(x) = 0$ (eq. (4.8)). -/
theorem chaplygin_critical_point_tangent {a b lam : ℝ} {δp δρ : ℝ → ℝ}
    (hlam : 0 < lam)
    (htan : ∀ x ∈ Set.uIcc a b, chaplyginEqP * δρ x + chaplyginEqRho lam * δp x = 0) :
    ∫ x in a..b,
      ((chaplyginDeltaH_p (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) x +
          chaplyginDeltaC_p (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) x) * δp x +
        (chaplyginDeltaH_rho lam (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) x +
          chaplyginDeltaC_rho (fun _ ↦ chaplyginEqP) x) * δρ x) = 0 := by
  have hpe : chaplyginEqP ≠ 0 := chaplyginEqP_ne_zero
  have hρe : chaplyginEqRho lam ≠ 0 := chaplyginEqRho_ne_zero hlam
  have hpr : chaplyginEqP * chaplyginEqRho lam = Real.sqrt (2 * lam) :=
    chaplyginEqP_mul_chaplyginEqRho lam
  have hp3 : chaplyginEqP ^ 3 = 2 := chaplyginEqP_pow_three
  have h2lam : 2 * lam = chaplyginEqP ^ 2 * chaplyginEqRho lam ^ 2 := by
    have hsq : (chaplyginEqP * chaplyginEqRho lam) ^ 2 = 2 * lam := by
      rw [hpr, Real.sq_sqrt (by positivity)]
    linarith [show (chaplyginEqP * chaplyginEqRho lam) ^ 2 =
      chaplyginEqP ^ 2 * chaplyginEqRho lam ^ 2 by ring]
  have hbern : chaplyginEqP ^ 2 / 2 - lam / chaplyginEqRho lam ^ 2 = 0 := by
    field_simp [hρe]
    linarith
  rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
  have htanx := htan x (Set.uIoc_subset_uIcc hx)
  simp only [chaplyginDeltaH_p_apply, chaplyginDeltaC_p_apply, chaplyginDeltaH_rho_apply,
    chaplyginDeltaC_rho_apply, hbern, zero_add]
  have hcoeff : chaplyginEqRho lam * chaplyginEqP + -(chaplyginEqRho lam / chaplyginEqP ^ 2) =
      (1 / chaplyginEqP ^ 2) * chaplyginEqRho lam := by
    field_simp [hpe]
    nlinarith [hp3]
  rw [hcoeff]
  have hlin : (1 / chaplyginEqP ^ 2) * chaplyginEqRho lam * δp x + (1 / chaplyginEqP) * δρ x =
      (1 / chaplyginEqP ^ 2) * (chaplyginEqP * δρ x + chaplyginEqRho lam * δp x) := by
    field_simp [hpe]; ring
  rw [hlin, htanx, mul_zero]

end HamiltonianAndCasimir

/-! ### 4.3 Second-Order Remainders, Errata Verification, and Lyapunov Stability -/

section SecondOrderAndStability

/-- General algebraic second-order remainder identity for `chaplyginHamiltonianDensity`
(eq. (4.11)). -/
theorem chaplyginH_second_remainder_general {lam pe ρe Δp Δρ : ℝ}
    (hρe : ρe ≠ 0) (hρ : Δρ + ρe ≠ 0) :
    chaplyginHamiltonianDensity lam (Δp + pe) (Δρ + ρe) -
      chaplyginHamiltonianDensity lam pe ρe -
      (chaplyginDeltaH_p (fun _ ↦ pe) (fun _ ↦ ρe) 0 * Δp +
        chaplyginDeltaH_rho lam (fun _ ↦ pe) (fun _ ↦ ρe) 0 * Δρ) =
      (1 / 2) * (Δp ^ 2 * (Δρ + ρe) + 2 * pe * Δp * Δρ) +
        lam * (Δρ ^ 2 / (ρe ^ 2 * (Δρ + ρe))) := by
  simp only [chaplyginHamiltonianDensity_apply, chaplyginDeltaH_p_apply, chaplyginDeltaH_rho_apply]
  field_simp [hρe, hρ]
  ring

/-- Pointwise vanishing of the second-order remainder of `chaplyginHamiltonianDensity` on the
leaf $p\rho = \sqrt{2\lambda}$ at $(p_e, \rho_e)$ (eq. (4.12)). -/
theorem chaplyginH_second_remainder_leaf_pointwise {lam p ρ : ℝ}
    (hlam : 0 < lam) (hρ : ρ ≠ 0) (hleaf : p * ρ = Real.sqrt (2 * lam)) :
    chaplyginHamiltonianDensity lam p ρ -
      chaplyginHamiltonianDensity lam chaplyginEqP (chaplyginEqRho lam) -
      (chaplyginDeltaH_p (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) 0 *
          (p - chaplyginEqP) +
        chaplyginDeltaH_rho lam (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) 0 *
          (ρ - chaplyginEqRho lam)) = 0 := by
  have hpe : chaplyginEqP ≠ 0 := chaplyginEqP_ne_zero
  have hsq : Real.sqrt (2 * lam) ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  have hsq3 : Real.sqrt (2 * lam) ^ 3 = 2 * lam * Real.sqrt (2 * lam) := by
    calc Real.sqrt (2 * lam) ^ 3 = Real.sqrt (2 * lam) ^ 2 * Real.sqrt (2 * lam) := by ring
      _ = 2 * lam * Real.sqrt (2 * lam) := by rw [hsq]
  have hp : p = Real.sqrt (2 * lam) / ρ := eq_div_of_mul_eq hρ hleaf
  simp only [chaplyginHamiltonianDensity_apply, chaplyginDeltaH_p_apply, chaplyginDeltaH_rho_apply]
  rw [hp, chaplyginEqRho_def]
  field_simp [hρ, hpe]
  rw [hsq3, hsq]
  ring

/-- Integral second-order remainder of `chaplyginHamiltonian` vanishes identically along the
leaf $p\rho = \sqrt{2\lambda}$. -/
theorem chaplyginH_second_remainder_leaf {a b lam : ℝ} {u : C(ℝ, ℝ) × C(ℝ, ℝ)}
    (hlam : 0 < lam)
    (hleaf : ∀ x ∈ Set.uIcc a b, u.2 x ≠ 0 ∧ u.1 x * u.2 x = Real.sqrt (2 * lam)) :
    chaplyginHamiltonian a b lam u - chaplyginHamiltonian a b lam (chaplyginEqConfig lam) -
      ∫ x in a..b,
        (chaplyginDeltaH_p (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) x *
            (u.1 x - chaplyginEqP) +
          chaplyginDeltaH_rho lam (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) x *
            (u.2 x - chaplyginEqRho lam)) = 0 := by
  have hint_u : IntervalIntegrable
      (fun x ↦ chaplyginHamiltonianDensity lam (u.1 x) (u.2 x)) volume a b := by
    have hcont : ContinuousOn (fun x ↦ chaplyginHamiltonianDensity lam (u.1 x) (u.2 x))
        (Set.uIcc a b) :=
      ((continuous_const.mul u.2.continuous).mul (u.1.continuous.pow 2)).continuousOn.add
        (continuous_const.continuousOn.div u.2.continuous.continuousOn fun x hx ↦ (hleaf x hx).1)
    exact hcont.intervalIntegrable
  have hint_e : IntervalIntegrable
      (fun _ ↦ chaplyginHamiltonianDensity lam chaplyginEqP (chaplyginEqRho lam)) volume a b :=
    intervalIntegrable_const
  have hint_lin : IntervalIntegrable (fun x ↦
      chaplyginDeltaH_p (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) x *
          (u.1 x - chaplyginEqP) +
        chaplyginDeltaH_rho lam (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) x *
          (u.2 x - chaplyginEqRho lam)) volume a b :=
    ((continuous_const.mul (u.1.continuous.sub continuous_const)).add
      (continuous_const.mul (u.2.continuous.sub continuous_const))).intervalIntegrable a b
  simp only [chaplyginHamiltonian_apply, chaplyginEqConfig_def, ContinuousMap.const_apply]
  rw [← intervalIntegral.integral_sub hint_u hint_e,
    ← intervalIntegral.integral_sub (hint_u.sub hint_e) hint_lin,
    ← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
  rcases hleaf x (Set.uIoc_subset_uIcc hx) with ⟨hρx, hleafx⟩
  exact chaplyginH_second_remainder_leaf_pointwise hlam hρx hleafx

/-- Erratum 2 (part 1, `main.tex` lines 498–502): exact second-order remainder of `p / ρ` along
the leaf $p\rho = \sqrt{2\lambda}$ carries the denominator $\rho_e^2 \rho$ rather than
$\rho_e \rho$. -/
theorem chaplygin_erratum_p_div_rho_remainder {lam p ρ : ℝ}
    (hlam : 0 < lam) (hρ : ρ ≠ 0) (hleaf : p * ρ = Real.sqrt (2 * lam)) :
    let pe := chaplyginEqP
    let ρe := chaplyginEqRho lam
    let Δp := p - pe
    let Δρ := ρ - ρe
    (Δp + pe) / (Δρ + ρe) - pe / ρe - (Δp / ρe - (pe / ρe ^ 2) * Δρ) =
      (Real.sqrt (2 * lam) / (ρe ^ 2 * ρ)) * (1 / ρe + 1 / ρ) * Δρ ^ 2 := by
  have hpe : chaplyginEqP ≠ 0 := chaplyginEqP_ne_zero
  have hρe : chaplyginEqRho lam ≠ 0 := chaplyginEqRho_ne_zero hlam
  have hpr : chaplyginEqP * chaplyginEqRho lam = Real.sqrt (2 * lam) :=
    chaplyginEqP_mul_chaplyginEqRho lam
  have hp : p = (chaplyginEqP * chaplyginEqRho lam) / ρ := by
    rw [hpr]; exact eq_div_of_mul_eq hρ hleaf
  dsimp only
  rw [hp, ← hpr]
  field_simp [hpe, hρe, hρ]
  ring

/-- Erratum 2 (part 2, `main.tex` lines 498–502): at $\lambda = 1/2$, the functional
$\int (p/\rho)\,dx$ fails the critical-point equation at
$(p_e, \rho_e) = (2^{1/3}, \sqrt{2\lambda}/2^{1/3})$ along the tangent direction
$(\delta p, \delta\rho) = (-p_e, \rho_e)$. -/
theorem chaplygin_erratum_p_div_rho_not_critical :
    let pe := chaplyginEqP
    let ρe := chaplyginEqRho (1 / 2)
    pe * ρe + ρe * (-pe) = 0 ∧
      (chaplyginDeltaH_p (fun _ ↦ pe) (fun _ ↦ ρe) 0 + 1 / ρe) * (-pe) +
        (chaplyginDeltaH_rho (1 / 2) (fun _ ↦ pe) (fun _ ↦ ρe) 0 - pe / ρe ^ 2) * ρe ≠ 0 := by
  have hlam : (0 : ℝ) < 1 / 2 := by norm_num
  have hpe_pos : 0 < chaplyginEqP := chaplyginEqP_pos
  have hp3 : chaplyginEqP ^ 3 = 2 := chaplyginEqP_pow_three
  have hp4 : chaplyginEqP ^ 4 = 2 * chaplyginEqP := by
    calc chaplyginEqP ^ 4 = chaplyginEqP ^ 3 * chaplyginEqP := by ring
      _ = 2 * chaplyginEqP := by rw [hp3]
  have hpr : chaplyginEqP * chaplyginEqRho (1 / 2) = 1 := by
    rw [chaplyginEqP_mul_chaplyginEqRho]; norm_num
  have hρe_eq : chaplyginEqRho (1 / 2) = 1 / chaplyginEqP :=
    eq_div_of_mul_eq hpe_pos.ne' (by rwa [mul_comm])
  refine ⟨by ring, ?_⟩
  simp only [chaplyginDeltaH_p_apply, chaplyginDeltaH_rho_apply, hρe_eq]
  have hval : (1 / chaplyginEqP * chaplyginEqP + 1 / (1 / chaplyginEqP)) * -chaplyginEqP +
      (chaplyginEqP ^ 2 / 2 - 1 / 2 / (1 / chaplyginEqP) ^ 2 -
        chaplyginEqP / (1 / chaplyginEqP) ^ 2) * (1 / chaplyginEqP) =
      -chaplyginEqP - 2 * chaplyginEqP ^ 2 := by
    field_simp [hpe_pos.ne']
    nlinarith [hp3, hp4]
  rw [hval]
  have : 0 < chaplyginEqP + 2 * chaplyginEqP ^ 2 := by positivity
  linarith

/-- Pointwise second-order remainder identity for the chosen Casimir density $\rho / p$
on the leaf $p\rho = \sqrt{2\lambda}$:
$\frac{\rho}{p} - \frac{\rho_e}{p_e}
- \left(-\frac{\rho_e}{p_e^2}\Delta p + \frac{1}{p_e}\Delta\rho\right)
= \frac{1}{p_e}\left(\frac{1}{\rho_e} + \frac{1}{\rho}\right)\Delta\rho^2$. -/
theorem chaplyginC_second_remainder_pointwise {lam p ρ : ℝ}
    (hlam : 0 < lam) (hρ : ρ ≠ 0) (hleaf : p * ρ = Real.sqrt (2 * lam)) :
    ρ / p - chaplyginEqRho lam / chaplyginEqP -
      (chaplyginDeltaC_p (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) 0 *
          (p - chaplyginEqP) +
        chaplyginDeltaC_rho (fun _ ↦ chaplyginEqP) 0 * (ρ - chaplyginEqRho lam)) =
      (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / ρ) * (ρ - chaplyginEqRho lam) ^ 2 := by
  have hpe : chaplyginEqP ≠ 0 := chaplyginEqP_ne_zero
  have hρe : chaplyginEqRho lam ≠ 0 := chaplyginEqRho_ne_zero hlam
  have hpr : chaplyginEqP * chaplyginEqRho lam = Real.sqrt (2 * lam) :=
    chaplyginEqP_mul_chaplyginEqRho lam
  have hp : p = (chaplyginEqP * chaplyginEqRho lam) / ρ := by
    rw [hpr]; exact eq_div_of_mul_eq hρ hleaf
  simp only [chaplyginDeltaC_p_apply, chaplyginDeltaC_rho_apply, hp]
  field_simp [hpe, hρe, hρ]
  ring

/-- Integral second-order remainder identity for `chaplyginCasimir` on the leaf
$p\rho = \sqrt{2\lambda}$. -/
theorem chaplyginC_second_remainder_leaf {a b lam : ℝ} {u : C(ℝ, ℝ) × C(ℝ, ℝ)}
    (hlam : 0 < lam)
    (hleaf : ∀ x ∈ Set.uIcc a b, u.1 x ≠ 0 ∧ u.2 x ≠ 0 ∧ u.1 x * u.2 x = Real.sqrt (2 * lam)) :
    chaplyginCasimir a b u - chaplyginCasimir a b (chaplyginEqConfig lam) -
      ∫ x in a..b,
        (chaplyginDeltaC_p (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) x *
            (u.1 x - chaplyginEqP) +
          chaplyginDeltaC_rho (fun _ ↦ chaplyginEqP) x * (u.2 x - chaplyginEqRho lam)) =
      ∫ x in a..b, (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / u.2 x) *
        (u.2 x - chaplyginEqRho lam) ^ 2 := by
  have hint_u : IntervalIntegrable (fun x ↦ u.2 x / u.1 x) volume a b :=
    (u.2.continuous.continuousOn.div u.1.continuous.continuousOn
      fun x hx ↦ (hleaf x hx).1).intervalIntegrable
  have hint_e : IntervalIntegrable (fun _ ↦ chaplyginEqRho lam / chaplyginEqP) volume a b :=
    intervalIntegrable_const
  have hint_lin : IntervalIntegrable (fun x ↦
      chaplyginDeltaC_p (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) x *
          (u.1 x - chaplyginEqP) +
        chaplyginDeltaC_rho (fun _ ↦ chaplyginEqP) x * (u.2 x - chaplyginEqRho lam)) volume a b :=
    ((continuous_const.mul (u.1.continuous.sub continuous_const)).add
      (continuous_const.mul (u.2.continuous.sub continuous_const))).intervalIntegrable a b
  simp only [chaplyginCasimir_apply, chaplyginEqConfig_def, ContinuousMap.const_apply]
  rw [← intervalIntegral.integral_sub hint_u hint_e,
    ← intervalIntegral.integral_sub (hint_u.sub hint_e) hint_lin]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
  rcases hleaf x (Set.uIoc_subset_uIcc hx) with ⟨_, hρx, hleafx⟩
  exact chaplyginC_second_remainder_pointwise hlam hρx hleafx

/-- Symmetric bilinear form on `C(ℝ, ℝ) × C(ℝ, ℝ)` inducing the quadratic stability norm
$Q_2(\Delta p, \Delta\rho)
= \int_a^b \frac{1}{p_e}\left(\frac{1}{\rho_e} + \frac{1}{\beta}\right)\Delta\rho(x)^2\,dx$
(eq. (4.13)). -/
noncomputable def chaplyginBilin (a b lam beta : ℝ) :
    LinearMap.BilinForm ℝ (C(ℝ, ℝ) × C(ℝ, ℝ)) where
  toFun u :=
    { toFun := fun v ↦ ∫ x in a..b,
        (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) * (u.2 x * v.2 x)
      map_add' := fun v₁ v₂ ↦ by
        have h1 : IntervalIntegrable (fun x ↦
            (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) * (u.2 x * v₁.2 x))
            volume a b :=
          ((by continuity : Continuous fun x ↦
            (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) *
              (u.2 x * v₁.2 x))).intervalIntegrable a b
        have h2 : IntervalIntegrable (fun x ↦
            (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) * (u.2 x * v₂.2 x))
            volume a b :=
          ((by continuity : Continuous fun x ↦
            (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) *
              (u.2 x * v₂.2 x))).intervalIntegrable a b
        rw [← intervalIntegral.integral_add h1 h2]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp only [Prod.snd_add, ContinuousMap.add_apply]; ring
      map_smul' := fun r v ↦ by
        rw [RingHom.id_apply, smul_eq_mul,
          ← intervalIntegral.integral_const_mul r
            (fun x ↦ (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) * (u.2 x * v.2 x))]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp only [Prod.smul_snd, ContinuousMap.smul_apply, smul_eq_mul]; ring }
  map_add' u₁ u₂ := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have h1 : IntervalIntegrable (fun x ↦
        (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) * (u₁.2 x * v.2 x))
        volume a b :=
      ((by continuity : Continuous fun x ↦
        (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) *
          (u₁.2 x * v.2 x))).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun x ↦
        (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) * (u₂.2 x * v.2 x))
        volume a b :=
      ((by continuity : Continuous fun x ↦
        (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) *
          (u₂.2 x * v.2 x))).intervalIntegrable a b
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Prod.snd_add, ContinuousMap.add_apply]; ring
  map_smul' r u := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul r
      (fun x ↦ (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) * (u.2 x * v.2 x))]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Prod.smul_snd, ContinuousMap.smul_apply, smul_eq_mul]; ring

/-- Positive-definite quadratic form
$Q_2(\Delta p, \Delta\rho)
= \int_a^b \frac{1}{p_e}\left(\frac{1}{\rho_e} + \frac{1}{\beta}\right)\Delta\rho(x)^2\,dx$
measuring the weighted $L^2([a, b])$ norm of $\Delta\rho$ on the leaf $p\rho = \sqrt{2\lambda}$. -/
noncomputable def chaplyginQ2 (a b lam beta : ℝ) : QuadraticForm ℝ (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
  (chaplyginBilin a b lam beta).toQuadraticMap

/-- Evaluation of `chaplyginQ2`. -/
@[simp, grind =]
theorem chaplyginQ2_apply (a b lam beta : ℝ) (v : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    chaplyginQ2 a b lam beta v =
      ∫ x in a..b, (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) * (v.2 x) ^ 2 := by
  simp only [chaplyginQ2, LinearMap.BilinMap.toQuadraticMap_apply, chaplyginBilin,
    LinearMap.coe_mk, AddHom.coe_mk, sq]

/-- Non-negativity of `chaplyginQ2` when `a ≤ b`, `0 < lam`, and `0 < beta`. -/
theorem chaplyginQ2_nonneg {a b lam beta : ℝ} (hab : a ≤ b) (hlam : 0 < lam) (hbeta : 0 < beta)
    (v : C(ℝ, ℝ) × C(ℝ, ℝ)) : 0 ≤ chaplyginQ2 a b lam beta v := by
  rw [chaplyginQ2_apply]
  have hc : 0 < (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) := by
    have := chaplyginEqP_pos
    have := chaplyginEqRho_pos hlam
    positivity
  exact intervalIntegral.integral_nonneg hab fun x _ ↦ mul_nonneg hc.le (sq_nonneg _)

/-- Vanishing characterization of `chaplyginQ2` on `[a, b]` when `a < b`. -/
theorem chaplyginQ2_eq_zero_iff {a b lam beta : ℝ} (hab : a < b) (hlam : 0 < lam)
    (hbeta : 0 < beta) (v : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    chaplyginQ2 a b lam beta v = 0 ↔ ∀ x ∈ Set.Icc a b, v.2 x = 0 := by
  have hc : 0 < (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) := by
    have := chaplyginEqP_pos
    have := chaplyginEqRho_pos hlam
    positivity
  constructor
  · intro hzero
    rw [chaplyginQ2_apply] at hzero
    have hint : IntervalIntegrable
        (fun x ↦ (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) * (v.2 x) ^ 2)
        volume a b :=
      ((by continuity : Continuous fun x ↦
        (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / beta) * (v.2 x) ^ 2)).intervalIntegrable
        a b
    have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hc.le (sq_nonneg _)) hint).mp hzero
    have hsub : Set.Ioo a b ⊆ Set.Ioc a b ∪ Set.Ioc b a := fun x hx ↦
      Or.inl (Set.Ioo_subset_Ioc_self hx)
    have heq_oo := Measure.eqOn_Ioo_of_ae_eq volume
      (ae_restrict_of_ae_restrict_of_subset hsub hae)
      (continuous_const.mul (v.2.continuous.pow 2)).continuousOn continuousOn_const
    have hzero_oo : Set.EqOn v.2 0 (Set.Ioo a b) := by
      intro x hx
      have h0 := heq_oo hx
      simp only [Pi.zero_apply, mul_eq_zero, hc.ne', false_or, sq_eq_zero_iff] at h0
      exact h0
    have hzero_cl := hzero_oo.closure v.2.continuous continuous_const
    rw [closure_Ioo hab.ne] at hzero_cl
    exact fun x hx ↦ hzero_cl hx
  · intro hzero
    rw [chaplyginQ2_apply, ← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hxIcc : x ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab.le] at hx
      exact Set.Ioc_subset_Icc_self hx
    simp [hzero x hxIcc]

/-- Invariant leaf subset
$S = \{(p, \rho) \mid \forall x \in [a, b],\;
p(x)\rho(x) = \sqrt{2\lambda} \wedge \alpha \le \rho(x) \le \beta\}$. -/
noncomputable def chaplyginLeafSet (a b lam α β : ℝ) : Set (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
  {u | ∀ x ∈ Set.Icc a b, u.1 x * u.2 x = Real.sqrt (2 * lam) ∧ α ≤ u.2 x ∧ u.2 x ≤ β}

/-- Definitional unfolding of `chaplyginLeafSet`. -/
theorem chaplyginLeafSet_def (a b lam α β : ℝ) :
    chaplyginLeafSet a b lam α β =
      {u | ∀ x ∈ Set.Icc a b, u.1 x * u.2 x = Real.sqrt (2 * lam) ∧ α ≤ u.2 x ∧ u.2 x ≤ β} :=
  rfl

/-- Membership characterization for `chaplyginLeafSet`. -/
@[simp, grind =]
theorem mem_chaplyginLeafSet_iff {a b lam α β : ℝ} {u : C(ℝ, ℝ) × C(ℝ, ℝ)} :
    u ∈ chaplyginLeafSet a b lam α β ↔
      ∀ x ∈ Set.Icc a b, u.1 x * u.2 x = Real.sqrt (2 * lam) ∧ α ≤ u.2 x ∧ u.2 x ≤ β :=
  Iff.rfl

/-- The equilibrium `chaplyginEqConfig lam` lies in `chaplyginLeafSet a b lam α β` whenever
`α ≤ chaplyginEqRho lam ≤ β`. -/
theorem chaplyginEqConfig_mem_chaplyginLeafSet {a b lam α β : ℝ}
    (hα : α ≤ chaplyginEqRho lam) (hβ : chaplyginEqRho lam ≤ β) :
    chaplyginEqConfig lam ∈ chaplyginLeafSet a b lam α β := fun _ _ ↦
  ⟨chaplyginEqP_mul_chaplyginEqRho lam, hα, hβ⟩

/-- Strict positivity of `chaplyginQ2` on distinct leaf configurations on `[a, b]`: if
`u₁, u₂ ∈ chaplyginLeafSet a b lam α β` differ at some `x ∈ [a, b]`, then
`0 < chaplyginQ2 a b lam β (u₁ - u₂)`. -/
theorem chaplyginQ2_pos_on_leaf {a b lam α β : ℝ} (hab : a < b) (hlam : 0 < lam)
    (hα : 0 < α) (hαβ : α ≤ β) {u₁ u₂ : C(ℝ, ℝ) × C(ℝ, ℝ)}
    (hu₁ : u₁ ∈ chaplyginLeafSet a b lam α β) (hu₂ : u₂ ∈ chaplyginLeafSet a b lam α β)
    (hne : ∃ x ∈ Set.Icc a b, u₁.1 x ≠ u₂.1 x ∨ u₁.2 x ≠ u₂.2 x) :
    0 < chaplyginQ2 a b lam β (u₁ - u₂) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  refine lt_of_le_of_ne (chaplyginQ2_nonneg hab.le hlam hβ _) fun hzero ↦ ?_
  have hρ_eq := (chaplyginQ2_eq_zero_iff hab hlam hβ _).mp hzero.symm
  rcases hne with ⟨x, hx, hne_x⟩
  have hρx : u₁.2 x = u₂.2 x := sub_eq_zero.mp (hρ_eq x hx)
  rcases hne_x with hpx | hρx'
  · have hρ_pos : 0 < u₁.2 x := lt_of_lt_of_le hα (hu₁ x hx).2.1
    have hprod : u₁.1 x * u₁.2 x = u₂.1 x * u₁.2 x := by
      rw [(hu₁ x hx).1, hρx, (hu₂ x hx).1]
    exact hpx (mul_right_cancel₀ hρ_pos.ne' hprod)
  · exact hρx' hρx

private theorem chaplyginLeafSet_uIcc_props {a b lam α β : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hα : 0 < α) {u : C(ℝ, ℝ) × C(ℝ, ℝ)} (hu : u ∈ chaplyginLeafSet a b lam α β) :
    ∀ x ∈ Set.uIcc a b, u.1 x ≠ 0 ∧ u.2 x ≠ 0 ∧ u.1 x * u.2 x = Real.sqrt (2 * lam) := by
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  rcases hu x hx with ⟨hleafx, hαx, _⟩
  have hρ_pos : 0 < u.2 x := lt_of_lt_of_le hα hαx
  have hp_ne : u.1 x ≠ 0 := by
    intro hp0; rw [hp0, zero_mul] at hleafx
    have : 0 < Real.sqrt (2 * lam) := Real.sqrt_pos.mpr (by positivity)
    linarith
  exact ⟨hp_ne, hρ_pos.ne', hleafx⟩

private theorem chaplygin_weighted_sq_integral_bounds {a b lam α β c₁ c₂ k : ℝ}
    (hab : a ≤ b) (hα : 0 < α) (hk : 0 < k)
    {u : C(ℝ, ℝ) × C(ℝ, ℝ)} (hu : u ∈ chaplyginLeafSet a b lam α β)
    (hc₁_le : c₁ ≤ 1 / chaplyginEqRho lam + k / β)
    (hc₂_ge : 1 / chaplyginEqRho lam + k / α ≤ c₂) :
    ∫ x in a..b, (1 / chaplyginEqP) * c₁ * ((u - chaplyginEqConfig lam).2 x) ^ 2 ≤
        ∫ x in a..b, (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + k / u.2 x) *
          (u.2 x - chaplyginEqRho lam) ^ 2 ∧
      ∫ x in a..b, (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + k / u.2 x) *
          (u.2 x - chaplyginEqRho lam) ^ 2 ≤
        ∫ x in a..b, (1 / chaplyginEqP) * c₂ * ((u - chaplyginEqConfig lam).2 x) ^ 2 := by
  have hpe_pos : 0 < chaplyginEqP := chaplyginEqP_pos
  have hint_lo : IntervalIntegrable
      (fun x ↦ (1 / chaplyginEqP) * c₁ * ((u - chaplyginEqConfig lam).2 x) ^ 2) volume a b :=
    ((by continuity : Continuous fun x ↦
      (1 / chaplyginEqP) * c₁ * ((u - chaplyginEqConfig lam).2 x) ^ 2)).intervalIntegrable a b
  have hint_hi : IntervalIntegrable
      (fun x ↦ (1 / chaplyginEqP) * c₂ * ((u - chaplyginEqConfig lam).2 x) ^ 2) volume a b :=
    ((by continuity : Continuous fun x ↦
      (1 / chaplyginEqP) * c₂ * ((u - chaplyginEqConfig lam).2 x) ^ 2)).intervalIntegrable a b
  have hint_mid : IntervalIntegrable (fun x ↦
      (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + k / u.2 x) *
        (u.2 x - chaplyginEqRho lam) ^ 2) volume a b := by
    have hcont : ContinuousOn (fun x ↦ (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + k / u.2 x) *
        (u.2 x - chaplyginEqRho lam) ^ 2) (Set.Icc a b) :=
      ((continuous_const.continuousOn.mul (continuous_const.continuousOn.add
        (continuous_const.continuousOn.div u.2.continuous.continuousOn fun x hx ↦
          (lt_of_lt_of_le hα (hu x hx).2.1).ne'))).mul
          ((u.2.continuous.sub continuous_const).pow 2).continuousOn)
    exact hcont.intervalIntegrable_of_Icc hab
  refine ⟨intervalIntegral.integral_mono_on (μ := volume) hab hint_lo hint_mid fun x hx ↦ ?_,
    intervalIntegral.integral_mono_on (μ := volume) hab hint_mid hint_hi fun x hx ↦ ?_⟩
  · rcases hu x hx with ⟨_, hαx, hβx⟩
    have hρ_pos : 0 < u.2 x := lt_of_lt_of_le hα hαx
    have hinv : k / β ≤ k / u.2 x := div_le_div_of_nonneg_left hk.le hρ_pos hβx
    have heq : (u - chaplyginEqConfig lam).2 x = u.2 x - chaplyginEqRho lam := rfl
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc₁_le.trans (add_le_add_right hinv _)) (by positivity))
      (sq_nonneg _)
  · rcases hu x hx with ⟨_, hαx, _⟩
    have hinv : k / u.2 x ≤ k / α := div_le_div_of_nonneg_left hk.le hα hαx
    have heq : (u - chaplyginEqConfig lam).2 x = u.2 x - chaplyginEqRho lam := rfl
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((add_le_add_right hinv _).trans hc₂_ge) (by positivity))
      (sq_nonneg _)

/-- Two-sided quadratic bounds on the second-order remainder of `chaplyginCasimir` on
`chaplyginLeafSet a b lam α β` with upper constant `a₂ = β / α` (line 519–521). -/
theorem chaplyginC_two_sided_bounds_on_leaf {a b lam α β : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hα : 0 < α) (hαβ : α ≤ β) {u : C(ℝ, ℝ) × C(ℝ, ℝ)}
    (hu : u ∈ chaplyginLeafSet a b lam α β) :
    chaplyginQ2 a b lam β (u - chaplyginEqConfig lam) ≤
        chaplyginCasimir a b u - chaplyginCasimir a b (chaplyginEqConfig lam) -
          ∫ x in a..b,
            (chaplyginDeltaC_p (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) x *
                (u.1 x - chaplyginEqP) +
              chaplyginDeltaC_rho (fun _ ↦ chaplyginEqP) x * (u.2 x - chaplyginEqRho lam)) ∧
      chaplyginCasimir a b u - chaplyginCasimir a b (chaplyginEqConfig lam) -
        ∫ x in a..b,
          (chaplyginDeltaC_p (fun _ ↦ chaplyginEqP) (fun _ ↦ chaplyginEqRho lam) x *
              (u.1 x - chaplyginEqP) +
            chaplyginDeltaC_rho (fun _ ↦ chaplyginEqP) x * (u.2 x - chaplyginEqRho lam)) ≤
        (β / α) * chaplyginQ2 a b lam β (u - chaplyginEqConfig lam) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hρe_pos : 0 < chaplyginEqRho lam := chaplyginEqRho_pos hlam
  rw [chaplyginC_second_remainder_leaf hlam (chaplyginLeafSet_uIcc_props hab hlam hα hu),
    chaplyginQ2_apply, ← intervalIntegral.integral_const_mul (β / α)
      (fun x ↦ (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / β) *
        ((u - chaplyginEqConfig lam).2 x) ^ 2)]
  have hba_eq : (β / α) * (1 / β) = 1 / α := by field_simp [hα.ne', hβ.ne']
  have h1_le_ba : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  have h_ub : 1 / chaplyginEqRho lam + 1 / α ≤
      (β / α) * (1 / chaplyginEqRho lam + 1 / β) := by
    rw [mul_add, hba_eq]
    exact add_le_add_left (le_mul_of_one_le_left (by positivity) h1_le_ba) _
  have hmul_eq : (fun x ↦ (β / α) * ((1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / β) *
      ((u - chaplyginEqConfig lam).2 x) ^ 2)) =
      fun x ↦ (1 / chaplyginEqP) * ((β / α) * (1 / chaplyginEqRho lam + 1 / β)) *
        ((u - chaplyginEqConfig lam).2 x) ^ 2 := by ext x; ring
  rw [hmul_eq]
  exact chaplygin_weighted_sq_integral_bounds hab hα zero_lt_one hu le_rfl h_ub

/-- Pointwise nonlinear increment of `H + C` on the invariant leaf $p\rho = \sqrt{2\lambda}$:
$(H_{\text{dens}}(p, \rho) + \rho/p) - (H_{\text{dens}}(p_e, \rho_e) + \rho_e/p_e)
= \frac{1}{p_e}\left(\frac{1}{\rho_e} + \frac{2}{\rho}\right)(\rho - \rho_e)^2$. -/
theorem chaplygin_energyCasimir_increment_pointwise {lam p ρ : ℝ}
    (hlam : 0 < lam) (hρ : ρ ≠ 0) (hleaf : p * ρ = Real.sqrt (2 * lam)) :
    (chaplyginHamiltonianDensity lam p ρ + ρ / p) -
      (chaplyginHamiltonianDensity lam chaplyginEqP (chaplyginEqRho lam) +
        chaplyginEqRho lam / chaplyginEqP) =
      (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 2 / ρ) * (ρ - chaplyginEqRho lam) ^ 2 := by
  have hpe : chaplyginEqP ≠ 0 := chaplyginEqP_ne_zero
  have hρe : chaplyginEqRho lam ≠ 0 := chaplyginEqRho_ne_zero hlam
  have hp3 : chaplyginEqP ^ 3 = 2 := chaplyginEqP_pow_three
  have hpr : chaplyginEqP * chaplyginEqRho lam = Real.sqrt (2 * lam) :=
    chaplyginEqP_mul_chaplyginEqRho lam
  have hp : p = (chaplyginEqP * chaplyginEqRho lam) / ρ := by
    rw [hpr]; exact eq_div_of_mul_eq hρ hleaf
  have hsq : (chaplyginEqP * chaplyginEqRho lam) ^ 2 = 2 * lam := by
    rw [hpr, Real.sq_sqrt (by positivity)]
  have h2lam' : 2 * lam = chaplyginEqP ^ 2 * chaplyginEqRho lam ^ 2 := by
    linarith [show (chaplyginEqP * chaplyginEqRho lam) ^ 2 =
      chaplyginEqP ^ 2 * chaplyginEqRho lam ^ 2 by ring]
  simp only [chaplyginHamiltonianDensity_apply, hp]
  field_simp [hpe, hρe, hρ]
  rw [h2lam']
  ring_nf
  rw [hp3]
  ring

/-- Two-sided quadratic bounds on the total energy-Casimir increment
`(H u + C u) - (H u_e + C u_e)` along the invariant leaf `chaplyginLeafSet a b lam α β`. -/
theorem chaplygin_energyCasimir_two_sided_bounds_on_leaf {a b lam α β : ℝ} (hab : a ≤ b)
    (hlam : 0 < lam) (hα : 0 < α) (hαβ : α ≤ β) {u : C(ℝ, ℝ) × C(ℝ, ℝ)}
    (hu : u ∈ chaplyginLeafSet a b lam α β) :
    chaplyginQ2 a b lam β (u - chaplyginEqConfig lam) ≤
        (chaplyginHamiltonian a b lam u + chaplyginCasimir a b u) -
          (chaplyginHamiltonian a b lam (chaplyginEqConfig lam) +
            chaplyginCasimir a b (chaplyginEqConfig lam)) ∧
      (chaplyginHamiltonian a b lam u + chaplyginCasimir a b u) -
        (chaplyginHamiltonian a b lam (chaplyginEqConfig lam) +
          chaplyginCasimir a b (chaplyginEqConfig lam)) ≤
        (2 * β / α) * chaplyginQ2 a b lam β (u - chaplyginEqConfig lam) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hρe_pos : 0 < chaplyginEqRho lam := chaplyginEqRho_pos hlam
  have hleaf_uIcc := chaplyginLeafSet_uIcc_props hab hlam hα hu
  have hint_Hu : IntervalIntegrable
      (fun x ↦ chaplyginHamiltonianDensity lam (u.1 x) (u.2 x)) volume a b :=
    (((continuous_const.continuousOn.mul u.2.continuous.continuousOn).mul
        (u.1.continuous.pow 2).continuousOn).add
      (continuous_const.continuousOn.div u.2.continuous.continuousOn fun x hx ↦
        (hleaf_uIcc x (by rwa [Set.uIcc_of_le hab])).2.1)).intervalIntegrable_of_Icc hab
  have hint_Cu : IntervalIntegrable (fun x ↦ u.2 x / u.1 x) volume a b :=
    (u.2.continuous.continuousOn.div u.1.continuous.continuousOn fun x hx ↦
      (hleaf_uIcc x (by rwa [Set.uIcc_of_le hab])).1).intervalIntegrable_of_Icc hab
  have hint_He : IntervalIntegrable
      (fun _ ↦ chaplyginHamiltonianDensity lam chaplyginEqP (chaplyginEqRho lam)) volume a b :=
    intervalIntegrable_const
  have hint_Ce : IntervalIntegrable (fun _ ↦ chaplyginEqRho lam / chaplyginEqP) volume a b :=
    intervalIntegrable_const
  have hinc_eq : (chaplyginHamiltonian a b lam u + chaplyginCasimir a b u) -
      (chaplyginHamiltonian a b lam (chaplyginEqConfig lam) +
        chaplyginCasimir a b (chaplyginEqConfig lam)) =
      ∫ x in a..b, (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 2 / u.2 x) *
        (u.2 x - chaplyginEqRho lam) ^ 2 := by
    simp only [chaplyginHamiltonian_apply, chaplyginCasimir_apply, chaplyginEqConfig_def,
      ContinuousMap.const_apply]
    rw [← intervalIntegral.integral_add hint_Hu hint_Cu,
      ← intervalIntegral.integral_add hint_He hint_Ce,
      ← intervalIntegral.integral_sub (hint_Hu.add hint_Cu) (hint_He.add hint_Ce)]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rcases hleaf_uIcc x (Set.uIoc_subset_uIcc hx) with ⟨_, hρx, hleafx⟩
    exact chaplygin_energyCasimir_increment_pointwise hlam hρx hleafx
  rw [hinc_eq, chaplyginQ2_apply, ← intervalIntegral.integral_const_mul (2 * β / α)
    (fun x ↦ (1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / β) *
      ((u - chaplyginEqConfig lam).2 x) ^ 2)]
  have h_lb : 1 / chaplyginEqRho lam + 1 / β ≤ 1 / chaplyginEqRho lam + 2 / β :=
    add_le_add_right (div_le_div_of_nonneg_right (by norm_num) hβ.le) _
  have h1_le_2ba : 1 ≤ 2 * β / α := by
    have h1 : 1 ≤ β / α := (one_le_div hα).mpr hαβ
    have h2 : β / α ≤ 2 * β / α := by
      rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have hba_eq : (2 * β / α) * (1 / β) = 2 / α := by field_simp [hα.ne', hβ.ne']
  have h_ub : 1 / chaplyginEqRho lam + 2 / α ≤
      (2 * β / α) * (1 / chaplyginEqRho lam + 1 / β) := by
    rw [mul_add, hba_eq]
    exact add_le_add_left (le_mul_of_one_le_left (by positivity) h1_le_2ba) _
  have hmul_eq : (fun x ↦ (2 * β / α) * ((1 / chaplyginEqP) * (1 / chaplyginEqRho lam + 1 / β) *
      ((u - chaplyginEqConfig lam).2 x) ^ 2)) =
      fun x ↦ (1 / chaplyginEqP) * ((2 * β / α) * (1 / chaplyginEqRho lam + 1 / β)) *
        ((u - chaplyginEqConfig lam).2 x) ^ 2 := by ext x; ring
  rw [hmul_eq]
  exact chaplygin_weighted_sq_integral_bounds hab hα zero_lt_two hu h_lb h_ub

/-- Concrete linear subspace of `C(ℝ, ℝ) × C(ℝ, ℝ)` containing `chaplyginEqConfig lam` on which
density vanishing on `[a, b]` forces global vanishing, witnessing non-vacuity of the quadratic
stability norm on `[a, b]`. -/
noncomputable def chaplyginStabilitySubmodule (a b lam : ℝ) :
    Submodule ℝ (C(ℝ, ℝ) × C(ℝ, ℝ)) where
  carrier := {v | (∀ x, v.1 x = v.1 0) ∧
    (∀ x ∉ Set.Ioo a b, v.2 x = v.1 0 / chaplyginEqP * chaplyginEqRho lam)}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    refine ⟨fun x ↦ by simp [hu1 x, hv1 x], fun x hx ↦ ?_⟩
    simp only [Prod.snd_add, Prod.fst_add, ContinuousMap.add_apply, hu2 x hx, hv2 x hx]; ring
  smul_mem' := by
    rintro r v ⟨hv1, hv2⟩
    refine ⟨fun x ↦ by simp [hv1 x], fun x hx ↦ ?_⟩
    simp only [Prod.smul_snd, Prod.smul_fst, ContinuousMap.smul_apply, smul_eq_mul, hv2 x hx]; ring

/-- `chaplyginEqConfig lam` lies in `chaplyginStabilitySubmodule a b lam`. -/
theorem chaplyginEqConfig_mem_chaplyginStabilitySubmodule (a b lam : ℝ) :
    chaplyginEqConfig lam ∈ chaplyginStabilitySubmodule a b lam :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [chaplyginEqConfig_def, div_self chaplyginEqP_ne_zero]⟩

/-- On `chaplyginStabilitySubmodule a b lam` (with `a < b` and `0 < lam`), vanishing of `v.2`
on `[a, b]` implies `v = 0`. -/
theorem chaplyginStabilitySubmodule_definite {a b lam : ℝ} (hab : a < b) (hlam : 0 < lam)
    {v : C(ℝ, ℝ) × C(ℝ, ℝ)} (hv : v ∈ chaplyginStabilitySubmodule a b lam)
    (hzero : ∀ x ∈ Set.Icc a b, v.2 x = 0) : v = 0 := by
  rcases hv with ⟨hv1, hv2⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have ha_not : a ∉ Set.Ioo a b := fun h ↦ lt_irrefl a h.1
  have hval : v.1 0 / chaplyginEqP * chaplyginEqRho lam = 0 := by
    rw [← hv2 a ha_not, hzero a ha_mem]
  have hv1_0 : v.1 0 = 0 := by
    rcases mul_eq_zero.mp hval with h1 | h2
    · exact (div_eq_zero_iff.mp h1).resolve_right chaplyginEqP_ne_zero
    · exact absurd h2 (chaplyginEqRho_ne_zero hlam)
  ext x
  · exact (hv1 x).trans hv1_0
  · by_cases hx : x ∈ Set.Ioo a b
    · exact hzero x (Set.Ioo_subset_Icc_self hx)
    · rw [hv2 x hx, hv1_0]; simp

/-- Nonlinear Lyapunov stability of the equilibrium `(chaplyginEqP, chaplyginEqRho lam)` of the
$(1+1)$-dimensional Chaplygin gas model on the invariant leaf `chaplyginLeafSet a b lam α β`
in the quadratic norm induced by `chaplyginQ2` (Section 4.3, line 521). -/
theorem chaplygin_lyapunov_stability {a b lam α β : ℝ} (hab : a < b) (hlam : 0 < lam)
    (hα : 0 < α) (hαβ : α ≤ β)
    (W : Submodule ℝ (C(ℝ, ℝ) × C(ℝ, ℝ)))
    (hu_e : chaplyginEqConfig lam ∈ W)
    (hW : ∀ v ∈ W, (∀ x ∈ Set.Icc a b, v.2 x = 0) → v = 0)
    (IsSol : ℝ → (ℝ → W) → Prop)
    (hcons : ∀ t₀ : ℝ, ∀ u : ℝ → W, IsSol t₀ u →
      (u t₀ : C(ℝ, ℝ) × C(ℝ, ℝ)) ∈ chaplyginLeafSet a b lam α β →
      (∀ t ≥ t₀, (u t : C(ℝ, ℝ) × C(ℝ, ℝ)) ∈ chaplyginLeafSet a b lam α β) →
      ∀ t ≥ t₀, chaplyginHamiltonian a b lam (u t) = chaplyginHamiltonian a b lam (u t₀) ∧
        chaplyginCasimir a b (u t) = chaplyginCasimir a b (u t₀)) :
    let Q₂W : QuadraticForm ℝ W := (chaplyginQ2 a b lam β).comp W.subtype
    have hposW : ∀ w : W, w ≠ 0 → 0 < (0 : QuadraticForm ℝ W) w + Q₂W w := by
      intro w hw
      have hβ : 0 < β := lt_of_lt_of_le hα hαβ
      rw [zero_apply, zero_add]
      refine lt_of_le_of_ne (chaplyginQ2_nonneg hab.le hlam hβ w) fun hzero ↦ ?_
      have hρ0 := (chaplyginQ2_eq_zero_iff hab hlam hβ w).mp hzero.symm
      exact hw (Subtype.ext (hW w w.2 hρ0))
    IsNormLyapunovStableOn (V := WithQuadraticNorm (0 : QuadraticForm ℝ W) Q₂W hposW)
      (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t)))
      (ofQuadraticNorm ⁻¹' (W.subtype ⁻¹' chaplyginLeafSet a b lam α β))
      (toQuadraticNorm (0 : QuadraticForm ℝ W) Q₂W hposW ⟨chaplyginEqConfig lam, hu_e⟩) := by
  intro Q₂W hposW
  refine energyCasimir_stability_on_set_of_two_sided_bounds (0 : QuadraticForm ℝ W) Q₂W hposW
    (fun w : W ↦ chaplyginHamiltonian a b lam w) (fun w : W ↦ chaplyginCasimir a b w)
    ⟨chaplyginEqConfig lam, hu_e⟩ (W.subtype ⁻¹' chaplyginLeafSet a b lam α β)
    (2 * β / α) IsSol ?_ ?_ hcons
  · intro w hw
    simpa [Q₂W] using
      (chaplygin_energyCasimir_two_sided_bounds_on_leaf hab.le hlam hα hαβ hw).1
  · intro w hw
    simpa [Q₂W] using
      (chaplygin_energyCasimir_two_sided_bounds_on_leaf hab.le hlam hα hαβ hw).2

end SecondOrderAndStability

end Papers.arxiv_2503_19842
