module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxing Du, Xifeng Su, "Anti-integrable
   limits for generalized Frenkel-Kontorova models on almost-periodic media", arXiv:2501.12142v1,
   https://arxiv.org/abs/2501.12142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_12142/README.md.
-/

public import Papers.arxiv_2501_12142.InvariantOperators
public import Papers.arxiv_2501_12142.AubryCriterion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1: Hyperbolicity of Anti-Integrable Equilibria

This module formalizes the first part of Section 5 ("Hyperbolicity") of Jianxing Du and Xifeng Su,
"Anti-integrable limits for generalized Frenkel-Kontorova models on almost-periodic media"
(`arXiv:2501.12142v1`), under standard Lean axioms. Twist-map orbit hyperbolicity and the
Section 1 Frenkel–Kontorova application theorem are
formalized in `Papers.arxiv_2501_12142.TwistMapHyperbolicity`.

We develop one-dimensional lattice conversions (`toConfig1`, `ofConfig1`, `toHom1`, `hom1Slope`),
generating functions $S_\lambda(x, y) = I(x - y) + \lambda V(x)$ (`genFun`), rotation vectors
$\lim_{i \to \pm\infty} \frac{u_i - \rho_i}{i} = 0$ (`HasRotationVector`,
`hasRotationVector_of_configEDist_lt_top`), equilibrium configurations (`IsEquilibrium`),
linearized difference equations (`IsLinearizedAt`), hyperbolic equilibria
(`IsHyperbolicEquilibrium`), extremal Euclidean singular values of Hessian operators
(`maxSingularValue`, `minSingularValue`), invariance and closed-ball Lipschitz estimates for the
variational difference operator $\Delta$ (`variationalDiffOp_invariant_and_lipschitz`), Hessian
singular-value bounds (`maxSingularValue_hessian_le`, `minSingularValue_hessian_ge`), and
cone-field hyperbolicity of anti-integrable equilibria (`hyperbolic_of_antiIntegrable`).

## Main declarations

- `Papers.arxiv_2501_12142.toConfig1`, `Papers.arxiv_2501_12142.ofConfig1`,
  `Papers.arxiv_2501_12142.latticeSite1_ext`, `Papers.arxiv_2501_12142.toHom1`,
  `Papers.arxiv_2501_12142.hom1Slope`: 1D sequence and homomorphism conversions.
- `Papers.arxiv_2501_12142.HasRotationVector`,
  `Papers.arxiv_2501_12142.hasRotationVector_of_configEDist_lt_top`: two-sided rotation vectors
  and the finite-distance sufficient condition $d(u, \rho) < +\infty$.
- `Papers.arxiv_2501_12142.genFun`, `Papers.arxiv_2501_12142.IsEquilibrium`,
  `Papers.arxiv_2501_12142.IsLinearizedAt`,
  `Papers.arxiv_2501_12142.IsHyperbolicEquilibrium`: generating function, equilibrium equation,
  linearization, and cone-field hyperbolicity.
- `Papers.arxiv_2501_12142.maxSingularValue`, `Papers.arxiv_2501_12142.minSingularValue`,
  `Papers.arxiv_2501_12142.maxSingularValue_eq_opNorm`,
  `Papers.arxiv_2501_12142.minSingularValue_mul_norm_le`,
  `Papers.arxiv_2501_12142.le_minSingularValue_of_forall`: Euclidean singular values on
  $\mathbb{R}^d$.
- `Papers.arxiv_2501_12142.contDiff_gradient`,
  `Papers.arxiv_2501_12142.differentiable_gradient`,
  `Papers.arxiv_2501_12142.continuous_fderiv_gradient`: $C^1$ regularity of gradients of $C^2$
  potentials.
- `Papers.arxiv_2501_12142.variationalDiffOp`,
  `Papers.arxiv_2501_12142.variationalLipConst`,
  `Papers.arxiv_2501_12142.variationalDiffOp_invariant_and_lipschitz`,
  `Papers.arxiv_2501_12142.maxSingularValue_hessian_le`,
  `Papers.arxiv_2501_12142.minSingularValue_hessian_ge`,
  `Papers.arxiv_2501_12142.hyperbolic_of_antiIntegrable`: variational operator estimates,
  Hessian singular-value bounds, and hyperbolicity of anti-integrable equilibria.

## Source correspondence

- Section 5 (`Hyperbolicity`, `anti_integrable_limit5Su.tex`):
  - Generating function, rotation vector, equilibrium equation, and linearization: `genFun`,
    `HasRotationVector`, `hasRotationVector_of_configEDist_lt_top`, `IsEquilibrium`,
    `IsLinearizedAt`.
  - `\label{def:hyperbolic}`: `IsHyperbolicEquilibrium`.
  - `\label{lemma:Delta}`: `variationalDiffOp`, `variationalLipConst`,
    `variationalDiffOp_invariant_and_lipschitz`.
  - `\label{lemma:Sigmamax}`: `maxSingularValue_hessian_le`.
  - `\label{lemma:Sigmamin}`: `minSingularValue_hessian_ge`.
  - `\label{thm:hyperbolic}`: `hyperbolic_of_antiIntegrable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_12142

open Filter Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

section LatticeAndEquilibrium

/-- Converts a bi-infinite sequence `u : ℤ → StateVec d` to a 1D lattice configuration in
`Config 1 d`. -/
def toConfig1 {d : ℕ} (u : ℤ → StateVec d) : Config 1 d := fun i ↦ u (i 0)

/-- Definitional unfolding of `toConfig1`. -/
theorem toConfig1_def {d : ℕ} (u : ℤ → StateVec d) : toConfig1 u = fun i ↦ u (i 0) := rfl

/-- Pointwise evaluation of `toConfig1`. -/
@[simp, grind =] theorem toConfig1_apply {d : ℕ} (u : ℤ → StateVec d) (i : LatticeSite 1) :
    toConfig1 u i = u (i 0) := rfl

/-- Converts a 1D lattice configuration `u : Config 1 d` to a bi-infinite sequence
`ℤ → StateVec d`. -/
def ofConfig1 {d : ℕ} (u : Config 1 d) : ℤ → StateVec d := fun i ↦ u (fun _ ↦ i)

/-- Definitional unfolding of `ofConfig1`. -/
theorem ofConfig1_def {d : ℕ} (u : Config 1 d) : ofConfig1 u = fun i ↦ u (fun _ ↦ i) := rfl

/-- Pointwise evaluation of `ofConfig1`. -/
@[simp, grind =] theorem ofConfig1_apply {d : ℕ} (u : Config 1 d) (i : ℤ) :
    ofConfig1 u i = u (fun _ ↦ i) := rfl

/-- `ofConfig1` is a left inverse to `toConfig1`. -/
@[simp] theorem ofConfig1_toConfig1 {d : ℕ} (u : ℤ → StateVec d) :
    ofConfig1 (toConfig1 u) = u := rfl

/-- Extensionality for 1D lattice sites `i j : LatticeSite 1` via their 0-th coordinate. -/
theorem latticeSite1_ext {i j : LatticeSite 1} (h : i 0 = j 0) : i = j := by
  ext m; fin_cases m; exact h

/-- `ofConfig1` is a right inverse to `toConfig1`. -/
@[simp] theorem toConfig1_ofConfig1 {d : ℕ} (u : Config 1 d) : toConfig1 (ofConfig1 u) = u := by
  ext i : 1; exact congrArg u (latticeSite1_ext rfl)

/-- Promotes a group homomorphism `ρ : ℤ →+ StateVec d` to a 1D lattice homomorphism
`LatticeSite 1 →+ StateVec d`. -/
def toHom1 {d : ℕ} (ρ : ℤ →+ StateVec d) : LatticeSite 1 →+ StateVec d where
  toFun i := ρ (i 0)
  map_zero' := by simp
  map_add' x y := by simp [map_add]

/-- Pointwise evaluation of `toHom1`. -/
@[simp, grind =] theorem toHom1_apply {d : ℕ} (ρ : ℤ →+ StateVec d) (i : LatticeSite 1) :
    toHom1 ρ i = ρ (i 0) := rfl

/-- The generator slope $\rho(1) \in \mathbb{R}^d$ of a 1D lattice homomorphism
$\rho \in \mathrm{Hom}(\mathbb{Z}^1, \mathbb{R}^d)$. -/
def hom1Slope {d : ℕ} (ρ : LatticeSite 1 →+ StateVec d) : StateVec d := ρ (fun _ ↦ 1)

/-- Definitional unfolding of `hom1Slope`. -/
theorem hom1Slope_def {d : ℕ} (ρ : LatticeSite 1 →+ StateVec d) :
    hom1Slope ρ = ρ (fun _ ↦ 1) := rfl

/-- Evaluating `hom1Slope` on `toHom1 ρ` recovers `ρ 1`. -/
@[simp, grind =] theorem hom1Slope_toHom1 {d : ℕ} (ρ : ℤ →+ StateVec d) :
    hom1Slope (toHom1 ρ) = ρ 1 := rfl

private lemma hom1_sub_next {d : ℕ} (ρ : LatticeSite 1 →+ StateVec d) (i : LatticeSite 1) :
    ρ i - ρ (fun _ ↦ i 0 + 1) = -hom1Slope ρ := by
  conv_lhs =>
    enter [2]
    rw [show (fun _ : Fin 1 ↦ i 0 + 1) = i + (fun _ : Fin 1 ↦ 1) from latticeSite1_ext (by simp)]
  rw [map_add, hom1Slope_def]; abel

private lemma hom1_prev_sub {d : ℕ} (ρ : LatticeSite 1 →+ StateVec d) (i : LatticeSite 1) :
    ρ (fun _ ↦ i 0 - 1) - ρ i = -hom1Slope ρ := by
  conv_lhs =>
    enter [2]
    rw [show i = (fun _ : Fin 1 ↦ i 0 - 1) + (fun _ : Fin 1 ↦ 1) from latticeSite1_ext (by simp)]
  rw [map_add, hom1Slope_def]; abel

/-- Nearest-neighbor generating function $S_\lambda(x, y) = I(x - y) + \lambda V(x)$. -/
def genFun {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ) (x y : StateVec d) : ℝ :=
  I (x - y) + lam * V x

/-- Definitional unfolding of `genFun`. -/
theorem genFun_def {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ) (x y : StateVec d) :
    genFun I V lam x y = I (x - y) + lam * V x := rfl

/-- A configuration $u : \mathbb{Z} \to \mathbb{R}^d$ admits a rotation vector
$\rho \in \mathrm{Hom}(\mathbb{Z}^1, \mathbb{R}^d)$ if
$\lim_{i \to +\infty} \frac{u_i - \rho_i}{i} = 0$ and
$\lim_{i \to -\infty} \frac{u_i - \rho_i}{i} = 0$. -/
def HasRotationVector {d : ℕ} (u : ℤ → StateVec d) (ρ : LatticeSite 1 →+ StateVec d) : Prop :=
  Tendsto (fun i : ℤ ↦ (i : ℝ)⁻¹ • (u i - ρ (fun _ ↦ i))) atTop (𝓝 0) ∧
    Tendsto (fun i : ℤ ↦ (i : ℝ)⁻¹ • (u i - ρ (fun _ ↦ i))) atBot (𝓝 0)

/-- Definitional unfolding of `HasRotationVector`. -/
theorem hasRotationVector_def {d : ℕ} (u : ℤ → StateVec d) (ρ : LatticeSite 1 →+ StateVec d) :
    HasRotationVector u ρ ↔
      Tendsto (fun i : ℤ ↦ (i : ℝ)⁻¹ • (u i - ρ (fun _ ↦ i))) atTop (𝓝 0) ∧
        Tendsto (fun i : ℤ ↦ (i : ℝ)⁻¹ • (u i - ρ (fun _ ↦ i))) atBot (𝓝 0) :=
  Iff.rfl

/-- Equivalence characterization for `HasRotationVector`. -/
@[simp, grind =]
theorem hasRotationVector_iff {d : ℕ} (u : ℤ → StateVec d) (ρ : LatticeSite 1 →+ StateVec d) :
    HasRotationVector u ρ ↔
      Tendsto (fun i : ℤ ↦ (i : ℝ)⁻¹ • (u i - ρ (fun _ ↦ i))) atTop (𝓝 0) ∧
        Tendsto (fun i : ℤ ↦ (i : ℝ)⁻¹ • (u i - ρ (fun _ ↦ i))) atBot (𝓝 0) :=
  Iff.rfl

private lemma tendsto_inv_smul_atTop_of_norm_le {d : ℕ} {g : ℤ → StateVec d} {M : ℝ}
    (hbound : ∀ i : ℤ, ‖g i‖ ≤ M) :
    Tendsto (fun i : ℤ ↦ (i : ℝ)⁻¹ • g i) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  refine ⟨(N : ℤ) + 1, fun i hi ↦ ?_⟩
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < i)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hi_pos]
  have hgt : M < (i : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hN.trans (by exact_mod_cast (by omega : (N : ℤ) < i)))
  calc (i : ℝ)⁻¹ * ‖g i‖
      ≤ (i : ℝ)⁻¹ * M := mul_le_mul_of_nonneg_left (hbound i) (inv_nonneg.mpr hi_pos.le)
    _ < (i : ℝ)⁻¹ * ((i : ℝ) * ε) := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hi_pos)
    _ = ε := inv_mul_cancel_left₀ hi_pos.ne' ε

/-- Finite supremum distance $d(u, \rho) < +\infty$ is a sufficient condition for $u$ to admit
$\rho$ as a rotation vector: $\lim_{i \to \pm\infty} \frac{u_i - \rho_i}{i} = 0$. -/
theorem hasRotationVector_of_configEDist_lt_top {d : ℕ} {u : ℤ → StateVec d}
    {ρ : LatticeSite 1 →+ StateVec d} (h : configEDist (toConfig1 u) (⇑ρ) < ⊤) :
    HasRotationVector u ρ := by
  let M : ℝ := configDist (toConfig1 u) (⇑ρ)
  have hbound : ∀ i : ℤ, ‖u i - ρ (fun _ ↦ i)‖ ≤ M :=
    fun i ↦ norm_sub_le_configDist_of_ne_top h.ne (fun _ ↦ i)
  refine ⟨tendsto_inv_smul_atTop_of_norm_le hbound, ?_⟩
  have hneg : Tendsto (fun i : ℤ ↦ (i : ℝ)⁻¹ • (-(u (-i) - ρ (fun _ ↦ -i)))) atTop (𝓝 0) :=
    tendsto_inv_smul_atTop_of_norm_le fun i ↦ by rw [norm_neg]; exact hbound (-i)
  have hcomp := hneg.comp Filter.tendsto_neg_atBot_atTop
  refine hcomp.congr fun i ↦ ?_
  dsimp only [Function.comp_apply]
  rw [neg_neg, Int.cast_neg, inv_neg, smul_neg, neg_smul, neg_neg]

/-- Equilibrium equation $\nabla I(u_i - u_{i+1}) - \nabla I(u_{i-1} - u_i) + \lambda \nabla V(u_i)
= 0$ for all $i \in \mathbb{Z}$. -/
def IsEquilibrium {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ) (u : ℤ → StateVec d) : Prop :=
  ∀ i : ℤ, gradient I (u i - u (i + 1)) - gradient I (u (i - 1) - u i) + lam • gradient V (u i) = 0

/-- Definitional unfolding of `IsEquilibrium`. -/
theorem isEquilibrium_def {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ) (u : ℤ → StateVec d) :
    IsEquilibrium I V lam u ↔ ∀ i : ℤ,
      gradient I (u i - u (i + 1)) - gradient I (u (i - 1) - u i) + lam • gradient V (u i) = 0 :=
  Iff.rfl

/-- Characterization of `IsEquilibrium`. -/
@[simp, grind =]
theorem isEquilibrium_iff {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ) (u : ℤ → StateVec d) :
    IsEquilibrium I V lam u ↔ ∀ i : ℤ,
      gradient I (u i - u (i + 1)) - gradient I (u (i - 1) - u i) + lam • gradient V (u i) = 0 :=
  Iff.rfl

/-- Linearization of the equilibrium equation at site $i \in \mathbb{Z}$ along a triple of tangent
vectors $(\xi_{i-1}, \xi_i, \xi_{i+1})$. -/
def IsLinearizedAt {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ) (u : ℤ → StateVec d)
    (i : ℤ) (ξ_prev ξ_curr ξ_next : StateVec d) : Prop :=
  fderiv ℝ (gradient I) (u i - u (i + 1)) (ξ_curr - ξ_next) -
    fderiv ℝ (gradient I) (u (i - 1) - u i) (ξ_prev - ξ_curr) +
    lam • fderiv ℝ (gradient V) (u i) ξ_curr = 0

/-- Definitional unfolding of `IsLinearizedAt`. -/
theorem isLinearizedAt_def {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ) (u : ℤ → StateVec d)
    (i : ℤ) (ξ_prev ξ_curr ξ_next : StateVec d) :
    IsLinearizedAt I V lam u i ξ_prev ξ_curr ξ_next ↔
      fderiv ℝ (gradient I) (u i - u (i + 1)) (ξ_curr - ξ_next) -
        fderiv ℝ (gradient I) (u (i - 1) - u i) (ξ_prev - ξ_curr) +
        lam • fderiv ℝ (gradient V) (u i) ξ_curr = 0 := Iff.rfl

/-- Characterization of `IsLinearizedAt`. -/
@[simp, grind =]
theorem isLinearizedAt_iff {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ) (u : ℤ → StateVec d)
    (i : ℤ) (ξ_prev ξ_curr ξ_next : StateVec d) :
    IsLinearizedAt I V lam u i ξ_prev ξ_curr ξ_next ↔
      fderiv ℝ (gradient I) (u i - u (i + 1)) (ξ_curr - ξ_next) -
        fderiv ℝ (gradient I) (u (i - 1) - u i) (ξ_prev - ξ_curr) +
        lam • fderiv ℝ (gradient V) (u i) ξ_curr = 0 := Iff.rfl

/-- A configuration $u : \mathbb{Z} \to \mathbb{R}^d$ is a hyperbolic equilibrium of $S_\lambda$
if it is an equilibrium and there exist $\mu > 1$ and $\alpha, \beta \in (0, 1)$ such that
solutions of the linearized equation satisfy forward $\alpha$-cone invariance and $\mu$-expansion
and backward $\beta$-cone invariance and $\mu$-expansion. -/
def IsHyperbolicEquilibrium {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ) (u : ℤ → StateVec d) : Prop :=
  IsEquilibrium I V lam u ∧ ∃ μ α β : ℝ, 1 < μ ∧ 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
    ∀ i ξ_prev ξ_curr ξ_next, IsLinearizedAt I V lam u i ξ_prev ξ_curr ξ_next →
      (‖ξ_prev‖ ≤ α * ‖ξ_curr‖ → ‖ξ_curr‖ ≤ α * ‖ξ_next‖ ∧
        μ * √(‖ξ_prev‖ ^ 2 + ‖ξ_curr‖ ^ 2) ≤ √(‖ξ_curr‖ ^ 2 + ‖ξ_next‖ ^ 2)) ∧
      (‖ξ_next‖ ≤ β * ‖ξ_curr‖ → ‖ξ_curr‖ ≤ β * ‖ξ_prev‖ ∧
        μ * √(‖ξ_curr‖ ^ 2 + ‖ξ_next‖ ^ 2) ≤ √(‖ξ_prev‖ ^ 2 + ‖ξ_curr‖ ^ 2))

/-- Definitional unfolding of `IsHyperbolicEquilibrium`. -/
theorem isHyperbolicEquilibrium_def {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ) (u : ℤ → StateVec d) :
    IsHyperbolicEquilibrium I V lam u ↔ IsEquilibrium I V lam u ∧
      ∃ μ α β : ℝ, 1 < μ ∧ 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
        ∀ i ξ_prev ξ_curr ξ_next, IsLinearizedAt I V lam u i ξ_prev ξ_curr ξ_next →
          (‖ξ_prev‖ ≤ α * ‖ξ_curr‖ → ‖ξ_curr‖ ≤ α * ‖ξ_next‖ ∧
            μ * √(‖ξ_prev‖ ^ 2 + ‖ξ_curr‖ ^ 2) ≤ √(‖ξ_curr‖ ^ 2 + ‖ξ_next‖ ^ 2)) ∧
          (‖ξ_next‖ ≤ β * ‖ξ_curr‖ → ‖ξ_curr‖ ≤ β * ‖ξ_prev‖ ∧
            μ * √(‖ξ_curr‖ ^ 2 + ‖ξ_next‖ ^ 2) ≤ √(‖ξ_prev‖ ^ 2 + ‖ξ_curr‖ ^ 2)) := Iff.rfl

/-- Characterization of `IsHyperbolicEquilibrium`. -/
@[simp, grind =]
theorem isHyperbolicEquilibrium_iff {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ) (u : ℤ → StateVec d) :
    IsHyperbolicEquilibrium I V lam u ↔ IsEquilibrium I V lam u ∧
      ∃ μ α β : ℝ, 1 < μ ∧ 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
        ∀ i ξ_prev ξ_curr ξ_next, IsLinearizedAt I V lam u i ξ_prev ξ_curr ξ_next →
          (‖ξ_prev‖ ≤ α * ‖ξ_curr‖ → ‖ξ_curr‖ ≤ α * ‖ξ_next‖ ∧
            μ * √(‖ξ_prev‖ ^ 2 + ‖ξ_curr‖ ^ 2) ≤ √(‖ξ_curr‖ ^ 2 + ‖ξ_next‖ ^ 2)) ∧
          (‖ξ_next‖ ≤ β * ‖ξ_curr‖ → ‖ξ_curr‖ ≤ β * ‖ξ_prev‖ ∧
            μ * √(‖ξ_curr‖ ^ 2 + ‖ξ_next‖ ^ 2) ≤ √(‖ξ_prev‖ ^ 2 + ‖ξ_curr‖ ^ 2)) := Iff.rfl

end LatticeAndEquilibrium

section SingularValues

/-- Largest Euclidean singular value $\sigma_{\max}(T)$ of a continuous linear endomorphism
$T : \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def maxSingularValue {d : ℕ} (T : StateVec d →L[ℝ] StateVec d) : ℝ :=
  T.toLinearMap.singularValues 0

/-- Definitional unfolding of `maxSingularValue`. -/
theorem maxSingularValue_def {d : ℕ} (T : StateVec d →L[ℝ] StateVec d) :
    maxSingularValue T = T.toLinearMap.singularValues 0 := rfl

/-- Nonnegativity of `maxSingularValue`. -/
theorem maxSingularValue_nonneg {d : ℕ} (T : StateVec d →L[ℝ] StateVec d) :
    0 ≤ maxSingularValue T := T.toLinearMap.singularValues_nonneg 0

private noncomputable def toMat {d : ℕ} (T : StateVec d →L[ℝ] StateVec d) :
    Matrix (Fin d) (Fin d) ℝ := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm T

private lemma toEuclideanCLM_toMat {d : ℕ} (T : StateVec d →L[ℝ] StateVec d) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (toMat T) = T :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply T

private lemma toEuclideanLin_toMat {d : ℕ} (T : StateVec d →L[ℝ] StateVec d) :
    Matrix.toEuclideanLin (toMat T) = T.toLinearMap := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_toMat]

/-- The largest singular value of $T : \mathbb{R}^d \to \mathbb{R}^d$ equals its Euclidean operator
norm $\|T\|$. -/
theorem maxSingularValue_eq_opNorm {d : ℕ} (T : StateVec d →L[ℝ] StateVec d) :
    maxSingularValue T = ‖T‖ := by
  rw [maxSingularValue_def, ← toEuclideanLin_toMat, Matrix.singularValues_zero_eq_l2OpNorm,
    toEuclideanCLM_toMat]

/-- Upper Euclidean norm bound $\|T v\| \le \sigma_{\max}(T) \|v\|$ for all
$v \in \mathbb{R}^d$. -/
theorem norm_apply_le_maxSingularValue {d : ℕ} (T : StateVec d →L[ℝ] StateVec d)
    (v : StateVec d) : ‖T v‖ ≤ maxSingularValue T * ‖v‖ :=
  maxSingularValue_eq_opNorm T ▸ T.le_opNorm v

/-- Smallest Euclidean singular value $\sigma_{\min}(T)$ of a continuous linear endomorphism
$T : \mathbb{R}^d \to \mathbb{R}^d$ (for $d > 0$, defaulting to `0` when $d = 0$). -/
noncomputable def minSingularValue {d : ℕ} (T : StateVec d →L[ℝ] StateVec d) : ℝ :=
  if _hd : 0 < d then T.toLinearMap.singularValues (d - 1) else 0

/-- Definitional unfolding of `minSingularValue`. -/
theorem minSingularValue_def {d : ℕ} (T : StateVec d →L[ℝ] StateVec d) :
    minSingularValue T = if _hd : 0 < d then T.toLinearMap.singularValues (d - 1) else 0 := rfl

/-- Nonnegativity of `minSingularValue`. -/
theorem minSingularValue_nonneg {d : ℕ} (T : StateVec d →L[ℝ] StateVec d) :
    0 ≤ minSingularValue T := by
  rw [minSingularValue_def]; split_ifs
  · exact T.toLinearMap.singularValues_nonneg (d - 1)
  · exact le_rfl

private lemma exists_gl_inv_of_det_ne_zero {d : ℕ} (hd : 0 < d)
    (T : StateVec d →L[ℝ] StateVec d) (hdet : (toMat T).det ≠ 0) :
    ∃ Tinv : StateVec d →L[ℝ] StateVec d,
      (∀ v, Tinv (T v) = v) ∧ (∀ w, T (Tinv w) = w) ∧
      ‖Tinv‖ = ((Matrix.toEuclideanLin (toMat T)).singularValues (d - 1))⁻¹ ∧
      0 < (Matrix.toEuclideanLin (toMat T)).singularValues (d - 1) := by
  have hA_unit : IsUnit (toMat T) :=
    (Matrix.isUnit_iff_isUnit_det (toMat T)).mpr (isUnit_iff_ne_zero.mpr hdet)
  let g : GL (Fin d) ℝ := hA_unit.unit
  have hg_val : (g : Matrix (Fin d) (Fin d) ℝ) = toMat T := hA_unit.unit_spec
  let Tinv : StateVec d →L[ℝ] StateVec d :=
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) ((g⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
  refine ⟨Tinv, fun v ↦ ?_, fun w ↦ ?_, ?_, ?_⟩
  · rw [← toEuclideanCLM_toMat T, ← hg_val]
    change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        ((g⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (g : Matrix (Fin d) (Fin d) ℝ)) v = v
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_apply_eq_self]
  · rw [← toEuclideanCLM_toMat T, ← hg_val]
    change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (g : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        ((g⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) w = w
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_apply_eq_self]
  · have hinv := (Matrix.singularValues_last_inv_eq_l2OpNorm_inv hd g).symm
    rwa [hg_val] at hinv
  · rw [← hg_val]; exact Matrix.singularValues_pos_of_mem_gl g ⟨d - 1, by omega⟩

/-- Lower Euclidean norm bound $\sigma_{\min}(T) \|v\| \le \|T v\|$ for $d > 0$ and all
$v \in \mathbb{R}^d$. -/
theorem minSingularValue_mul_norm_le {d : ℕ} (hd : 0 < d) (T : StateVec d →L[ℝ] StateVec d)
    (v : StateVec d) : minSingularValue T * ‖v‖ ≤ ‖T v‖ := by
  rw [minSingularValue_def, dite_eq_left hd, ← toEuclideanLin_toMat]
  let σ : ℝ := (Matrix.toEuclideanLin (toMat T)).singularValues (d - 1)
  change σ * ‖v‖ ≤ ‖T v‖
  rcases eq_or_lt_of_le ((Matrix.toEuclideanLin (toMat T)).singularValues_nonneg (d - 1)) with
      h0 | hpos
  · have h0' : σ = 0 := h0.symm; rw [h0', zero_mul]; exact norm_nonneg _
  · have hdet_pos : 0 < ‖(toMat T).det‖ := by
      rw [← Matrix.prod_singularValues_eq_norm_det (toMat T)]
      exact Finset.prod_pos fun i _ ↦
        hpos.trans_le ((Matrix.toEuclideanLin (toMat T)).singularValues_antitone (by omega))
    obtain ⟨Tinv, hTinv_T, -, hinv_norm, -⟩ :=
      exists_gl_inv_of_det_ne_zero hd T (norm_pos_iff.mp hdet_pos)
    have hv_le : ‖v‖ ≤ σ⁻¹ * ‖T v‖ :=
      (congrArg norm (hTinv_T v)).symm.trans_le
        ((Tinv.le_opNorm (T v)).trans_eq (by rw [hinv_norm]))
    calc σ * ‖v‖ ≤ σ * (σ⁻¹ * ‖T v‖) := mul_le_mul_of_nonneg_left hv_le hpos.le
      _ = ‖T v‖ := mul_inv_cancel_left₀ hpos.ne' (‖T v‖)

/-- If $d > 0$, $m \ge 0$, and $m \|v\| \le \|T v\|$ for all $v \in \mathbb{R}^d$, then
$m \le \sigma_{\min}(T)$. -/
theorem le_minSingularValue_of_forall {d : ℕ} (hd : 0 < d)
    {T : StateVec d →L[ℝ] StateVec d} {m : ℝ} (hm : 0 ≤ m)
    (hv : ∀ v, m * ‖v‖ ≤ ‖T v‖) : m ≤ minSingularValue T := by
  rw [minSingularValue_def, dite_eq_left hd, ← toEuclideanLin_toMat]
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · exact (Matrix.toEuclideanLin (toMat T)).singularValues_nonneg (d - 1)
  · have hdet_ne : (toMat T).det ≠ 0 := fun hdet0 ↦ by
      obtain ⟨x, hx_ne, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hTv : T (WithLp.toLp 2 x) = 0 := by
        rw [← toEuclideanCLM_toMat T, Matrix.toEuclideanCLM_toLp, hAx]; rfl
      have hle := hv (WithLp.toLp 2 x); rw [hTv, norm_zero] at hle
      exact hx_ne (congrArg WithLp.ofLp
        (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hm_pos)))
    obtain ⟨Tinv, -, hT_Tinv, hinv_norm, hσ_pos⟩ := exists_gl_inv_of_det_ne_zero hd T hdet_ne
    have hTinv_norm : ‖Tinv‖ ≤ m⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm_pos.le) fun w ↦ ?_
      have hw := hv (Tinv w); rw [hT_Tinv w] at hw
      calc ‖Tinv w‖ = m⁻¹ * (m * ‖Tinv w‖) := (inv_mul_cancel_left₀ hm_pos.ne' _).symm
        _ ≤ m⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hm_pos.le)
    exact (inv_le_inv₀ hσ_pos hm_pos).mp (hinv_norm ▸ hTinv_norm)

end SingularValues

section VariationalOperatorAndConeEstimates

/-- If $I : \mathbb{R}^d \to \mathbb{R}$ is $C^2$, then its gradient $\nabla I$ is $C^1$. -/
theorem contDiff_gradient {d : ℕ} {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I) :
    ContDiff ℝ 1 (gradient I) := by
  have hfun : gradient I = fun x ↦ (InnerProductSpace.toDual ℝ (StateVec d)).symm (fderiv ℝ I x) :=
    funext fun x ↦ ((InnerProductSpace.toDual ℝ (StateVec d)).symm_apply_apply _).symm.trans
      (by rw [toDual_gradient])
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (StateVec d)).symm.toContinuousLinearMap.contDiff.comp
    (hI.fderiv_right (le_refl (1 + 1)))

/-- If $I : \mathbb{R}^d \to \mathbb{R}$ is $C^2$, then its gradient $\nabla I$ is
everywhere Fréchet differentiable. -/
theorem differentiable_gradient {d : ℕ} {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I) :
    Differentiable ℝ (gradient I) := (contDiff_gradient hI).differentiable one_ne_zero

/-- If $I : \mathbb{R}^d \to \mathbb{R}$ is $C^2$, then the Hessian operator
$x \mapsto D(\nabla I)(x)$ is continuous. -/
theorem continuous_fderiv_gradient {d : ℕ} {I : StateVec d → ℝ} (hI : ContDiff ℝ 2 I) :
    Continuous (fderiv ℝ (gradient I)) :=
  ((contDiff_gradient hI).fderiv_right (m := 0) (n := 1) (by simp)).continuous

/-- Variational difference operator $\Delta(u)_i = \nabla I(u_i - u_{i+1}) -
\nabla I(u_{i-1} - u_i)$ on 1D configurations. -/
noncomputable def variationalDiffOp {d : ℕ} (I : StateVec d → ℝ) : Config 1 d → Config 1 d :=
  fun u i ↦ gradient I (u i - u (fun _ ↦ i 0 + 1)) - gradient I (u (fun _ ↦ i 0 - 1) - u i)

/-- Definitional unfolding of `variationalDiffOp`. -/
theorem variationalDiffOp_def {d : ℕ} (I : StateVec d → ℝ) : variationalDiffOp I =
    fun u i ↦ gradient I (u i - u (fun _ ↦ i 0 + 1)) - gradient I (u (fun _ ↦ i 0 - 1) - u i) :=
  rfl

/-- Pointwise evaluation of `variationalDiffOp`. -/
@[simp, grind =] theorem variationalDiffOp_apply {d : ℕ} (I : StateVec d → ℝ) (u : Config 1 d)
    (i : LatticeSite 1) : variationalDiffOp I u i =
      gradient I (u i - u (fun _ ↦ i 0 + 1)) - gradient I (u (fun _ ↦ i 0 - 1) - u i) := rfl

/-- Characterization of `IsEquilibrium` via `variationalDiffOp` and `pointwiseOp (gradient V)`. -/
theorem isEquilibrium_iff_variationalDiffOp {d : ℕ} (I V : StateVec d → ℝ) (lam : ℝ)
    (u : ℤ → StateVec d) :
    IsEquilibrium I V lam u ↔ ∀ i : LatticeSite 1,
      variationalDiffOp I (toConfig1 u) i + lam • pointwiseOp (gradient V) (toConfig1 u) i = 0 := by
  rw [isEquilibrium_iff]; refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · simpa [variationalDiffOp_apply, pointwiseOp_apply, toConfig1_apply] using h (i 0)
  · simpa [variationalDiffOp_apply, pointwiseOp_apply, toConfig1_apply] using h (fun _ ↦ i)

/-- Lipschitz constant $K(\rho, R) = 4 \sup_{x \in B_{\|\rho\| + 2R}(0)}
\sigma_{\max}(\nabla^2 I(x))$ for `variationalDiffOp I` on `opClosedBall (⇑ρ) R`. -/
noncomputable def variationalLipConst {d : ℕ} (I : StateVec d → ℝ)
    (ρ : LatticeSite 1 →+ StateVec d) (R : ℝ) : ℝ :=
  4 * sSup ((fun x ↦ maxSingularValue (fderiv ℝ (gradient I) x)) ''
    Metric.ball 0 (‖ρ (fun _ ↦ 1)‖ + 2 * R))

/-- Definitional unfolding of `variationalLipConst`. -/
theorem variationalLipConst_def {d : ℕ} (I : StateVec d → ℝ)
    (ρ : LatticeSite 1 →+ StateVec d) (R : ℝ) :
    variationalLipConst I ρ R = 4 * sSup ((fun x ↦ maxSingularValue (fderiv ℝ (gradient I) x)) ''
      Metric.ball 0 (‖ρ (fun _ ↦ 1)‖ + 2 * R)) := rfl

/-- Nonnegativity of `variationalLipConst`. -/
theorem variationalLipConst_nonneg {d : ℕ} (I : StateVec d → ℝ)
    (ρ : LatticeSite 1 →+ StateVec d) (R : ℝ) : 0 ≤ variationalLipConst I ρ R :=
  mul_nonneg (by norm_num) (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ maxSingularValue_nonneg _)

private lemma maxSingularValue_fderiv_gradient_le {d : ℕ} {I : StateVec d → ℝ}
    (hI : ContDiff ℝ 2 I) {M : ℝ} (hM : 0 < M) {x : StateVec d}
    (hx : x ∈ Metric.closedBall (0 : StateVec d) M) :
    maxSingularValue (fderiv ℝ (gradient I) x) ≤
      sSup ((fun y ↦ maxSingularValue (fderiv ℝ (gradient I) y)) '' Metric.ball 0 M) := by
  let g : StateVec d → ℝ := fun y ↦ maxSingularValue (fderiv ℝ (gradient I) y)
  have hg_cont : Continuous g :=
    (show g = fun y ↦ ‖fderiv ℝ (gradient I) y‖ from funext fun y ↦ maxSingularValue_eq_opNorm _) ▸
      continuous_norm.comp (continuous_fderiv_gradient hI)
  have hbdd : BddAbove (g '' Metric.ball 0 M) :=
    ((isCompact_closedBall (0 : StateVec d) M).image hg_cont).bddAbove.mono
      (Set.image_mono Metric.ball_subset_closedBall)
  rw [← closure_ball (0 : StateVec d) hM.ne'] at hx
  exact ((isClosed_le hg_cont continuous_const).closure_subset_iff.mpr
    fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hx

private lemma norm_sub_mem_closedBall_of_mem_opClosedBall {d : ℕ} {u : Config 1 d}
    {ρ : LatticeSite 1 →+ StateVec d} {R : ℝ} (hR : 0 ≤ R) (hu : u ∈ opClosedBall (⇑ρ) R)
    {a b : LatticeSite 1} (hab : ρ a - ρ b = -hom1Slope ρ) :
    u a - u b ∈ Metric.closedBall (0 : StateVec d) (‖ρ (fun _ ↦ 1)‖ + 2 * R) := by
  have hnorm : ∀ j, ‖u j - ρ j‖ ≤ R := (mem_opClosedBall_iff_norm hR).mp hu
  rw [Metric.mem_closedBall, dist_zero_right,
    show u a - u b = (u a - ρ a) + (ρ a - ρ b) - (u b - ρ b) by abel]
  calc ‖(u a - ρ a) + (ρ a - ρ b) - (u b - ρ b)‖
      ≤ ‖(u a - ρ a) + (ρ a - ρ b)‖ + ‖u b - ρ b‖ := norm_sub_le _ _
    _ ≤ (‖u a - ρ a‖ + ‖ρ a - ρ b‖) + ‖u b - ρ b‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = ‖u a - ρ a‖ + ‖ρ (fun _ ↦ 1)‖ + ‖u b - ρ b‖ := by rw [hab, norm_neg, hom1Slope_def]
    _ ≤ R + ‖ρ (fun _ ↦ 1)‖ + R := add_le_add (add_le_add (hnorm a) le_rfl) (hnorm b)
    _ = ‖ρ (fun _ ↦ 1)‖ + 2 * R := by ring

/-- **Invariance and closed-ball Lipschitz property of $\Delta$**:
1. `variationalDiffOp I` is an invariant operator,
2. `invariantOpOnHom (variationalDiffOp I) ρ = 0` for every homomorphism $\rho$, and
3. if $I \in C^2(\mathbb{R}^d; \mathbb{R})$ and $R > 0$, then `variationalDiffOp I` is Lipschitz
   continuous on `opClosedBall (⇑ρ) R` with constant `variationalLipConst I ρ R`. -/
theorem variationalDiffOp_invariant_and_lipschitz {d : ℕ} (I : StateVec d → ℝ) :
    IsInvariantOp (variationalDiffOp I) ∧
    (∀ ρ : LatticeSite 1 →+ StateVec d, invariantOpOnHom (variationalDiffOp I) ρ = 0) ∧
    (ContDiff ℝ 2 I → ∀ (ρ : LatticeSite 1 →+ StateVec d) {R : ℝ}, 0 < R →
      IsOpLipschitzOn (variationalDiffOp I) (opClosedBall (⇑ρ) R) (variationalLipConst I ρ R)) := by
  refine ⟨⟨fun k u ↦ ?_, fun c u ↦ ?_⟩, fun ρ ↦ ?_, fun hI ρ R hR ↦ ?_⟩
  · ext i : 1; simp only [variationalDiffOp_apply, shiftOp_apply]
    rw [show (fun _ : Fin 1 ↦ (i + k) 0 + 1) = (fun _ ↦ i 0 + 1) + k from
        latticeSite1_ext (by simp; ring),
      show (fun _ : Fin 1 ↦ (i + k) 0 - 1) = (fun _ ↦ i 0 - 1) + k from
        latticeSite1_ext (by simp; ring)]
  · ext i : 1; simp only [variationalDiffOp_apply, transOp_apply, add_sub_add_right_eq_sub]
  · rw [invariantOpOnHom_apply, variationalDiffOp_apply, hom1_sub_next, hom1_prev_sub, sub_self]
  · refine ⟨variationalLipConst_nonneg I ρ R, fun u hu v hv ↦ ?_⟩
    have huv_ne_top : configEDist u v ≠ ⊤ := configEDist_ne_top_of_mem_opClosedBall hu hv
    set D : ℝ := configDist u v
    have hD_bound := norm_sub_le_configDist_of_ne_top huv_ne_top
    set M : ℝ := ‖ρ (fun _ ↦ 1)‖ + 2 * R; have hM_pos : 0 < M := by positivity
    set S : ℝ :=
      sSup ((fun y ↦ maxSingularValue (fderiv ℝ (gradient I) y)) '' Metric.ball 0 M)
    have hS_nonneg : 0 ≤ S := Real.sSup_nonneg fun y ⟨x, _, hx⟩ ↦ hx ▸ maxSingularValue_nonneg _
    have hpair : ∀ a₁ a₂ : LatticeSite 1, ρ a₁ - ρ a₂ = -hom1Slope ρ →
        ‖gradient I (u a₁ - u a₂) - gradient I (v a₁ - v a₂)‖ ≤ S * (2 * D) :=
      fun a₁ a₂ ha ↦
        ((convex_closedBall (0 : StateVec d) M).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := gradient I) (f' := fderiv ℝ (gradient I))
          (fun x _ ↦ (differentiable_gradient hI x).hasFDerivAt.hasFDerivWithinAt)
          (fun x hx ↦ (maxSingularValue_eq_opNorm _).symm ▸
            maxSingularValue_fderiv_gradient_le hI hM_pos hx)
          (norm_sub_mem_closedBall_of_mem_opClosedBall hR.le hv ha)
          (norm_sub_mem_closedBall_of_mem_opClosedBall hR.le hu ha)).trans
          (mul_le_mul_of_nonneg_left (by
            rw [show (u a₁ - u a₂) - (v a₁ - v a₂) = (u a₁ - v a₁) - (u a₂ - v a₂) by abel]
            exact (norm_sub_le _ _).trans (by linarith [hD_bound a₁, hD_bound a₂])) hS_nonneg)
    have hK_nonneg := variationalLipConst_nonneg I ρ R
    have hed : configEDist (variationalDiffOp I u) (variationalDiffOp I v) ≤
        ENNReal.ofReal (variationalLipConst I ρ R * D) := by
      refine (configEDist_le_ofReal_iff (mul_nonneg hK_nonneg ENNReal.toReal_nonneg)).mpr fun i ↦ ?_
      simp only [variationalDiffOp_apply]
      have h1 := hpair i (fun _ ↦ i 0 + 1) (hom1_sub_next ρ i)
      have h2 := hpair (fun _ ↦ i 0 - 1) i (hom1_prev_sub ρ i)
      rw [show (gradient I (u i - u (fun _ ↦ i 0 + 1)) -
            gradient I (u (fun _ ↦ i 0 - 1) - u i)) -
          (gradient I (v i - v (fun _ ↦ i 0 + 1)) -
            gradient I (v (fun _ ↦ i 0 - 1) - v i)) =
          (gradient I (u i - u (fun _ ↦ i 0 + 1)) -
            gradient I (v i - v (fun _ ↦ i 0 + 1))) -
          (gradient I (u (fun _ ↦ i 0 - 1) - u i) -
            gradient I (v (fun _ ↦ i 0 - 1) - v i)) by abel]
      have hM_eq : ‖ρ (fun _ ↦ 1)‖ + 2 * R = M := rfl
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq
        (by rw [variationalLipConst_def, hM_eq]; dsimp only [S, D]; rw [configDist_def]; ring))
    exact hed.trans_eq
      (by rw [ENNReal.ofReal_mul hK_nonneg, configEDist_ofReal_configDist huv_ne_top])

/-- Upper singular-value bound on the Hessian $\nabla^2 I(u_i - u_{i+1})$ along any configuration
$u$ within distance $r + R$ of $\rho$. -/
theorem maxSingularValue_hessian_le {d : ℕ} {I : StateVec d → ℝ}
    (hI : ContDiff ℝ 2 I) {ρ : LatticeSite 1 →+ StateVec d} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) {u : ℤ → StateVec d}
    (hu : configEDist (toConfig1 u) (⇑ρ) ≤ ENNReal.ofReal (r + R)) (i : ℤ) :
    maxSingularValue (fderiv ℝ (gradient I) (u i - u (i + 1))) ≤
      variationalLipConst I ρ (r + R) / 4 := by
  have hx_mem : u i - u (i + 1) ∈
      Metric.closedBall (0 : StateVec d) (‖ρ (fun _ ↦ 1)‖ + 2 * (r + R)) := by
    have hsub : u i - u (i + 1) =
        toConfig1 u (fun _ ↦ i) - toConfig1 u (fun _ ↦ (fun _ : Fin 1 ↦ i) 0 + 1) := by
      simp [toConfig1_apply]
    rw [hsub]
    exact norm_sub_mem_closedBall_of_mem_opClosedBall (add_pos hr hR).le
      ((mem_opClosedBall_iff).mpr hu) (hom1_sub_next ρ (fun _ ↦ i))
  have hle := maxSingularValue_fderiv_gradient_le hI (by positivity) hx_mem
  rw [variationalLipConst_def, mul_div_cancel_left₀ _ (by norm_num)]; exact hle

/-- Lower singular-value bound on the Hessian $\nabla^2 V(u_i)$ whenever $\nabla V$ satisfies the
Aubry criterion and every $u_i$ lies within distance $r$ of $O$. -/
theorem minSingularValue_hessian_ge {d : ℕ} (hd : 0 < d) {V : StateVec d → ℝ}
    (hV : ContDiff ℝ 2 V) {O : Set (StateVec d)} {R r m : ℝ}
    (hV_aubry : SatisfiesAubryCriterion (gradient V) O R r m)
    {u : ℤ → StateVec d} (hu : ∀ i : ℤ, ∃ z ∈ O, ‖u i - z‖ ≤ r) (i : ℤ) :
    m ≤ minSingularValue (fderiv ℝ (gradient V) (u i)) := by
  obtain ⟨z, hzO, huz⟩ := hu i
  refine le_minSingularValue_of_forall hd hV_aubry.m_pos.le fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv_ne; · simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let w : ℝ → StateVec d := fun s ↦ (1 - s) • u i + s • z
  have hw_interior : ∀ s ∈ Ioo (0 : ℝ) 1, m * ‖v‖ ≤ ‖fderiv ℝ (gradient V) (w s) v‖ := by
    rintro s ⟨hs0, hs1⟩
    have hwz_lt : ‖w s - z‖ < r := by
      have hwz_eq : w s - z = (1 - s) • (u i - z) := by dsimp only [w]; module
      rw [hwz_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1.le)]
      have h1 := mul_le_mul_of_nonneg_left huz (sub_nonneg.mpr hs1.le)
      have h2 := mul_lt_mul_of_pos_right (by linarith : 1 - s < 1) hV_aubry.r_pos; linarith
    have hws_cb : w s ∈ Metric.closedBall z r := Metric.mem_closedBall.mpr hwz_lt.le
    let δ : ℝ := (r - ‖w s - z‖) / ‖v‖
    have hslope_le : ∀ t ∈ Ioo (0 : ℝ) δ,
        m * ‖v‖ ≤ ‖t⁻¹ • (gradient V (w s + t • v) - gradient V (w s))‖ := by
      rintro t ⟨ht0, htδ⟩
      have hwt_cb : w s + t • v ∈ Metric.closedBall z r := by
        rw [Metric.mem_closedBall, dist_eq_norm, show (w s + t • v) - z = (w s - z) + t • v by abel]
        have htv : t * ‖v‖ < r - ‖w s - z‖ := (lt_div_iff₀ hv_pos).mp htδ
        exact (norm_add_le _ _).trans
          ((add_le_add le_rfl (by rw [norm_smul, Real.norm_of_nonneg ht0.le])).trans (by linarith))
      have hcoerc := hV_aubry.coercive_on_balls z hzO (w s + t • v) hwt_cb (w s) hws_cb
      rw [show (w s + t • v) - w s = t • v by abel, norm_smul, Real.norm_of_nonneg ht0.le] at hcoerc
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht0).le]
      calc m * ‖v‖ = t⁻¹ * (m * (t * ‖v‖)) := by field_simp [ht0.ne']
        _ ≤ t⁻¹ * ‖gradient V (w s + t • v) - gradient V (w s)‖ :=
            mul_le_mul_of_nonneg_left hcoerc (inv_pos.mpr ht0).le
    have hderiv : HasDerivAt (fun t : ℝ ↦ gradient V (w s + t • v))
        (fderiv ℝ (gradient V) (w s) v) 0 := by
      have h1 : HasFDerivAt (gradient V) (fderiv ℝ (gradient V) (w s)) (w s + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact (differentiable_gradient hV (w s)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ w s + t • v) ((1 : ℝ) • v) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (w s)
      rw [one_smul] at h2
      exact h1.comp_hasDerivAt 0 h2
    have hslope_tend :
        Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (gradient V (w s + t • v) - gradient V (w s))‖)
          (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ (gradient V) (w s) v‖) := by
      refine hderiv.tendsto_slope_zero_right.norm.congr'
        (eventually_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
      simp only [zero_add, zero_smul, add_zero]
    exact ge_of_tendsto hslope_tend
      (eventually_of_mem (Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hwz_lt) hv_pos)) hslope_le)
  have hw_cont : Continuous w :=
    ((continuous_const.sub continuous_id).smul (continuous_const (y := u i))).add
      (continuous_id.smul (continuous_const (y := z)))
  have hw_lim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (u i)) := by
    have hw0 : w 0 = u i := by dsimp only [w]; rw [sub_zero, one_smul, zero_smul, add_zero]
    exact hw0 ▸ (hw_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hnorm_cont : Continuous (fun x : StateVec d ↦ ‖fderiv ℝ (gradient V) x v‖) :=
    ((ContinuousLinearMap.apply ℝ (StateVec d) v).continuous.comp
      (continuous_fderiv_gradient hV)).norm
  exact ge_of_tendsto (hnorm_cont.continuousAt.tendsto.comp hw_lim)
    (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hw_interior)

private lemma cone_step_of_linearized {d : ℕ}
    (A₁ A₂ B : StateVec d →L[ℝ] StateVec d) (x₀ x₁ x₂ : StateVec d)
    {K lam m b α μ : ℝ} (hlin : A₁ (x₁ - x₂) + A₂ (x₁ - x₀) + lam • B x₁ = 0)
    (hA₁ : maxSingularValue A₁ ≤ K / 4) (hA₂ : maxSingularValue A₂ ≤ K / 4)
    (hB : m * ‖x₁‖ ≤ ‖B x₁‖) (hK : 0 ≤ K) (hlam : 0 < lam) (hm : 0 < m)
    (hlam_m : (K / 4) * (2 + b) ≤ lam * m) (hα : 0 < α) (hμ : 1 < μ)
    (hαμ : α * μ = 1) (hbα : b - α = μ) (hcone : ‖x₀‖ ≤ α * ‖x₁‖) :
    ‖x₁‖ ≤ α * ‖x₂‖ ∧ μ * √(‖x₀‖ ^ 2 + ‖x₁‖ ^ 2) ≤ √(‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
  have hlamB : lam * m * ‖x₁‖ ≤ ‖lam • B x₁‖ := by
    rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left hB hlam.le
  have hx₁_le : ‖x₁‖ ≤ α * ‖x₂‖ := by
    rcases eq_or_lt_of_le hK with rfl | hK_pos
    · have h1 : A₁ (x₁ - x₂) = 0 := norm_le_zero_iff.mp ((norm_apply_le_maxSingularValue A₁ _).trans
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)))
      have h2 : A₂ (x₁ - x₀) = 0 := norm_le_zero_iff.mp ((norm_apply_le_maxSingularValue A₂ _).trans
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)))
      rw [h1, h2, zero_add, zero_add, smul_eq_zero] at hlin
      have hx₁0 : x₁ = 0 := hlin.elim (fun h ↦ absurd h hlam.ne')
        (fun h ↦ norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right (by simpa [h] using hB) hm))
      rw [hx₁0, norm_zero]; exact mul_nonneg hα.le (norm_nonneg _)
    · have heq : A₁ x₂ = lam • B x₁ + (A₂ (x₁ - x₀) + A₁ x₁) := by
        rw [map_sub] at hlin
        calc A₁ x₂ = (A₁ x₁ - A₁ x₂ + A₂ (x₁ - x₀) + lam • B x₁) + A₁ x₂ := by rw [hlin, zero_add]
          _ = lam • B x₁ + (A₂ (x₁ - x₀) + A₁ x₁) := by abel
      have hupper : ‖A₁ x₂‖ ≤ (K / 4) * ‖x₂‖ := (norm_apply_le_maxSingularValue A₁ x₂).trans
        (mul_le_mul_of_nonneg_right hA₁ (norm_nonneg _))
      have hsub_ub : ‖A₂ (x₁ - x₀) + A₁ x₁‖ ≤ (K / 4) * (2 + α) * ‖x₁‖ := by
        have ha2 : ‖x₁ - x₀‖ ≤ (1 + α) * ‖x₁‖ :=
          (norm_sub_le _ _).trans ((add_le_add le_rfl hcone).trans_eq (by ring))
        have h1 := ((norm_apply_le_maxSingularValue A₂ _).trans
          (mul_le_mul_of_nonneg_right hA₂ (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left ha2 (by positivity))
        have h2 := (norm_apply_le_maxSingularValue A₁ x₁).trans
          (mul_le_mul_of_nonneg_right hA₁ (norm_nonneg _))
        exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      have hlower : (K / 4) * μ * ‖x₁‖ ≤ ‖A₁ x₂‖ := by
        rw [heq, ← sub_neg_eq_add]
        have htri := norm_sub_norm_le (lam • B x₁) (-(A₂ (x₁ - x₀) + A₁ x₁)); rw [norm_neg] at htri
        calc (K / 4) * μ * ‖x₁‖
            = (K / 4) * (2 + b) * ‖x₁‖ - (K / 4) * (2 + α) * ‖x₁‖ := by rw [← hbα]; ring
          _ ≤ lam * m * ‖x₁‖ - (K / 4) * (2 + α) * ‖x₁‖ :=
              sub_le_sub_right (mul_le_mul_of_nonneg_right hlam_m (norm_nonneg _)) _
          _ ≤ ‖lam • B x₁‖ - ‖A₂ (x₁ - x₀) + A₁ x₁‖ := sub_le_sub hlamB hsub_ub
          _ ≤ _ := htri
      have hμ_le : μ * ‖x₁‖ ≤ ‖x₂‖ :=
        le_of_mul_le_mul_left (by simpa only [mul_assoc] using hlower.trans hupper) (by positivity)
      calc ‖x₁‖ = α * (μ * ‖x₁‖) := by rw [← mul_assoc, hαμ, one_mul]
        _ ≤ α * ‖x₂‖ := mul_le_mul_of_nonneg_left hμ_le hα.le
  refine ⟨hx₁_le, ?_⟩; have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have h10 : μ * ‖x₀‖ ≤ ‖x₁‖ := (mul_le_mul_of_nonneg_left hcone hμ_pos.le).trans_eq
    (by rw [← mul_assoc, mul_comm μ α, hαμ]; ring)
  have h21 : μ * ‖x₁‖ ≤ ‖x₂‖ := (mul_le_mul_of_nonneg_left hx₁_le hμ_pos.le).trans_eq
    (by rw [← mul_assoc, mul_comm μ α, hαμ]; ring)
  have hsqrt := Real.sqrt_le_sqrt (by
    calc μ ^ 2 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2) = (μ * ‖x₀‖) ^ 2 + (μ * ‖x₁‖) ^ 2 := by ring
      _ ≤ ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := add_le_add
          (pow_le_pow_left₀ (mul_nonneg hμ_pos.le (norm_nonneg _)) h10 2)
          (pow_le_pow_left₀ (mul_nonneg hμ_pos.le (norm_nonneg _)) h21 2))
  rwa [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ_pos.le] at hsqrt

/-- **Hyperbolicity of anti-integrable equilibria**: if $I, V \in C^2(\mathbb{R}^d; \mathbb{R})$,
$\nabla V$ satisfies the Aubry criterion with parameters $(O, R, r, m)$, $\rho \in
\mathrm{Hom}(\mathbb{Z}^1, \mathbb{R}^d)$, $\lambda \ge \frac{r + R}{rm} K(\rho, r + R)$ with
$\lambda > 0$, and $u : \mathbb{Z} \to \mathbb{R}^d$ is an equilibrium configuration satisfying
$\sup_{i \in \mathbb{Z}} \inf_{z \in O} \|u_i - z\| \le r$ and $d(u, \rho) \le r + R$, then $u$
is hyperbolic. -/
theorem hyperbolic_of_antiIntegrable {d : ℕ} (hd : 0 < d) {I V : StateVec d → ℝ}
    (hI : ContDiff ℝ 2 I) (hV : ContDiff ℝ 2 V) {O : Set (StateVec d)} {R r m : ℝ}
    (hV_aubry : SatisfiesAubryCriterion (gradient V) O R r m)
    (ρ : LatticeSite 1 →+ StateVec d) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_bound : ((r + R) / (r * m)) * variationalLipConst I ρ (r + R) ≤ lam)
    {u : ℤ → StateVec d} (hu_eq : IsEquilibrium I V lam u)
    (hu_close : ∀ i : ℤ, ∃ z ∈ O, ‖u i - z‖ ≤ r)
    (hu_dist : configEDist (toConfig1 u) (⇑ρ) ≤ ENNReal.ofReal (r + R)) :
    IsHyperbolicEquilibrium I V lam u := by
  refine ⟨hu_eq, ?_⟩
  have hr_pos := hV_aubry.r_pos; have hR_pos := hV_aubry.R_pos; have hm_pos := hV_aubry.m_pos
  set b : ℝ := 2 + 4 * R / r; have hb_gt : 2 < b := by linarith [show 0 < 4 * R / r by positivity]
  set disc : ℝ := b ^ 2 - 4; have hdisc_pos : 0 < disc := by nlinarith
  set sdisc : ℝ := √disc; have hsdisc_sq : sdisc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hsdisc_lt_b : sdisc < b :=
    (abs_lt_of_sq_lt_sq' (by linarith : sdisc ^ 2 < b ^ 2) (by positivity)).2
  have hb_sub_lt_sdisc : b - 2 < sdisc :=
    (abs_lt_of_sq_lt_sq' (by rw [hsdisc_sq]; nlinarith : (b - 2) ^ 2 < sdisc ^ 2)
      (Real.sqrt_nonneg _)).2
  set α : ℝ := (b - sdisc) / 2; set μ : ℝ := (b + sdisc) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt_one : α < 1 := by dsimp only [α]; linarith
  have hαμ : α * μ = 1 := by calc α * μ = (b ^ 2 - sdisc ^ 2) / 4 := by ring
    _ = 1 := by rw [hsdisc_sq]; ring
  have hμ_gt_one : 1 < μ :=
    lt_of_mul_lt_mul_left (by rw [mul_one, hαμ]; exact hα_lt_one : α * 1 < α * μ) hα_pos.le
  have hb_sub_α : b - α = μ := by dsimp only [α, μ]; ring
  refine ⟨μ, α, α, hμ_gt_one, hα_pos, hα_lt_one, hα_pos, hα_lt_one,
    fun i ξ_prev ξ_curr ξ_next hlin ↦ ?_⟩
  rw [isLinearizedAt_iff] at hlin
  set K : ℝ := variationalLipConst I ρ (r + R)
  have hK_nonneg : 0 ≤ variationalLipConst I ρ (r + R) := variationalLipConst_nonneg I ρ (r + R)
  have hI_next := maxSingularValue_hessian_le hI hr_pos hR_pos hu_dist i
  have hI_prev : maxSingularValue (fderiv ℝ (gradient I) (u (i - 1) - u i)) ≤ K / 4 := by
    have h := maxSingularValue_hessian_le hI hr_pos hR_pos hu_dist (i - 1)
    rwa [sub_add_cancel] at h
  have hV_norm : m * ‖ξ_curr‖ ≤ ‖fderiv ℝ (gradient V) (u i) ξ_curr‖ :=
    (mul_le_mul_of_nonneg_right (minSingularValue_hessian_ge hd hV hV_aubry hu_close i)
      (norm_nonneg _)).trans (minSingularValue_mul_norm_le hd _ ξ_curr)
  have hlam_m_ge : (K / 4) * (2 + b) ≤ lam * m := by
    have hid1 : ((r + R) / (r * m)) * K * m = (K / 4) * (2 + b) := by
      dsimp only [b]; field_simp [hr_pos.ne', hm_pos.ne']; ring
    exact hid1 ▸ mul_le_mul_of_nonneg_right hlam_bound hm_pos.le
  have hlin_fwd : fderiv ℝ (gradient I) (u i - u (i + 1)) (ξ_curr - ξ_next) +
      fderiv ℝ (gradient I) (u (i - 1) - u i) (ξ_curr - ξ_prev) +
      lam • fderiv ℝ (gradient V) (u i) ξ_curr = 0 := by
    rw [show ξ_curr - ξ_prev = -(ξ_prev - ξ_curr) by abel, map_neg, ← sub_eq_add_neg]; exact hlin
  have hlin_bwd : fderiv ℝ (gradient I) (u (i - 1) - u i) (ξ_curr - ξ_prev) +
      fderiv ℝ (gradient I) (u i - u (i + 1)) (ξ_curr - ξ_next) +
      lam • fderiv ℝ (gradient V) (u i) ξ_curr = 0 := by
    rw [add_comm (fderiv ℝ (gradient I) (u (i - 1) - u i) _)]; exact hlin_fwd
  exact ⟨cone_step_of_linearized _ _ _ ξ_prev ξ_curr ξ_next hlin_fwd hI_next hI_prev hV_norm
      hK_nonneg hlam_pos hm_pos hlam_m_ge hα_pos hμ_gt_one hαμ hb_sub_α,
    fun h ↦ by
      obtain ⟨h1, h2⟩ := cone_step_of_linearized _ _ _ ξ_next ξ_curr ξ_prev hlin_bwd hI_prev hI_next
        hV_norm hK_nonneg hlam_pos hm_pos hlam_m_ge hα_pos hμ_gt_one hαμ hb_sub_α h
      rw [add_comm (‖ξ_next‖ ^ 2) (‖ξ_curr‖ ^ 2), add_comm (‖ξ_curr‖ ^ 2) (‖ξ_prev‖ ^ 2)] at h2
      exact ⟨h1, h2⟩⟩

end VariationalOperatorAndConeEstimates

end Papers.arxiv_2501_12142
