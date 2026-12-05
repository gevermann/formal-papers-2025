module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Bordyuh, Djork-Arné Clevert, Marco
   Bertolini, "Exact Solutions to the Quantum Schrödinger Bridge Problem", arXiv:2509.25980
   (v1), https://arxiv.org/abs/2509.25980. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ReversibleDiffusion.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# From Classical to Quantum Schrödinger Bridge: Bohm Potential and Quantum Hamilton–Jacobi

Formalization under standard Lean axioms of the foundational theory of the Quantum Schrödinger
Bridge Problem (QSBP), the Guerra–Morato Lagrangian, the Bohm potential, and the pointwise
Euler–Lagrange first variation on `EuclideanSpace ℝ (Fin d)` (Sections 2.1–2.2 and Appendix A of
`arXiv:2509.25980v1`; see `Papers.arxiv_2509_25980.SchrodingerEquiv` for the Madelung
wavefunction, time-dependent Schrödinger equivalence, and spacetime integral derivations):

1. **Velocities, Continuity / Fokker–Planck Equation, and Guerra–Morato Lagrangian**:
   Score vector field `logGrad`, reverse drift `reverseDrift`, osmotic velocity `osmoticVelocity`,
   drift velocity `driftVelocity`, velocity decomposition identities, Fokker–Planck divergence
   identities `eucDiv_smul_osmoticVelocity` and `fokkerPlanck_rhs_eq_neg_eucDiv_driftVelocity`, and
   Lagrangian densities `kineticIntegrand`, `gsbpIntegrand`, `qsbForwardIntegrand`, and
   `qsbReducedIntegrand`.
2. **Bohm Potential, Appendix A Variational Derivation, and Quantum Hamilton–Jacobi Stationarity**:
   Square-root Bohm potential `bohmPotentialSqrt`, logarithmic Bohm potential `bohmPotential`,
   their equivalence `bohmPotentialSqrt_eq_bohmPotential`, Lagrange-multiplier integrand
   `qsbLagrangeMultiplierIntegrand`, constrained Guerra–Morato integrand `qsbConstrainedIntegrand`,
   spacetime integration-by-parts identity
   `qsbLagrangeMultiplier_eq_constrained_add_deriv_add_eucDiv`, optimal forward drift
   `optimalForwardDrift`, pointwise quadratic completion and unique minimization
   `qsbConstrainedIntegrand_eq_opt_add_norm_sq` and `isMin_qsbConstrainedIntegrand_iff`, divergence
   identity `eucDiv_smul_logGrad`, Euler–Lagrange first variation
   `hasDerivAt_qsbStationaryIntegrand_perturbation`, and quantum Hamilton–Jacobi predicate
   `SatisfiesQuantumHJ`.

## Main declarations

* `Papers.arxiv_2509_25980.logGrad`, `Papers.arxiv_2509_25980.reverseDrift`,
  `Papers.arxiv_2509_25980.osmoticVelocity`, `Papers.arxiv_2509_25980.driftVelocity`,
  `Papers.arxiv_2509_25980.eucDiv_smul_osmoticVelocity`,
  `Papers.arxiv_2509_25980.fokkerPlanck_rhs_eq_neg_eucDiv_driftVelocity`.
* `Papers.arxiv_2509_25980.kineticIntegrand`, `Papers.arxiv_2509_25980.gsbpIntegrand`,
  `Papers.arxiv_2509_25980.qsbForwardIntegrand`, `Papers.arxiv_2509_25980.qsbReducedIntegrand`,
  `Papers.arxiv_2509_25980.qsbForwardIntegrand_eq_qsbReducedIntegrand_add_eucDiv`,
  `Papers.arxiv_2509_25980.qsbReducedIntegrand_eq_half_norm_sq_sub`.
* `Papers.arxiv_2509_25980.bohmPotentialSqrt`, `Papers.arxiv_2509_25980.bohmPotential`,
  `Papers.arxiv_2509_25980.bohmPotentialSqrt_eq_bohmPotential`,
  `Papers.arxiv_2509_25980.qsbLagrangeMultiplierIntegrand`,
  `Papers.arxiv_2509_25980.qsbConstrainedIntegrand`,
  `Papers.arxiv_2509_25980.qsbLagrangeMultiplier_eq_constrained_add_deriv_add_eucDiv`,
  `Papers.arxiv_2509_25980.optimalForwardDrift`,
  `Papers.arxiv_2509_25980.qsbConstrainedIntegrand_eq_opt_add_norm_sq`,
  `Papers.arxiv_2509_25980.isMin_qsbConstrainedIntegrand_iff`,
  `Papers.arxiv_2509_25980.hasDerivAt_qsbStationaryIntegrand_perturbation`,
  `Papers.arxiv_2509_25980.SatisfiesQuantumHJ`.

## Source correspondence

`main_text_arxiv.tex`:
* Section 2:
  * Equations (2)–(5): `reverseDrift`, `osmoticVelocity`, `driftVelocity`,
    `kineticIntegrand`, `gsbpIntegrand`, `eucDiv_smul_osmoticVelocity`,
    `fokkerPlanck_rhs_eq_neg_eucDiv_driftVelocity`.
  * Section 2.1, Definition 1: `qsbForwardIntegrand`,
    `qsbReducedIntegrand`, `qsbForwardIntegrand_eq_qsbReducedIntegrand_add_eucDiv`,
    `qsbReducedIntegrand_eq_half_norm_sq_sub`.
  * Section 2.2 & Appendix A, Proposition 2 / Proposition 5: `bohmPotentialSqrt`, `bohmPotential`,
    `bohmPotentialSqrt_eq_bohmPotential`, `qsbLagrangeMultiplierIntegrand`,
    `qsbConstrainedIntegrand`, `qsbLagrangeMultiplier_eq_constrained_add_deriv_add_eucDiv`,
    `optimalForwardDrift`, `qsbConstrainedIntegrand_eq_opt_add_norm_sq`,
    `isMin_qsbConstrainedIntegrand_iff`, `eucDiv_smul_logGrad`,
    `hasDerivAt_qsbStationaryIntegrand_perturbation`, `SatisfiesQuantumHJ`.

## Formalization notes

None. In Definition 1, the divergence term in the Guerra–Morato Lagrangian is
written without the factor $\beta(t)$ that appears consistently in Table 1 and in the Appendix A
proof (line 644); `qsbForwardIntegrand` includes the diffusivity factor $\beta$ matching Table 1
and Appendix A.
-/

public section

noncomputable section

open Filter ProbabilityTheory Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2509_25980

variable {d : ℕ}

/-! ### 1. Velocities, Continuity / Fokker–Planck Equation, and Guerra–Morato Lagrangian -/

/-- Score vector field $\nabla \log p(x)$ of a density $p$ on `EuclideanSpace ℝ (Fin d)`. -/
def logGrad (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  eucGrad (fun y ↦ Real.log (p y)) x

/-- Definitional unfolding of `logGrad`. -/
theorem logGrad_def (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    logGrad p = fun x ↦ eucGrad (fun y ↦ Real.log (p y)) x := by rfl

/-- Pointwise evaluation of `logGrad`. -/
@[simp, grind =]
theorem logGrad_apply (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logGrad p x = eucGrad (fun y ↦ Real.log (p y)) x := by rfl

/-- For a differentiable density $p$ with $p(x) \neq 0$, the score satisfies
$\nabla \log p(x) = p(x)^{-1} \nabla p(x)$. -/
theorem logGrad_eq_inv_smul_eucGrad {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp_ne : p x ≠ 0) (hp_diff : DifferentiableAt ℝ p x) :
    logGrad p x = (p x)⁻¹ • eucGrad p x := by
  rw [logGrad_apply, eucGrad_comp_scalar (Real.differentiableAt_log hp_ne) hp_diff, Real.deriv_log]

/-- For a differentiable positive density $p$, $p(x) \nabla \log p(x) = \nabla p(x)$. -/
theorem smul_logGrad_eq_eucGrad {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp_pos : 0 < p x) (hp_diff : DifferentiableAt ℝ p x) :
    p x • logGrad p x = eucGrad p x := by
  rw [logGrad_eq_inv_smul_eucGrad hp_pos.ne' hp_diff, smul_smul, mul_inv_cancel₀ hp_pos.ne',
    one_smul]

/-- Reverse-time drift $\mathbf{b}_-(x) = \mathbf{b}_+(x) - 2\beta \nabla \log p(x)$ of a
diffusion with forward drift $\mathbf{b}_+$, diffusivity $\beta$, and marginal density $p$. -/
def reverseDrift (β : ℝ) (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  bPlus x - (2 * β) • logGrad p x

/-- Definitional unfolding of `reverseDrift`. -/
theorem reverseDrift_def (β : ℝ) (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    reverseDrift β bPlus p = fun x ↦ bPlus x - (2 * β) • logGrad p x := by rfl

/-- Pointwise evaluation of `reverseDrift`. -/
@[simp, grind =]
theorem reverseDrift_apply (β : ℝ) (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reverseDrift β bPlus p x = bPlus x - (2 * β) • logGrad p x := by rfl

/-- Osmotic velocity $\mathbf{u}(x) = \beta \nabla \log p(x)$. -/
def osmoticVelocity (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  β • logGrad p x

/-- Definitional unfolding of `osmoticVelocity`. -/
theorem osmoticVelocity_def (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    osmoticVelocity β p = fun x ↦ β • logGrad p x := by rfl

/-- Pointwise evaluation of `osmoticVelocity`. -/
@[simp, grind =]
theorem osmoticVelocity_apply (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    osmoticVelocity β p x = β • logGrad p x := by rfl

/-- Current (drift) velocity $\mathbf{v}(x) = \mathbf{b}_+(x) - \beta \nabla \log p(x)$. -/
def driftVelocity (β : ℝ) (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  bPlus x - osmoticVelocity β p x

/-- Definitional unfolding of `driftVelocity`. -/
theorem driftVelocity_def (β : ℝ) (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    driftVelocity β bPlus p = fun x ↦ bPlus x - osmoticVelocity β p x := by rfl

/-- Pointwise evaluation of `driftVelocity`. -/
@[simp, grind =]
theorem driftVelocity_apply (β : ℝ) (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    driftVelocity β bPlus p x = bPlus x - osmoticVelocity β p x := by rfl

/-- Nelson's drift velocity equals the half-sum $\frac{1}{2}(\mathbf{b}_+ + \mathbf{b}_-)$. -/
theorem driftVelocity_eq_half_add (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    driftVelocity β bPlus p x = (2 : ℝ)⁻¹ • (bPlus x + reverseDrift β bPlus p x) := by
  ext i
  simp only [driftVelocity_apply, osmoticVelocity_apply, reverseDrift_apply, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Nelson's osmotic velocity equals the half-difference
$\frac{1}{2}(\mathbf{b}_+ - \mathbf{b}_-)$. -/
theorem osmoticVelocity_eq_half_sub (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    osmoticVelocity β p x = (2 : ℝ)⁻¹ • (bPlus x - reverseDrift β bPlus p x) := by
  ext i
  simp only [osmoticVelocity_apply, reverseDrift_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Decomposition of the forward drift $\mathbf{b}_+ = \mathbf{v} + \mathbf{u}$. -/
theorem bPlus_eq_driftVelocity_add_osmoticVelocity (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bPlus x = driftVelocity β bPlus p x + osmoticVelocity β p x := by
  simp [driftVelocity_apply]

/-- Decomposition of the reverse drift $\mathbf{b}_- = \mathbf{v} - \mathbf{u}$. -/
theorem reverseDrift_eq_driftVelocity_sub_osmoticVelocity (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reverseDrift β bPlus p x = driftVelocity β bPlus p x - osmoticVelocity β p x := by
  ext i
  simp only [reverseDrift_apply, driftVelocity_apply, osmoticVelocity_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_proj (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)
  rwa [EuclideanSpace.coe_proj] at h

private lemma differentiableAt_coord {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ F y i) x :=
  (hasFDerivAt_proj i (F x)).differentiableAt.comp x hF

private lemma eucPartial_sub {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    eucPartial i (fun y ↦ u y - v y) x = eucPartial i u x - eucPartial i v x := by
  have h := (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv
  change fderiv ℝ (u - v) x (EuclideanSpace.single i 1) = _
  rw [h]; simp [eucPartial_apply]

private lemma eucDiv_sub {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hG : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ G y i) x) :
    eucDiv (fun y ↦ F y - G y) x = eucDiv F x - eucDiv G x := by
  simp only [eucDiv_apply, PiLp.sub_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ eucPartial_sub i (hF i) (hG i)

/-- For a $C^2$ strictly positive density $p$, the divergence of $p \mathbf{u}$ equals
$\beta \Delta p$. -/
theorem eucDiv_smul_osmoticVelocity (β : ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hp_pos : ∀ y, 0 < p y) (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv (fun y ↦ p y • osmoticVelocity β p y) x = β * eucLaplacian p x := by
  have hfun : (fun y ↦ p y • osmoticVelocity β p y) = fun y ↦ β • eucGrad p y := by
    ext y i
    have hd : DifferentiableAt ℝ p y := (hp.contDiffAt (x := y)).differentiableAt (by norm_num)
    rw [osmoticVelocity_apply, smul_comm, smul_logGrad_eq_eucGrad (hp_pos y) hd]
  have hgrad_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ eucGrad p y i) x := fun i ↦ by
    have heq : (fun y ↦ eucGrad p y i) = eucPartial i p := funext fun y ↦ eucGrad_coord p y i
    rw [heq]
    exact ((contDiff_one_eucPartial hp i).contDiffAt (x := x)).differentiableAt one_ne_zero
  rw [hfun, eucDiv_smul (differentiableAt_const β) hgrad_diff, eucGrad_const, inner_zero_left,
    zero_add, eucLaplacian_eq_eucDiv_eucGrad]

/-- Equivalence between the Fokker–Planck right-hand side $-\nabla \cdot (p \mathbf{b}_+) +
\beta \Delta p$ and the continuity right-hand side $-\nabla \cdot (p \mathbf{v})$. -/
theorem fokkerPlanck_rhs_eq_neg_eucDiv_driftVelocity (β : ℝ)
    {bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiff ℝ 2 p) (hp_pos : ∀ y, 0 < p y) (hb : DifferentiableAt ℝ bPlus x) :
    -eucDiv (fun y ↦ p y • bPlus y) x + β * eucLaplacian p x =
      -eucDiv (fun y ↦ p y • driftVelocity β bPlus p y) x := by
  have hp_diff : DifferentiableAt ℝ p x := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (p y • bPlus y) i) x := fun i ↦
    hp_diff.fun_mul (differentiableAt_coord hb i)
  have hG : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (p y • osmoticVelocity β p y) i) x :=
      fun i ↦ by
    have heq : (fun y ↦ (p y • osmoticVelocity β p y) i) = fun y ↦ β * eucPartial i p y := by
      ext y
      have hd : DifferentiableAt ℝ p y := (hp.contDiffAt (x := y)).differentiableAt (by norm_num)
      rw [osmoticVelocity_apply, smul_comm, smul_logGrad_eq_eucGrad (hp_pos y) hd,
        PiLp.smul_apply, smul_eq_mul, eucGrad_coord]
    rw [heq]
    exact (differentiableAt_const β).fun_mul
      (((contDiff_one_eucPartial hp i).contDiffAt (x := x)).differentiableAt one_ne_zero)
  have hsub : (fun y ↦ p y • driftVelocity β bPlus p y) =
      fun y ↦ p y • bPlus y - p y • osmoticVelocity β p y := by
    ext y i; simp [driftVelocity_apply, smul_sub]
  rw [hsub, eucDiv_sub hF hG, eucDiv_smul_osmoticVelocity β hp hp_pos x]
  ring

/-- Classical Schrödinger Bridge kinetic energy integrand
$\frac{1}{2} \|\mathbf{b}_+(x)\|^2 p(x)$. -/
def kineticIntegrand (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ‖bPlus x‖ ^ 2 * p x

/-- Definitional unfolding of `kineticIntegrand`. -/
theorem kineticIntegrand_def (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    kineticIntegrand bPlus p = fun x ↦ (1 / 2) * ‖bPlus x‖ ^ 2 * p x := by rfl

/-- Pointwise evaluation of `kineticIntegrand`. -/
@[simp, grind =]
theorem kineticIntegrand_apply (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kineticIntegrand bPlus p x = (1 / 2) * ‖bPlus x‖ ^ 2 * p x := by rfl

/-- Generalized Schrödinger Bridge Lagrangian integrand
$\left(\frac{1}{2} \|\mathbf{b}_+(x)\|^2 + V(x)\right) p(x)$ with external potential $V$. -/
def gsbpIntegrand (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((1 / 2) * ‖bPlus x‖ ^ 2 + V x) * p x

/-- Definitional unfolding of `gsbpIntegrand`. -/
theorem gsbpIntegrand_def (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    gsbpIntegrand V bPlus p = fun x ↦ ((1 / 2) * ‖bPlus x‖ ^ 2 + V x) * p x := by rfl

/-- Pointwise evaluation of `gsbpIntegrand`. -/
@[simp, grind =]
theorem gsbpIntegrand_apply (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gsbpIntegrand V bPlus p x = ((1 / 2) * ‖bPlus x‖ ^ 2 + V x) * p x := by rfl

/-- Forward Guerra–Morato / Quantum Schrödinger Bridge Lagrangian integrand
$\left(\frac{1}{2} \|\mathbf{b}_+(x)\|^2 + \beta \nabla \cdot \mathbf{b}_+(x)\right) p(x)$. -/
def qsbForwardIntegrand (β : ℝ) (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((1 / 2) * ‖bPlus x‖ ^ 2 + β * eucDiv bPlus x) * p x

/-- Definitional unfolding of `qsbForwardIntegrand`. -/
theorem qsbForwardIntegrand_def (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    qsbForwardIntegrand β bPlus p =
      fun x ↦ ((1 / 2) * ‖bPlus x‖ ^ 2 + β * eucDiv bPlus x) * p x := by rfl

/-- Pointwise evaluation of `qsbForwardIntegrand`. -/
@[simp, grind =]
theorem qsbForwardIntegrand_apply (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbForwardIntegrand β bPlus p x =
      ((1 / 2) * ‖bPlus x‖ ^ 2 + β * eucDiv bPlus x) * p x := by rfl

/-- Reduced Guerra–Morato Lagrangian integrand
$\left(\frac{1}{2} \|\mathbf{b}_+(x)\|^2 -
\beta \langle \mathbf{b}_+(x), \nabla \log p(x) \rangle\right) p(x)$
obtained after integrating the divergence term by parts against $p$. -/
def qsbReducedIntegrand (β : ℝ) (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((1 / 2) * ‖bPlus x‖ ^ 2 - β * ⟪bPlus x, logGrad p x⟫) * p x

/-- Definitional unfolding of `qsbReducedIntegrand`. -/
theorem qsbReducedIntegrand_def (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    qsbReducedIntegrand β bPlus p =
      fun x ↦ ((1 / 2) * ‖bPlus x‖ ^ 2 - β * ⟪bPlus x, logGrad p x⟫) * p x := by rfl

/-- Pointwise evaluation of `qsbReducedIntegrand`. -/
@[simp, grind =]
theorem qsbReducedIntegrand_apply (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbReducedIntegrand β bPlus p x =
      ((1 / 2) * ‖bPlus x‖ ^ 2 - β * ⟪bPlus x, logGrad p x⟫) * p x := by rfl

/-- Pointwise divergence relation between `qsbForwardIntegrand` and `qsbReducedIntegrand`:
they differ by the exact divergence $\beta \nabla \cdot (p \mathbf{b}_+)$. -/
theorem qsbForwardIntegrand_eq_qsbReducedIntegrand_add_eucDiv (β : ℝ)
    {bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp_pos : 0 < p x) (hp_diff : DifferentiableAt ℝ p x) (hb_diff : DifferentiableAt ℝ bPlus x) :
    qsbForwardIntegrand β bPlus p x =
      qsbReducedIntegrand β bPlus p x + β * eucDiv (fun y ↦ p y • bPlus y) x := by
  rw [qsbForwardIntegrand_apply, qsbReducedIntegrand_apply,
    eucDiv_smul hp_diff (differentiableAt_coord hb_diff),
    ← smul_logGrad_eq_eucGrad hp_pos hp_diff, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm (logGrad p x) (bPlus x)]
  ring

/-- The reduced Guerra–Morato Lagrangian density equals the difference between the drift kinetic
energy and the osmotic kinetic energy:
$\frac{1}{2}\left(\|\mathbf{v}(x)\|^2 - \|\mathbf{u}(x)\|^2\right) p(x)$. -/
theorem qsbReducedIntegrand_eq_half_norm_sq_sub (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbReducedIntegrand β bPlus p x =
      (1 / 2) * (‖driftVelocity β bPlus p x‖ ^ 2 - ‖osmoticVelocity β p x‖ ^ 2) * p x := by
  rw [qsbReducedIntegrand_apply, driftVelocity_apply, norm_sub_sq_real, osmoticVelocity_apply,
    inner_smul_right]
  ring

/-! ### 2. Bohm Potential and Quantum Hamilton–Jacobi Stationarity -/

/-- Bohm potential (quantum potential) in square-root amplitude form:
$Q(x) = -2\beta^2 \frac{\Delta \sqrt{p(x)}}{\sqrt{p(x)}}$. -/
def bohmPotentialSqrt (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -2 * β ^ 2 * (eucLaplacian (fun y ↦ √(p y)) x / √(p x))

/-- Definitional unfolding of `bohmPotentialSqrt`. -/
theorem bohmPotentialSqrt_def (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    bohmPotentialSqrt β p =
      fun x ↦ -2 * β ^ 2 * (eucLaplacian (fun y ↦ √(p y)) x / √(p x)) := by rfl

/-- Pointwise evaluation of `bohmPotentialSqrt`. -/
@[simp, grind =]
theorem bohmPotentialSqrt_apply (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bohmPotentialSqrt β p x = -2 * β ^ 2 * (eucLaplacian (fun y ↦ √(p y)) x / √(p x)) := by rfl

/-- Bohm potential (quantum potential) in logarithmic score form:
$Q(x) = -\beta^2 \left(\Delta \log p(x) + \frac{1}{2} \|\nabla \log p(x)\|^2\right)$. -/
def bohmPotential (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -β ^ 2 * (eucLaplacian (fun y ↦ Real.log (p y)) x + (1 / 2) * ‖logGrad p x‖ ^ 2)

/-- Definitional unfolding of `bohmPotential`. -/
theorem bohmPotential_def (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    bohmPotential β p =
      fun x ↦
        -β ^ 2 * (eucLaplacian (fun y ↦ Real.log (p y)) x + (1 / 2) * ‖logGrad p x‖ ^ 2) := by
  rfl

/-- Pointwise evaluation of `bohmPotential`. -/
@[simp, grind =]
theorem bohmPotential_apply (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bohmPotential β p x =
      -β ^ 2 * (eucLaplacian (fun y ↦ Real.log (p y)) x + (1 / 2) * ‖logGrad p x‖ ^ 2) := by rfl

private lemma contDiff_log_of_pos {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hp_pos : ∀ y, 0 < p y) :
    ContDiff ℝ 2 (fun y ↦ Real.log (p y)) := by
  rw [contDiff_iff_contDiffAt]
  exact fun y ↦ (Real.contDiffAt_log.mpr (hp_pos y).ne').comp y hp.contDiffAt

private lemma sqrt_eq_exp_half_log {u : ℝ} (hu : 0 < u) :
    √u = Real.exp ((1 / 2) * Real.log u) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu, mul_comm]

private lemma hasDerivAt_exp_half (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Real.exp ((1 / 2) * w)) ((1 / 2) * Real.exp ((1 / 2) * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul (1 / 2 : ℝ)).exp

private lemma deriv_exp_half :
    deriv (fun w : ℝ ↦ Real.exp ((1 / 2) * w)) = fun z ↦ (1 / 2) * Real.exp ((1 / 2) * z) :=
  funext fun z ↦ (hasDerivAt_exp_half z).deriv

private lemma hasDerivAt_deriv_exp_half (z : ℝ) :
    HasDerivAt (deriv (fun w : ℝ ↦ Real.exp ((1 / 2) * w)))
      ((1 / 4) * Real.exp ((1 / 2) * z)) z := by
  rw [deriv_exp_half]
  convert (hasDerivAt_exp_half z).const_mul (1 / 2 : ℝ) using 1
  ring

/-- Gradient of $\sqrt{p}$ in terms of $\sqrt{p}$ and the score $\nabla \log p$. -/
theorem eucGrad_sqrt {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hp_pos : ∀ y, 0 < p y) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun y ↦ √(p y)) x = ((1 / 2) * √(p x)) • logGrad p x := by
  have hsqrt : (fun y ↦ √(p y)) = fun y ↦ Real.exp ((1 / 2) * Real.log (p y)) :=
    funext fun y ↦ sqrt_eq_exp_half_log (hp_pos y)
  have hlog : ContDiff ℝ 2 (fun y ↦ Real.log (p y)) := contDiff_log_of_pos hp hp_pos
  have hlog_diff : DifferentiableAt ℝ (fun y ↦ Real.log (p y)) x :=
    (hlog.contDiffAt (x := x)).differentiableAt (by norm_num)
  rw [hsqrt, eucGrad_comp_scalar (φ := fun w ↦ Real.exp ((1 / 2) * w))
    (hasDerivAt_exp_half _).differentiableAt hlog_diff, deriv_exp_half]
  dsimp only
  rw [← sqrt_eq_exp_half_log (hp_pos x), logGrad_apply]

/-- Laplacian of $\sqrt{p}$ in terms of $\sqrt{p}$, the score norm $\|\nabla \log p\|^2$, and the
log-Laplacian $\Delta \log p$. -/
theorem eucLaplacian_sqrt {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hp_pos : ∀ y, 0 < p y) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ √(p y)) x =
      √(p x) * ((1 / 4) * ‖logGrad p x‖ ^ 2 +
        (1 / 2) * eucLaplacian (fun y ↦ Real.log (p y)) x) := by
  have hsqrt : (fun y ↦ √(p y)) = fun y ↦ Real.exp ((1 / 2) * Real.log (p y)) :=
    funext fun y ↦ sqrt_eq_exp_half_log (hp_pos y)
  have hlog : ContDiff ℝ 2 (fun y ↦ Real.log (p y)) := contDiff_log_of_pos hp hp_pos
  rw [hsqrt, eucLaplacian_comp_scalar (φ := fun w ↦ Real.exp ((1 / 2) * w)) hlog
      (Eventually.of_forall fun _ ↦ (hasDerivAt_exp_half _).differentiableAt)
      (hasDerivAt_deriv_exp_half _).differentiableAt,
    (hasDerivAt_deriv_exp_half _).deriv, deriv_exp_half]
  dsimp only
  rw [← sqrt_eq_exp_half_log (hp_pos x), logGrad_apply]
  ring

/-- Equivalence of the square-root and logarithmic forms of the Bohm potential:
$-2\beta^2 \frac{\Delta \sqrt{p(x)}}{\sqrt{p(x)}} =
-\beta^2 \left(\Delta \log p(x) + \frac{1}{2} \|\nabla \log p(x)\|^2\right)$. -/
theorem bohmPotentialSqrt_eq_bohmPotential (β : ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hp_pos : ∀ y, 0 < p y) (x : EuclideanSpace ℝ (Fin d)) :
    bohmPotentialSqrt β p x = bohmPotential β p x := by
  have hsqrt_ne : √(p x) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos x)).ne'
  rw [bohmPotentialSqrt_apply, bohmPotential_apply, eucLaplacian_sqrt hp hp_pos x,
    mul_div_cancel_left₀ _ hsqrt_ne]
  ring

/-- Constrained Guerra–Morato Lagrangian integrand with Lagrange multiplier $S$ enforcing the
continuity equation (after integration by parts in space and time). -/
def qsbConstrainedIntegrand (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p dtS S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((1 / 2) * ‖bPlus x‖ ^ 2 - β * ⟪bPlus x, logGrad p x⟫ - dtS x -
    ⟪eucGrad S x, driftVelocity β bPlus p x⟫) * p x

/-- Definitional unfolding of `qsbConstrainedIntegrand`. -/
theorem qsbConstrainedIntegrand_def (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p dtS S : EuclideanSpace ℝ (Fin d) → ℝ) :
    qsbConstrainedIntegrand β bPlus p dtS S =
      fun x ↦ ((1 / 2) * ‖bPlus x‖ ^ 2 - β * ⟪bPlus x, logGrad p x⟫ - dtS x -
        ⟪eucGrad S x, driftVelocity β bPlus p x⟫) * p x := by rfl

/-- Pointwise evaluation of `qsbConstrainedIntegrand`. -/
@[simp, grind =]
theorem qsbConstrainedIntegrand_apply (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p dtS S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbConstrainedIntegrand β bPlus p dtS S x =
      ((1 / 2) * ‖bPlus x‖ ^ 2 - β * ⟪bPlus x, logGrad p x⟫ - dtS x -
        ⟪eucGrad S x, driftVelocity β bPlus p x⟫) * p x := by rfl

/-- Unintegrated Guerra–Morato Lagrangian integrand with Lagrange multiplier $S$ enforcing the
continuity equation $\partial_t p + \nabla \cdot (p \mathbf{v}) = 0$. -/
def qsbLagrangeMultiplierIntegrand (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p dtp S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  qsbForwardIntegrand β bPlus p x +
    S x * (dtp x + eucDiv (fun y ↦ p y • driftVelocity β bPlus p y) x)

/-- Definitional unfolding of `qsbLagrangeMultiplierIntegrand`. -/
theorem qsbLagrangeMultiplierIntegrand_def (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p dtp S : EuclideanSpace ℝ (Fin d) → ℝ) :
    qsbLagrangeMultiplierIntegrand β bPlus p dtp S =
      fun x ↦ qsbForwardIntegrand β bPlus p x +
        S x * (dtp x + eucDiv (fun y ↦ p y • driftVelocity β bPlus p y) x) := by rfl

/-- Pointwise evaluation of `qsbLagrangeMultiplierIntegrand`. -/
@[simp, grind =]
theorem qsbLagrangeMultiplierIntegrand_apply (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p dtp S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbLagrangeMultiplierIntegrand β bPlus p dtp S x =
      qsbForwardIntegrand β bPlus p x +
        S x * (dtp x + eucDiv (fun y ↦ p y • driftVelocity β bPlus p y) x) := by rfl

/-- Pointwise spacetime integration-by-parts identity relating the unintegrated
Lagrange-multiplier Guerra–Morato integrand to `qsbConstrainedIntegrand`, up to the exact time
derivative $\partial_t (S p)$ and exact spatial divergences $\beta \nabla \cdot (p \mathbf{b}_+)$
and $\nabla \cdot (S p \mathbf{v})$. -/
theorem qsbLagrangeMultiplier_eq_constrained_add_deriv_add_eucDiv (β : ℝ)
    {p S : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {dtp dtS t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hp_pos : 0 < p t x)
    (hp_diff : DifferentiableAt ℝ (p t) x) (hS_diff : DifferentiableAt ℝ (S t) x)
    (hb_diff : DifferentiableAt ℝ bPlus x)
    (hv_diff :
      ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (p t y • driftVelocity β bPlus (p t) y) i) x)
    (hdtp : HasDerivAt (fun s ↦ p s x) dtp t) (hdtS : HasDerivAt (fun s ↦ S s x) dtS t) :
    HasDerivAt (fun s ↦ S s x * p s x) (dtS * p t x + S t x * dtp) t ∧
      qsbLagrangeMultiplierIntegrand β bPlus (p t) (fun _ ↦ dtp) (S t) x =
        qsbConstrainedIntegrand β bPlus (p t) (fun _ ↦ dtS) (S t) x +
          deriv (fun s ↦ S s x * p s x) t +
          β * eucDiv (fun y ↦ p t y • bPlus y) x +
          eucDiv (fun y ↦ S t y • (p t y • driftVelocity β bPlus (p t) y)) x := by
  have hprod : HasDerivAt (fun s ↦ S s x * p s x) (dtS * p t x + S t x * dtp) t :=
    hdtS.mul hdtp
  refine ⟨hprod, ?_⟩
  rw [qsbLagrangeMultiplierIntegrand_apply,
    qsbForwardIntegrand_eq_qsbReducedIntegrand_add_eucDiv β hp_pos hp_diff hb_diff,
    qsbReducedIntegrand_apply, qsbConstrainedIntegrand_apply, hprod.deriv,
    eucDiv_smul hS_diff hv_diff, inner_smul_right]
  ring

/-- Optimal forward drift $\mathbf{b}_+^\star(x) = \beta \nabla \log p(x) + \nabla S(x)$ minimizing
the constrained Guerra–Morato Lagrangian density with respect to $\mathbf{b}_+$. -/
def optimalForwardDrift (β : ℝ) (p S : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  β • logGrad p x + eucGrad S x

/-- Definitional unfolding of `optimalForwardDrift`. -/
theorem optimalForwardDrift_def (β : ℝ) (p S : EuclideanSpace ℝ (Fin d) → ℝ) :
    optimalForwardDrift β p S = fun x ↦ β • logGrad p x + eucGrad S x := by rfl

/-- Pointwise evaluation of `optimalForwardDrift`. -/
@[simp, grind =]
theorem optimalForwardDrift_apply (β : ℝ) (p S : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    optimalForwardDrift β p S x = β • logGrad p x + eucGrad S x := by rfl

/-- At the optimal forward drift $\mathbf{b}_+^\star = \beta \nabla \log p + \nabla S$, the drift
velocity satisfies $\mathbf{v} = \nabla S$. -/
theorem driftVelocity_optimalForwardDrift (β : ℝ) (p S : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    driftVelocity β (optimalForwardDrift β p S) p x = eucGrad S x := by
  simp [driftVelocity_apply, optimalForwardDrift_apply, osmoticVelocity_apply]

/-- Completing the square in $\mathbf{b}_+$ for the constrained Guerra–Morato Lagrangian integrand
around `optimalForwardDrift`. -/
theorem qsbConstrainedIntegrand_eq_opt_add_norm_sq (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p dtS S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbConstrainedIntegrand β bPlus p dtS S x =
      (-(1 / 2) * β ^ 2 * ‖logGrad p x‖ ^ 2 - dtS x - (1 / 2) * ‖eucGrad S x‖ ^ 2 +
        (1 / 2) * ‖bPlus x - optimalForwardDrift β p S x‖ ^ 2) * p x := by
  rw [qsbConstrainedIntegrand_apply, driftVelocity_apply, osmoticVelocity_apply,
    optimalForwardDrift_apply]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_comm (logGrad p x) (bPlus x), real_inner_comm (eucGrad S x) (bPlus x),
    real_inner_comm (eucGrad S x) (logGrad p x)]
  ring

/-- Value of the constrained Guerra–Morato Lagrangian integrand at `optimalForwardDrift`. -/
theorem qsbConstrainedIntegrand_optimalForwardDrift (β : ℝ)
    (p dtS S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbConstrainedIntegrand β (optimalForwardDrift β p S) p dtS S x =
      (-(1 / 2) * β ^ 2 * ‖logGrad p x‖ ^ 2 - dtS x - (1 / 2) * ‖eucGrad S x‖ ^ 2) * p x := by
  rw [qsbConstrainedIntegrand_eq_opt_add_norm_sq]; simp

/-- Pointwise optimality and uniqueness of `optimalForwardDrift` for `qsbConstrainedIntegrand`
whenever $p(x) > 0$. -/
theorem isMin_qsbConstrainedIntegrand_iff (β : ℝ)
    (bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p dtS S : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hp_pos : 0 < p x) :
    qsbConstrainedIntegrand β (optimalForwardDrift β p S) p dtS S x ≤
        qsbConstrainedIntegrand β bPlus p dtS S x ∧
      (qsbConstrainedIntegrand β bPlus p dtS S x =
          qsbConstrainedIntegrand β (optimalForwardDrift β p S) p dtS S x ↔
        bPlus x = optimalForwardDrift β p S x) := by
  rw [qsbConstrainedIntegrand_optimalForwardDrift, qsbConstrainedIntegrand_eq_opt_add_norm_sq]
  set A := -(1 / 2) * β ^ 2 * ‖logGrad p x‖ ^ 2 - dtS x - (1 / 2) * ‖eucGrad S x‖ ^ 2
  have hle : A * p x ≤ (A + (1 / 2) * ‖bPlus x - optimalForwardDrift β p S x‖ ^ 2) * p x :=
    mul_le_mul_of_nonneg_right
      (by linarith [sq_nonneg ‖bPlus x - optimalForwardDrift β p S x‖]) hp_pos.le
  refine ⟨hle, ?_⟩
  rw [mul_eq_mul_right_iff, or_iff_left hp_pos.ne', add_eq_left]
  simp [sub_eq_zero]

/-- Divergence identity $\nabla \cdot (p \nabla \log p) = (\|\nabla \log p\|^2 + \Delta \log p) p$
connecting the score norm squared and log-Laplacian via integration by parts. -/
theorem eucDiv_smul_logGrad {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hp_pos : ∀ y, 0 < p y) (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv (fun y ↦ p y • logGrad p y) x =
      ‖logGrad p x‖ ^ 2 * p x + eucLaplacian (fun y ↦ Real.log (p y)) x * p x := by
  have hlog : ContDiff ℝ 2 (fun y ↦ Real.log (p y)) := contDiff_log_of_pos hp hp_pos
  have hp_diff : DifferentiableAt ℝ p x := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hlogGrad_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ logGrad p y i) x := fun i ↦ by
    have heq : (fun y ↦ logGrad p y i) = eucPartial i (fun y ↦ Real.log (p y)) :=
      funext fun y ↦ eucGrad_coord (fun z ↦ Real.log (p z)) y i
    rw [heq]
    exact ((contDiff_one_eucPartial hlog i).contDiffAt (x := x)).differentiableAt one_ne_zero
  rw [eucDiv_smul hp_diff hlogGrad_diff, ← smul_logGrad_eq_eucGrad (hp_pos x) hp_diff,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, logGrad_def,
    ← eucLaplacian_eq_eucDiv_eucGrad]
  ring

/-- Stationary Guerra–Morato Lagrangian integrand expressed in terms of the Bohm potential and an
exact divergence term $-\beta^2 \nabla \cdot (p \nabla \log p)$. -/
theorem qsbConstrainedIntegrand_optimalForwardDrift_eq_bohmPotential_sub_eucDiv (β : ℝ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ 2 p) (hp_pos : ∀ y, 0 < p y)
    (dtS S : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbConstrainedIntegrand β (optimalForwardDrift β p S) p dtS S x =
      (-bohmPotential β p x - dtS x - (1 / 2) * ‖eucGrad S x‖ ^ 2) * p x -
        β ^ 2 * eucDiv (fun y ↦ p y • logGrad p y) x := by
  rw [qsbConstrainedIntegrand_optimalForwardDrift, eucDiv_smul_logGrad hp hp_pos x,
    bohmPotential_apply]
  ring

private lemma eucGrad_const_mul {c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    eucGrad (fun y ↦ c * f y) x = c • eucGrad f x := by
  simp [eucGrad_comp_scalar (φ := fun z ↦ c * z)
    ((hasDerivAt_id (f x)).const_mul c).differentiableAt hf]

private lemma eucGrad_add {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    eucGrad (fun y ↦ f y + g y) x = eucGrad f x + eucGrad g x := by
  ext i
  rw [eucGrad_coord, PiLp.add_apply, eucGrad_coord, eucGrad_coord, eucPartial_add i hf hg]

/-- First variation (Euler–Lagrange derivative at $\varepsilon = 0$) of the drift-minimized
constrained Guerra–Morato integrand under a density perturbation $p + \varepsilon \eta$: up to the
exact spatial divergence $-\beta^2 \nabla \cdot (\eta \nabla \log p)$, the variational derivative
equals $(-Q - \partial_t S - \frac{1}{2} \|\nabla S\|^2) \eta$. -/
theorem hasDerivAt_qsbStationaryIntegrand_perturbation (β : ℝ)
    {p η : EuclideanSpace ℝ (Fin d) → ℝ} (dtS S : EuclideanSpace ℝ (Fin d) → ℝ)
    (hp : ContDiff ℝ 2 p) (hη : ContDiff ℝ 1 η) (hp_pos : ∀ y, 0 < p y)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun ε : ℝ ↦
        qsbConstrainedIntegrand β
          (optimalForwardDrift β (fun y ↦ p y + ε * η y) S)
          (fun y ↦ p y + ε * η y) dtS S x)
      ((-bohmPotential β p x - dtS x - (1 / 2) * ‖eucGrad S x‖ ^ 2) * η x -
        β ^ 2 * eucDiv (fun y ↦ η y • logGrad p y) x)
      0 := by
  have hp_diff : DifferentiableAt ℝ p x := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hη_diff : DifferentiableAt ℝ η x := (hη.contDiffAt (x := x)).differentiableAt one_ne_zero
  have hlog : ContDiff ℝ 2 (fun y ↦ Real.log (p y)) := contDiff_log_of_pos hp hp_pos
  have hlogGrad_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ logGrad p y i) x := fun i ↦ by
    have heq : (fun y ↦ logGrad p y i) = eucPartial i (fun y ↦ Real.log (p y)) :=
      funext fun y ↦ eucGrad_coord (fun z ↦ Real.log (p z)) y i
    rw [heq]
    exact ((contDiff_one_eucPartial hlog i).contDiffAt (x := x)).differentiableAt one_ne_zero
  set N : ℝ → ℝ := fun ε ↦
    ‖eucGrad p x‖ ^ 2 + 2 * ε * ⟪eucGrad p x, eucGrad η x⟫ + ε ^ 2 * ‖eucGrad η x‖ ^ 2
  set D : ℝ → ℝ := fun ε ↦ p x + ε * η x
  set G : ℝ → ℝ := fun ε ↦
    -(1 / 2) * β ^ 2 * (N ε / D ε) + (-dtS x - (1 / 2) * ‖eucGrad S x‖ ^ 2) * D ε
  have hD_cont : Continuous D := continuous_const.add (continuous_id.mul continuous_const)
  have hD_ne : ∀ᶠ ε in 𝓝 (0 : ℝ), D ε ≠ 0 := by
    have hD0 : D 0 ≠ 0 := by simp [D, (hp_pos x).ne']
    exact hD_cont.continuousAt.eventually_ne hD0
  have hEq :
      (fun ε : ℝ ↦
        qsbConstrainedIntegrand β
          (optimalForwardDrift β (fun y ↦ p y + ε * η y) S)
          (fun y ↦ p y + ε * η y) dtS S x) =ᶠ[𝓝 (0 : ℝ)] G := by
    filter_upwards [hD_ne] with ε hε
    have hdiff_ε : DifferentiableAt ℝ (fun y ↦ p y + ε * η y) x :=
      hp_diff.fun_add ((differentiableAt_const ε).fun_mul hη_diff)
    have hgrad_ε : eucGrad (fun y ↦ p y + ε * η y) x = eucGrad p x + ε • eucGrad η x := by
      rw [eucGrad_add hp_diff ((differentiableAt_const ε).fun_mul hη_diff),
        eucGrad_const_mul hη_diff]
    have hnorm_ε : ‖eucGrad p x + ε • eucGrad η x‖ ^ 2 = N ε := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [N]; ring
    have hlog_ε :
        ‖logGrad (fun y ↦ p y + ε * η y) x‖ ^ 2 * D ε = N ε / D ε := by
      rw [logGrad_eq_inv_smul_eucGrad hε hdiff_ε, hgrad_ε, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hnorm_ε]
      simp only [D] at hε ⊢
      field_simp [hε]
    rw [qsbConstrainedIntegrand_optimalForwardDrift]
    simp only [G]
    linear_combination -(1 / 2) * β ^ 2 * hlog_ε
  have hD_deriv : HasDerivAt D (η x) 0 := by
    simpa [D] using ((hasDerivAt_id' (0 : ℝ)).mul_const (η x)).const_add (p x)
  have hN_deriv : HasDerivAt N (2 * ⟪eucGrad p x, eucGrad η x⟫) 0 := by
    convert ((((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).mul_const
      ⟪eucGrad p x, eucGrad η x⟫).const_add (‖eucGrad p x‖ ^ 2)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖eucGrad η x‖ ^ 2)) using 1
    ring
  have hdiv_deriv : HasDerivAt (fun ε ↦ N ε / D ε)
      ((2 * ⟪eucGrad p x, eucGrad η x⟫ * p x - ‖eucGrad p x‖ ^ 2 * η x) / p x ^ 2) 0 := by
    simpa [D, N] using hN_deriv.fun_div hD_deriv (by simpa [D] using (hp_pos x).ne')
  have hG_deriv : HasDerivAt G
      (-(1 / 2) * β ^ 2 *
          ((2 * ⟪eucGrad p x, eucGrad η x⟫ * p x - ‖eucGrad p x‖ ^ 2 * η x) / p x ^ 2) +
        (-dtS x - (1 / 2) * ‖eucGrad S x‖ ^ 2) * η x) 0 :=
    (hdiv_deriv.const_mul (-(1 / 2) * β ^ 2)).fun_add
      (hD_deriv.const_mul (-dtS x - (1 / 2) * ‖eucGrad S x‖ ^ 2))
  have hval :
      -(1 / 2) * β ^ 2 *
          ((2 * ⟪eucGrad p x, eucGrad η x⟫ * p x - ‖eucGrad p x‖ ^ 2 * η x) / p x ^ 2) +
        (-dtS x - (1 / 2) * ‖eucGrad S x‖ ^ 2) * η x =
      (-bohmPotential β p x - dtS x - (1 / 2) * ‖eucGrad S x‖ ^ 2) * η x -
        β ^ 2 * eucDiv (fun y ↦ η y • logGrad p y) x := by
    have hp_ne : p x ≠ 0 := (hp_pos x).ne'
    have hgrad_p : eucGrad p x = p x • logGrad p x :=
      (smul_logGrad_eq_eucGrad (hp_pos x) hp_diff).symm
    have hdiv_η : eucDiv (fun y ↦ η y • logGrad p y) x =
        ⟪logGrad p x, eucGrad η x⟫ + η x * eucLaplacian (fun y ↦ Real.log (p y)) x := by
      rw [eucDiv_smul hη_diff hlogGrad_diff, real_inner_comm (eucGrad η x) (logGrad p x),
        logGrad_def, ← eucLaplacian_eq_eucDiv_eucGrad]
    rw [hdiv_η, bohmPotential_apply, hgrad_p, inner_smul_left, RCLike.conj_to_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hp_ne]
    ring
  rw [hval] at hG_deriv
  exact hG_deriv.congr_of_eventuallyEq hEq

/-- The Quantum Hamilton–Jacobi Equation at $x$:
$\partial_t S(x) + \frac{1}{2} \|\nabla S(x)\|^2 = -Q(x)$. -/
def SatisfiesQuantumHJ (β : ℝ) (p dtS S : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  dtS x + (1 / 2) * ‖eucGrad S x‖ ^ 2 = -bohmPotential β p x

/-- Definitional unfolding of `SatisfiesQuantumHJ`. -/
theorem satisfiesQuantumHJ_def (β : ℝ) (p dtS S : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesQuantumHJ β p dtS S x =
      (dtS x + (1 / 2) * ‖eucGrad S x‖ ^ 2 = -bohmPotential β p x) := by rfl

/-- Characterization of `SatisfiesQuantumHJ`. -/
@[simp, grind =]
theorem satisfiesQuantumHJ_iff {β : ℝ} {p dtS S : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    SatisfiesQuantumHJ β p dtS S x ↔
      dtS x + (1 / 2) * ‖eucGrad S x‖ ^ 2 = -bohmPotential β p x := Iff.rfl

/-- For $p(x) > 0$, the reduced stationary Guerra–Morato Lagrangian density vanishes at $x$ if and
only if the Quantum Hamilton–Jacobi Equation holds at $x$. -/
theorem qsbStationaryDensity_eq_zero_iff_satisfiesQuantumHJ (β : ℝ)
    (p dtS S : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hp_pos : 0 < p x) :
    (-bohmPotential β p x - dtS x - (1 / 2) * ‖eucGrad S x‖ ^ 2) * p x = 0 ↔
      SatisfiesQuantumHJ β p dtS S x := by
  rw [mul_eq_zero, or_iff_left hp_pos.ne', satisfiesQuantumHJ_iff]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2509_25980
