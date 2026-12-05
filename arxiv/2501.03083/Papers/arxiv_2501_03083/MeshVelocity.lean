module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Chemin, Jonathan Lambrechts,
   Nicolas Moës, Jean-François Remacle, "Solving the Porous Medium Equation with the eXtreme
   Mesh deformation approach (X-Mesh)", arXiv:2501.03083, https://arxiv.org/abs/2501.03083v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, "Solving the
Porous Medium Equation with the eXtreme Mesh deformation approach (X-Mesh)", arXiv:2501.03083
(2025-01-06), https://arxiv.org/abs/2501.03083v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_03083/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mesh Velocity Definition, Dirac-Impulse Equivalence, and 1D Advection Analysis

Formalization of Section 3.4 ("Mesh velocity definition") and Appendix A ("Justification of the
mesh velocity definition") of Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and
Jean-François Remacle, *Solving the Porous Medium Equation with the eXtreme Mesh deformation
approach (X-Mesh)* (`arXiv:2501.03083v1`), under standard Lean axioms.

## Main declarations

* **ALE mesh velocities & Dirac-impulse equivalence (§3.4, Appendix A)**:
  `SatisfiesALEDisplacementConstraint`, `twoPhaseNodalVelocity`, `twoPhaseMeshVelocity`,
  `integral_twoPhaseNodalVelocity`, `satisfiesALEDisplacementConstraint_twoPhaseMeshVelocity`,
  `onePhaseNodalVelocity`, `onePhaseNodalVelocity_of_mem`, `onePhaseNodalVelocity_of_notMem`,
  `diracImpulseConvectiveTerm`, `regularNodalConvectiveTerm`, `diracBasisNodalConvectiveTerm`,
  `diracImpulseConvectiveTerm_eq_zero`, `diracBasisNodalConvectiveTerm_eq_regular`.
* **Exact 1D advection & 4-node 3-element space-time P1-ALE system (Appendix A)**:
  `adv1DExactInit`, `adv1DExactSol`, `continuous_adv1DExactInit`, `adv1DExactInit_pos_iff`,
  `deriv_adv1DExactSol_pde_of_ne`, `advNodePos`, `advInitNodal`, `advFinalNodal`, `advNodalValue`,
  `advSpatialConvectiveIntegrand`, `advSpatialMassInner`, `advWeakResidual`,
  `advWeakResidual_eq_spaceTimeIntegral`, `TwoPhaseAdvWeakSystem`, `twoPhaseAdvSolU1Zero`,
  `twoPhaseAdvSolDxZero`, `twoPhaseAdvWeakSystem_b_zero_sol`, `twoPhaseAdvWeakSystem_b_zero_iff`,
  `tendsto_twoPhaseAdvSolDxZero_nhdsWithin`, `twoPhaseQuadA`, `twoPhaseQuadB`, `twoPhaseQuadC`,
  `twoPhaseAdvShiftPos`, `twoPhaseAdvSolDxPos`, `twoPhaseAdvSolU1Pos`,
  `twoPhaseAdvWeakSystem_b_pos_sol`, `tendsto_twoPhaseAdvSolDxPos_nhdsWithin`,
  `tendsto_twoPhaseAdvSolDxPos_add_one_div_nhdsWithin`, `isLittleO_twoPhaseAdvSolDxPos`,
  `tendsto_twoPhaseAdvSolU1Pos_div_nhdsWithin`, `isLittleO_twoPhaseAdvSolU1Pos`,
  `OnePhaseAdvWeakSystem`, `onePhaseAdvSolU1Zero`, `onePhaseAdvSolDxZero`,
  `onePhaseAdvWeakSystem_b_zero_sol`, `onePhaseAdvWeakSystem_b_zero_iff`,
  `tendsto_onePhaseAdvSolDxZero_nhdsWithin`, `onePhase_interface_pos_eq`.

## Source correspondence

* Section 3.4 (`manuscript.tex`, lines 648–699):
  `\label{eq:constrW}` (line 653), `\label{eq:defaultW}` (line 664), `\label{eq:newW}` (line 687).
* Appendix A (`manuscript.tex`, lines 849–1068):
  `\label{eq:constrWann}` (line 855), `\label{eq:defaultWann}` (line 866),
  `\label{eq:adv1Dex}` (lines 872–900), 4-node 3-element discretization (lines 904–940),
  `\label{eq:solAdv1Ddiscr}` (lines 943–965), `\label{eq:defWbase}`–`\label{eq:newWdefSimple}`
  (lines 995–1047), `\label{eq:resWuncorr2}` (lines 1056–1067).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology

namespace Papers.arxiv_2501_03083

/-! ### Section 3.4 & Appendix A: ALE Mesh Velocities and Dirac-Impulse Equivalence -/

section MeshVelocities

variable {ι E : Type*} [NormedAddCommGroup E]

/-- Integral displacement constraint (`eq:constrW`, `eq:constrWann`) on `[t_n, t_next]`:
$\int_{t_n}^{t_{n+1}} \mathbf{w}(\mathbf{X}_0, t)\,\mathrm{d}t =
\mathbf{X}_{n+1}(\mathbf{X}_0) - \mathbf{X}_n(\mathbf{X}_0)$ for all $\mathbf{X}_0 \in \Omega$. -/
def SatisfiesALEDisplacementConstraint [NormedSpace ℝ E]
    (Ω : Set E) (X_n X_next : E → E) (w : E → ℝ → E) (t_n t_next : ℝ) : Prop :=
  ∀ X₀ ∈ Ω, ∫ t in t_n..t_next, w X₀ t = X_next X₀ - X_n X₀
theorem satisfiesALEDisplacementConstraint_def [NormedSpace ℝ E]
    (Ω : Set E) (X_n X_next : E → E) (w : E → ℝ → E) (t_n t_next : ℝ) :
    SatisfiesALEDisplacementConstraint Ω X_n X_next w t_n t_next ↔
      ∀ X₀ ∈ Ω, ∫ t in t_n..t_next, w X₀ t = X_next X₀ - X_n X₀ := Iff.rfl
@[simp, grind =] theorem satisfiesALEDisplacementConstraint_iff [NormedSpace ℝ E]
    (Ω : Set E) (X_n X_next : E → E) (w : E → ℝ → E) (t_n t_next : ℝ) :
    SatisfiesALEDisplacementConstraint Ω X_n X_next w t_n t_next ↔
      ∀ X₀ ∈ Ω, ∫ t in t_n..t_next, w X₀ t = X_next X₀ - X_n X₀ := Iff.rfl

/-- Standard two-phase constant nodal mesh velocity
$\mathbf{W}^i = (\mathbf{X}_{n+1}(i) - \mathbf{X}_n(i)) / (t_{n+1} - t_n)$
(`eq:defaultW`, `eq:defaultWann`). -/
def twoPhaseNodalVelocity [NormedSpace ℝ E] (X_n X_next : ι → E) (t_n t_next : ℝ) (i : ι) : E :=
  (t_next - t_n)⁻¹ • (X_next i - X_n i)
theorem twoPhaseNodalVelocity_def [NormedSpace ℝ E] (X_n X_next : ι → E) (t_n t_next : ℝ) :
    twoPhaseNodalVelocity X_n X_next t_n t_next =
      fun i ↦ (t_next - t_n)⁻¹ • (X_next i - X_n i) := rfl
@[simp, grind =] theorem twoPhaseNodalVelocity_apply [NormedSpace ℝ E] (X_n X_next : ι → E)
    (t_n t_next : ℝ) (i : ι) :
    twoPhaseNodalVelocity X_n X_next t_n t_next i = (t_next - t_n)⁻¹ • (X_next i - X_n i) := rfl

/-- Integrating `twoPhaseNodalVelocity` over `[t_n, t_next]` recovers `X_next i - X_n i`. -/
theorem integral_twoPhaseNodalVelocity [NormedSpace ℝ E] [CompleteSpace E]
    (X_n X_next : ι → E) {t_n t_next : ℝ} (ht : t_n ≠ t_next) (i : ι) :
    ∫ _t in t_n..t_next, twoPhaseNodalVelocity X_n X_next t_n t_next i = X_next i - X_n i := by
  rw [intervalIntegral.integral_const, twoPhaseNodalVelocity_apply, smul_smul,
    mul_inv_cancel₀ (sub_ne_zero.mpr ht.symm), one_smul]

/-- Finite-element interpolation $\mathbf{w}(\mathbf{X}) = \sum_{i \in \mathcal{N}}
\phi_i(\mathbf{X}) \mathbf{W}^i$ of `twoPhaseNodalVelocity` (`eq:defaultW`). -/
def twoPhaseMeshVelocity [NormedSpace ℝ E]
    (N : Finset ι) (φ : ι → E → ℝ) (X_n X_next : ι → E) (t_n t_next : ℝ) (x : E) : E :=
  ∑ i ∈ N, φ i x • twoPhaseNodalVelocity X_n X_next t_n t_next i
theorem twoPhaseMeshVelocity_def [NormedSpace ℝ E]
    (N : Finset ι) (φ : ι → E → ℝ) (X_n X_next : ι → E) (t_n t_next : ℝ) :
    twoPhaseMeshVelocity N φ X_n X_next t_n t_next =
      fun x ↦ ∑ i ∈ N, φ i x • twoPhaseNodalVelocity X_n X_next t_n t_next i := rfl
@[simp, grind =] theorem twoPhaseMeshVelocity_apply [NormedSpace ℝ E]
    (N : Finset ι) (φ : ι → E → ℝ) (X_n X_next : ι → E) (t_n t_next : ℝ) (x : E) :
    twoPhaseMeshVelocity N φ X_n X_next t_n t_next x =
      ∑ i ∈ N, φ i x • twoPhaseNodalVelocity X_n X_next t_n t_next i := rfl

/-- When `X_n_map` and `X_next_map` are represented in the nodal basis `φ`, the time-independent
`twoPhaseMeshVelocity` satisfies `SatisfiesALEDisplacementConstraint` (`eq:constrW`). -/
theorem satisfiesALEDisplacementConstraint_twoPhaseMeshVelocity [NormedSpace ℝ E] [CompleteSpace E]
    (Ω : Set E) (N : Finset ι) (φ : ι → E → ℝ) (X_n X_next : ι → E)
    (X_n_map X_next_map : E → E) (hXn : ∀ X₀ ∈ Ω, X_n_map X₀ = ∑ i ∈ N, φ i X₀ • X_n i)
    (hXnext : ∀ X₀ ∈ Ω, X_next_map X₀ = ∑ i ∈ N, φ i X₀ • X_next i)
    {t_n t_next : ℝ} (ht : t_n ≠ t_next) :
    SatisfiesALEDisplacementConstraint Ω X_n_map X_next_map
      (fun X₀ _ ↦ twoPhaseMeshVelocity N φ X_n X_next t_n t_next X₀) t_n t_next := by
  intro X₀ hX₀
  rw [intervalIntegral.integral_const, twoPhaseMeshVelocity_apply, Finset.smul_sum,
    hXnext X₀ hX₀, hXn X₀ hX₀, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [twoPhaseNodalVelocity_apply, smul_comm, smul_smul, smul_smul, mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr ht.symm), mul_one, smul_sub]

/-- Modified one-phase nodal velocity (`eq:newW`, `eq:newWdefSimple`): for nodes
$p \in \mathcal{Q}_{u^h_n}$, the initial position is taken at the target node $q^0_p$. -/
def onePhaseNodalVelocity [NormedSpace ℝ E] (Q : Set ι) [DecidablePred (· ∈ Q)] (q₀ : ι → ι)
    (X_n X_next : ι → E) (t_n t_next : ℝ) (p : ι) : E :=
  if p ∈ Q then (t_next - t_n)⁻¹ • (X_next p - X_n (q₀ p))
  else (t_next - t_n)⁻¹ • (X_next p - X_n p)
theorem onePhaseNodalVelocity_def [NormedSpace ℝ E] (Q : Set ι) [DecidablePred (· ∈ Q)]
    (q₀ : ι → ι) (X_n X_next : ι → E) (t_n t_next : ℝ) :
    onePhaseNodalVelocity Q q₀ X_n X_next t_n t_next = fun p ↦
      if p ∈ Q then (t_next - t_n)⁻¹ • (X_next p - X_n (q₀ p))
      else (t_next - t_n)⁻¹ • (X_next p - X_n p) := rfl
@[simp, grind =] theorem onePhaseNodalVelocity_apply [NormedSpace ℝ E] (Q : Set ι)
    [DecidablePred (· ∈ Q)] (q₀ : ι → ι) (X_n X_next : ι → E) (t_n t_next : ℝ) (p : ι) :
    onePhaseNodalVelocity Q q₀ X_n X_next t_n t_next p =
      if p ∈ Q then (t_next - t_n)⁻¹ • (X_next p - X_n (q₀ p))
      else (t_next - t_n)⁻¹ • (X_next p - X_n p) := rfl

theorem onePhaseNodalVelocity_of_mem [NormedSpace ℝ E] {Q : Set ι} [DecidablePred (· ∈ Q)]
    (q₀ : ι → ι) (X_n X_next : ι → E) (t_n t_next : ℝ) {p : ι} (hp : p ∈ Q) :
    onePhaseNodalVelocity Q q₀ X_n X_next t_n t_next p =
      (t_next - t_n)⁻¹ • (X_next p - X_n (q₀ p)) := ite_eq_left_iff.mpr fun h ↦ absurd hp h

theorem onePhaseNodalVelocity_of_notMem [NormedSpace ℝ E] {Q : Set ι} [DecidablePred (· ∈ Q)]
    (q₀ : ι → ι) (X_n X_next : ι → E) (t_n t_next : ℝ) {p : ι} (hp : p ∉ Q) :
    onePhaseNodalVelocity Q q₀ X_n X_next t_n t_next p =
      twoPhaseNodalVelocity X_n X_next t_n t_next p := ite_eq_right_iff.mpr fun h ↦ absurd h hp

section InnerConvective

variable [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Dirac-impulse convective contribution at $t_n$ arising from the
$(\mathbf{X}_n(q^0_p) - \mathbf{X}_n(p))\delta_{t_n}(t)$ term in `eq:defWbase` (`eq:proofW2`). -/
def diracImpulseConvectiveTerm (μ : Measure E) (Ω : Set E) (u_n : E → ℝ) (φ : ι → E → ℝ)
    (grad_ubar_n : E → E) (q₀ : ι → ι) (X_n : ι → E) (p : ι) : ℝ :=
  ∫ x in Ω, (u_n x * φ p x) * @inner ℝ E _ (X_n (q₀ p) - X_n p) (grad_ubar_n x) ∂μ
theorem diracImpulseConvectiveTerm_def (μ : Measure E) (Ω : Set E) (u_n : E → ℝ) (φ : ι → E → ℝ)
    (grad_ubar_n : E → E) (q₀ : ι → ι) (X_n : ι → E) :
    diracImpulseConvectiveTerm μ Ω u_n φ grad_ubar_n q₀ X_n = fun p ↦
      ∫ x in Ω, (u_n x * φ p x) * @inner ℝ E _ (X_n (q₀ p) - X_n p) (grad_ubar_n x) ∂μ := rfl
@[simp, grind =] theorem diracImpulseConvectiveTerm_apply (μ : Measure E) (Ω : Set E)
    (u_n : E → ℝ) (φ : ι → E → ℝ) (grad_ubar_n : E → E) (q₀ : ι → ι) (X_n : ι → E) (p : ι) :
    diracImpulseConvectiveTerm μ Ω u_n φ grad_ubar_n q₀ X_n p =
      ∫ x in Ω, (u_n x * φ p x) * @inner ℝ E _ (X_n (q₀ p) - X_n p) (grad_ubar_n x) ∂μ := rfl

/-- Regular space-time convective contribution for node `p` under `onePhaseNodalVelocity`
(`eq:proofW3`, `eq:newWdefSimple`). -/
def regularNodalConvectiveTerm (μ : Measure E) (Ω : Set E) (u : E → ℝ → ℝ) (φ : ι → E → ℝ)
    (grad_ubar : E → ℝ → E) (Q : Set ι) [DecidablePred (· ∈ Q)] (q₀ : ι → ι)
    (X_n X_next : ι → E) (t_n t_next : ℝ) (p : ι) : ℝ :=
  ∫ x in Ω, (∫ t in t_n..t_next, (u x t * φ p x) *
    @inner ℝ E _ (onePhaseNodalVelocity Q q₀ X_n X_next t_n t_next p) (grad_ubar x t)) ∂μ
theorem regularNodalConvectiveTerm_def (μ : Measure E) (Ω : Set E) (u : E → ℝ → ℝ)
    (φ : ι → E → ℝ) (grad_ubar : E → ℝ → E) (Q : Set ι) [DecidablePred (· ∈ Q)] (q₀ : ι → ι)
    (X_n X_next : ι → E) (t_n t_next : ℝ) :
    regularNodalConvectiveTerm μ Ω u φ grad_ubar Q q₀ X_n X_next t_n t_next = fun p ↦
      ∫ x in Ω, (∫ t in t_n..t_next, (u x t * φ p x) *
        @inner ℝ E _ (onePhaseNodalVelocity Q q₀ X_n X_next t_n t_next p) (grad_ubar x t)) ∂μ :=
  rfl
@[simp, grind =] theorem regularNodalConvectiveTerm_apply (μ : Measure E) (Ω : Set E)
    (u : E → ℝ → ℝ) (φ : ι → E → ℝ) (grad_ubar : E → ℝ → E) (Q : Set ι) [DecidablePred (· ∈ Q)]
    (q₀ : ι → ι) (X_n X_next : ι → E) (t_n t_next : ℝ) (p : ι) :
    regularNodalConvectiveTerm μ Ω u φ grad_ubar Q q₀ X_n X_next t_n t_next p =
      ∫ x in Ω, (∫ t in t_n..t_next, (u x t * φ p x) *
        @inner ℝ E _ (onePhaseNodalVelocity Q q₀ X_n X_next t_n t_next p) (grad_ubar x t)) ∂μ :=
  rfl

/-- Total $p$-th nodal convective contribution under the Dirac-augmented velocity `eq:defWbase`
(`eq:proofW2`). -/
def diracBasisNodalConvectiveTerm (μ : Measure E) (Ω : Set E) (u_n : E → ℝ) (u : E → ℝ → ℝ)
    (φ : ι → E → ℝ) (grad_ubar_n : E → E) (grad_ubar : E → ℝ → E) (Q : Set ι)
    [DecidablePred (· ∈ Q)] (q₀ : ι → ι) (X_n X_next : ι → E) (t_n t_next : ℝ) (p : ι) : ℝ :=
  (if p ∈ Q then diracImpulseConvectiveTerm μ Ω u_n φ grad_ubar_n q₀ X_n p else 0) +
    regularNodalConvectiveTerm μ Ω u φ grad_ubar Q q₀ X_n X_next t_n t_next p
theorem diracBasisNodalConvectiveTerm_def (μ : Measure E) (Ω : Set E) (u_n : E → ℝ)
    (u : E → ℝ → ℝ) (φ : ι → E → ℝ) (grad_ubar_n : E → E) (grad_ubar : E → ℝ → E) (Q : Set ι)
    [DecidablePred (· ∈ Q)] (q₀ : ι → ι) (X_n X_next : ι → E) (t_n t_next : ℝ) :
    diracBasisNodalConvectiveTerm μ Ω u_n u φ grad_ubar_n grad_ubar Q q₀ X_n X_next t_n t_next =
      fun p ↦ (if p ∈ Q then diracImpulseConvectiveTerm μ Ω u_n φ grad_ubar_n q₀ X_n p else 0) +
        regularNodalConvectiveTerm μ Ω u φ grad_ubar Q q₀ X_n X_next t_n t_next p := rfl
@[simp, grind =] theorem diracBasisNodalConvectiveTerm_apply (μ : Measure E) (Ω : Set E)
    (u_n : E → ℝ) (u : E → ℝ → ℝ) (φ : ι → E → ℝ) (grad_ubar_n : E → E) (grad_ubar : E → ℝ → E)
    (Q : Set ι) [DecidablePred (· ∈ Q)] (q₀ : ι → ι) (X_n X_next : ι → E) (t_n t_next : ℝ)
    (p : ι) :
    diracBasisNodalConvectiveTerm μ Ω u_n u φ grad_ubar_n grad_ubar Q q₀ X_n X_next
      t_n t_next p =
      (if p ∈ Q then diracImpulseConvectiveTerm μ Ω u_n φ grad_ubar_n q₀ X_n p else 0) +
        regularNodalConvectiveTerm μ Ω u φ grad_ubar Q q₀ X_n X_next t_n t_next p := rfl

/-- Under `eq:nullUphi` ($u^h_n(\mathbf{X})\phi_p(\mathbf{X}) = 0$ on $\Omega$), the Dirac
impulse convective term at $t_n$ vanishes identically. -/
theorem diracImpulseConvectiveTerm_eq_zero (μ : Measure E) (Ω : Set E) (u_n : E → ℝ)
    (φ : ι → E → ℝ) (grad_ubar_n : E → E) (q₀ : ι → ι) (X_n : ι → E) (p : ι)
    (hnull : ∀ x ∈ Ω, u_n x * φ p x = 0) :
    diracImpulseConvectiveTerm μ Ω u_n φ grad_ubar_n q₀ X_n p = 0 := by
  rw [diracImpulseConvectiveTerm_apply]
  exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hnull x hx, zero_mul]

/-- Dirac-impulse equivalence (`eq:defWbase` ↔ `eq:newWdefSimple`, lines 1020–1047): when
$u^h_n(\mathbf{X})\phi_p(\mathbf{X}) = 0$ on $\Omega$ (`eq:nullUphi`), the Dirac-augmented
nodal convective term equals `regularNodalConvectiveTerm` (`eq:proofW3`). -/
theorem diracBasisNodalConvectiveTerm_eq_regular (μ : Measure E) (Ω : Set E) (u_n : E → ℝ)
    (u : E → ℝ → ℝ) (φ : ι → E → ℝ) (grad_ubar_n : E → E) (grad_ubar : E → ℝ → E) (Q : Set ι)
    [DecidablePred (· ∈ Q)] (q₀ : ι → ι) (X_n X_next : ι → E) (t_n t_next : ℝ) (p : ι)
    (hnull : ∀ x ∈ Ω, u_n x * φ p x = 0) :
    diracBasisNodalConvectiveTerm μ Ω u_n u φ grad_ubar_n grad_ubar Q q₀ X_n X_next
      t_n t_next p =
      regularNodalConvectiveTerm μ Ω u φ grad_ubar Q q₀ X_n X_next t_n t_next p := by
  rw [diracBasisNodalConvectiveTerm_apply,
    diracImpulseConvectiveTerm_eq_zero μ Ω u_n φ grad_ubar_n q₀ X_n p hnull]
  split_ifs <;> simp

end InnerConvective

end MeshVelocities

/-! ### Appendix A: Exact 1D Advection Benchmark (`eq:adv1Dex`) -/

section ExactAdvection1D

/-- Piecewise linear initial profile $u_0(x)$ for the 1D advection benchmark (`eq:adv1Dex`):
$-a x$ for $x < 0$ and $-b x$ for $x \ge 0$. -/
def adv1DExactInit (a b x : ℝ) : ℝ := if x < 0 then -a * x else -b * x
theorem adv1DExactInit_def (a b : ℝ) :
    adv1DExactInit a b = fun x ↦ if x < 0 then -a * x else -b * x := rfl
@[simp, grind =] theorem adv1DExactInit_apply (a b x : ℝ) :
    adv1DExactInit a b x = if x < 0 then -a * x else -b * x := rfl
theorem adv1DExactInit_of_lt (a b : ℝ) {x : ℝ} (hx : x < 0) : adv1DExactInit a b x = -a * x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h
theorem adv1DExactInit_of_ge (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) : adv1DExactInit a b x = -b * x :=
  ite_eq_right_iff.mpr fun h ↦ absurd hx (not_le.mpr h)
theorem adv1DExactInit_zero (a b : ℝ) : adv1DExactInit a b 0 = 0 := by
  simp [adv1DExactInit_apply]

/-- `adv1DExactInit a b` is globally continuous on `ℝ`. -/
theorem continuous_adv1DExactInit (a b : ℝ) : Continuous (adv1DExactInit a b) := by
  have heq : adv1DExactInit a b = fun x ↦ -(a + b) / 2 * x + (a - b) / 2 * |x| := by
    ext x; by_cases hx : x < 0
    · rw [adv1DExactInit_of_lt a b hx, abs_of_neg hx]; ring
    · rw [adv1DExactInit_of_ge a b (not_lt.mp hx), abs_of_nonneg (not_lt.mp hx)]; ring
  rw [heq]; fun_prop

/-- Positivity characterization of `adv1DExactInit` for `a > 0` and `0 ≤ b`:
`0 < u₀(x) ↔ x < 0`. -/
theorem adv1DExactInit_pos_iff {a b x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 < adv1DExactInit a b x ↔ x < 0 := by
  by_cases hx : x < 0
  · rw [adv1DExactInit_of_lt a b hx]; exact ⟨fun _ ↦ hx, fun _ ↦ by nlinarith⟩
  · rw [adv1DExactInit_of_ge a b (not_lt.mp hx)]
    have hx0 : 0 ≤ x := not_lt.mp hx
    exact ⟨fun h ↦ by nlinarith, fun h ↦ absurd h hx⟩

/-- Exact traveling-wave solution $u(x, t) = u_0(x - v t)$ of `eq:adv1Dex`. -/
def adv1DExactSol (a b v x t : ℝ) : ℝ := adv1DExactInit a b (x - v * t)
theorem adv1DExactSol_def (a b v : ℝ) :
    adv1DExactSol a b v = fun x t ↦ adv1DExactInit a b (x - v * t) := rfl
@[simp, grind =] theorem adv1DExactSol_apply (a b v x t : ℝ) :
    adv1DExactSol a b v x t = adv1DExactInit a b (x - v * t) := rfl
theorem adv1DExactSol_zero (a b v x : ℝ) :
    adv1DExactSol a b v x 0 = adv1DExactInit a b x := by simp [adv1DExactSol_apply]

private lemma hasDerivAt_adv1DExactInit_of_ne (a b : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (adv1DExactInit a b) (if z < 0 then -a else -b) z := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    refine ((hasDerivAt_id z).const_mul (-a) |>.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with y hy; exact adv1DExactInit_of_lt a b hy
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt))]
    refine ((hasDerivAt_id z).const_mul (-b) |>.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with y hy; exact adv1DExactInit_of_ge a b (le_of_lt hy)

/-- Exact 1D advection PDE $\partial_t u = -v \partial_x u$ (`eq:adv1Dex`) away from the
moving kink `x = v * t`. -/
theorem deriv_adv1DExactSol_pde_of_ne (a b v x t : ℝ) (hne : x ≠ v * t) :
    deriv (fun s ↦ adv1DExactSol a b v x s) t =
      -v * deriv (fun y ↦ adv1DExactSol a b v y t) x := by
  have hz : x - v * t ≠ 0 := sub_ne_zero.mpr hne
  have hinit := hasDerivAt_adv1DExactInit_of_ne a b hz
  have ht : HasDerivAt (fun s ↦ adv1DExactSol a b v x s)
      ((if x - v * t < 0 then -a else -b) * (-v)) t := by
    simpa [Function.comp_def, adv1DExactSol_apply] using
      hinit.comp t (((hasDerivAt_id t).const_mul v).const_sub x)
  have hx : HasDerivAt (fun y ↦ adv1DExactSol a b v y t)
      ((if x - v * t < 0 then -a else -b) * 1) x := by
    simpa [Function.comp_def, adv1DExactSol_apply] using
      hinit.comp x ((hasDerivAt_id x).sub_const (v * t))
  rw [ht.deriv, hx.deriv]; ring

end ExactAdvection1D

/-! ### Appendix A: 4-Node 3-Element Space-Time P1-ALE Weak System on `[0, Δt]` -/

section DiscreteAdvection1D

/-- Nodal positions $X(N_i, t)$ for the 4-node 3-element 1D mesh (lines 905–914). -/
def advNodePos (Δx Δt : ℝ) (i : Fin 4) (t : ℝ) : ℝ :=
  match i with | 0 => -1 | 1 => 0 | 2 => 1 + (Δx / Δt) * t | 3 => 2
theorem advNodePos_def (Δx Δt : ℝ) : advNodePos Δx Δt = fun i t ↦
    match i with | 0 => -1 | 1 => 0 | 2 => 1 + (Δx / Δt) * t | 3 => 2 := rfl
@[simp, grind =] theorem advNodePos_apply (Δx Δt : ℝ) (i : Fin 4) (t : ℝ) :
    advNodePos Δx Δt i t =
      match i with | 0 => -1 | 1 => 0 | 2 => 1 + (Δx / Δt) * t | 3 => 2 := rfl

/-- Initial nodal values $(U^0_0, U^1_0, U^2_0, U^3_0) = (a, 0, -b, -2b)$ (lines 919–924). -/
def advInitNodal (a b : ℝ) (i : Fin 4) : ℝ :=
  match i with | 0 => a | 1 => 0 | 2 => -b | 3 => -2 * b
theorem advInitNodal_def (a b : ℝ) :
    advInitNodal a b = fun i ↦ match i with | 0 => a | 1 => 0 | 2 => -b | 3 => -2 * b := rfl
@[simp, grind =] theorem advInitNodal_apply (a b : ℝ) (i : Fin 4) :
    advInitNodal a b i = match i with | 0 => a | 1 => 0 | 2 => -b | 3 => -2 * b := rfl

/-- Final nodal values $(U^0_{\Delta t}, U^1_{\Delta t}, U^2_{\Delta t}, U^3_{\Delta t})$ at
$t = \Delta t$ (lines 926–930). -/
def advFinalNodal (a b v Δt U₁ : ℝ) (i : Fin 4) : ℝ :=
  match i with | 0 => a * (1 + v * Δt) | 1 => U₁ | 2 => 0 | 3 => b * (-2 + v * Δt)
theorem advFinalNodal_def (a b v Δt U₁ : ℝ) : advFinalNodal a b v Δt U₁ = fun i ↦
    match i with | 0 => a * (1 + v * Δt) | 1 => U₁ | 2 => 0 | 3 => b * (-2 + v * Δt) := rfl
@[simp, grind =] theorem advFinalNodal_apply (a b v Δt U₁ : ℝ) (i : Fin 4) :
    advFinalNodal a b v Δt U₁ i =
      match i with | 0 => a * (1 + v * Δt) | 1 => U₁ | 2 => 0 | 3 => b * (-2 + v * Δt) := rfl

/-- Linear-in-time nodal value $U^i(t) = (1 - t / \Delta t) U^i_0 + (t / \Delta t) U^i_{\Delta t}$
over $[0, \Delta t]$ (line 976). -/
def advNodalValue (a b v Δt U₁ : ℝ) (i : Fin 4) (t : ℝ) : ℝ :=
  (1 - t / Δt) * advInitNodal a b i + (t / Δt) * advFinalNodal a b v Δt U₁ i
theorem advNodalValue_def (a b v Δt U₁ : ℝ) : advNodalValue a b v Δt U₁ = fun i t ↦
    (1 - t / Δt) * advInitNodal a b i + (t / Δt) * advFinalNodal a b v Δt U₁ i := rfl
@[simp, grind =] theorem advNodalValue_apply (a b v Δt U₁ : ℝ) (i : Fin 4) (t : ℝ) :
    advNodalValue a b v Δt U₁ i t =
      (1 - t / Δt) * advInitNodal a b i + (t / Δt) * advFinalNodal a b v Δt U₁ i := rfl

/-- Space-time P1-ALE weak residual on $[0, \Delta t]$ for test node `i ∈ {1, 2}` (`N_1`, `N_2`)
with moving-node velocity `W₂`, derived from `eq:weakAdv1Dex`. -/
def advWeakResidual (a b v Δt U₁ Δx W₂ : ℝ) (i : Fin 4) : ℝ :=
  match i with
  | 1 => ((a * v * Δt + b) / 6 + (2 + Δx) / 3 * U₁) -
      (v * Δt * (2 * a + b + a * v * Δt) / 4 + Δt * W₂ * (U₁ - 2 * b) / 12)
  | 2 => ((1 + Δx) * U₁ + b * (4 + 2 * Δx + (1 - Δx) * v * Δt)) / 6 -
      (3 * v - W₂) * Δt / 12 * (U₁ + b * (4 - v * Δt))
  | _ => 0
theorem advWeakResidual_def (a b v Δt U₁ Δx W₂ : ℝ) :
    advWeakResidual a b v Δt U₁ Δx W₂ = fun i ↦ match i with
      | 1 => ((a * v * Δt + b) / 6 + (2 + Δx) / 3 * U₁) -
          (v * Δt * (2 * a + b + a * v * Δt) / 4 + Δt * W₂ * (U₁ - 2 * b) / 12)
      | 2 => ((1 + Δx) * U₁ + b * (4 + 2 * Δx + (1 - Δx) * v * Δt)) / 6 -
          (3 * v - W₂) * Δt / 12 * (U₁ + b * (4 - v * Δt))
      | _ => 0 := rfl
@[simp, grind =] theorem advWeakResidual_apply (a b v Δt U₁ Δx W₂ : ℝ) (i : Fin 4) :
    advWeakResidual a b v Δt U₁ Δx W₂ i = match i with
      | 1 => ((a * v * Δt + b) / 6 + (2 + Δx) / 3 * U₁) -
          (v * Δt * (2 * a + b + a * v * Δt) / 4 + Δt * W₂ * (U₁ - 2 * b) / 12)
      | 2 => ((1 + Δx) * U₁ + b * (4 + 2 * Δx + (1 - Δx) * v * Δt)) / 6 -
          (3 * v - W₂) * Δt / 12 * (U₁ + b * (4 - v * Δt))
      | _ => 0 := rfl

/-- Spatial P1-ALE convective RHS integrand
$-v \int_{-1}^2 \phi_i \partial_x u^h\,\mathrm{d}x - \int_{-1}^2 u^h w \partial_x \phi_i\,
\mathrm{d}x$ at time `t` on the 3-element mesh. -/
def advSpatialConvectiveIntegrand (a b v Δt U₁ W₂ : ℝ) (i : Fin 4) (t : ℝ) : ℝ :=
  match i with
  | 1 => -v * ((advNodalValue a b v Δt U₁ 1 t - advNodalValue a b v Δt U₁ 0 t) / 2 +
      (advNodalValue a b v Δt U₁ 2 t - advNodalValue a b v Δt U₁ 1 t) / 2) +
      W₂ * (advNodalValue a b v Δt U₁ 1 t / 6 + advNodalValue a b v Δt U₁ 2 t / 3)
  | 2 => -v * ((advNodalValue a b v Δt U₁ 2 t - advNodalValue a b v Δt U₁ 1 t) / 2 +
      (advNodalValue a b v Δt U₁ 3 t - advNodalValue a b v Δt U₁ 2 t) / 2) -
      W₂ * ((advNodalValue a b v Δt U₁ 1 t / 6 + advNodalValue a b v Δt U₁ 2 t / 3) -
        (advNodalValue a b v Δt U₁ 2 t / 3 + advNodalValue a b v Δt U₁ 3 t / 6))
  | _ => 0
theorem advSpatialConvectiveIntegrand_def (a b v Δt U₁ W₂ : ℝ) :
    advSpatialConvectiveIntegrand a b v Δt U₁ W₂ = fun i t ↦ match i with
      | 1 => -v * ((advNodalValue a b v Δt U₁ 1 t - advNodalValue a b v Δt U₁ 0 t) / 2 +
          (advNodalValue a b v Δt U₁ 2 t - advNodalValue a b v Δt U₁ 1 t) / 2) +
          W₂ * (advNodalValue a b v Δt U₁ 1 t / 6 + advNodalValue a b v Δt U₁ 2 t / 3)
      | 2 => -v * ((advNodalValue a b v Δt U₁ 2 t - advNodalValue a b v Δt U₁ 1 t) / 2 +
          (advNodalValue a b v Δt U₁ 3 t - advNodalValue a b v Δt U₁ 2 t) / 2) -
          W₂ * ((advNodalValue a b v Δt U₁ 1 t / 6 + advNodalValue a b v Δt U₁ 2 t / 3) -
            (advNodalValue a b v Δt U₁ 2 t / 3 + advNodalValue a b v Δt U₁ 3 t / 6))
      | _ => 0 := rfl
@[simp, grind =] theorem advSpatialConvectiveIntegrand_apply (a b v Δt U₁ W₂ : ℝ)
    (i : Fin 4) (t : ℝ) :
    advSpatialConvectiveIntegrand a b v Δt U₁ W₂ i t = match i with
      | 1 => -v * ((advNodalValue a b v Δt U₁ 1 t - advNodalValue a b v Δt U₁ 0 t) / 2 +
          (advNodalValue a b v Δt U₁ 2 t - advNodalValue a b v Δt U₁ 1 t) / 2) +
          W₂ * (advNodalValue a b v Δt U₁ 1 t / 6 + advNodalValue a b v Δt U₁ 2 t / 3)
      | 2 => -v * ((advNodalValue a b v Δt U₁ 2 t - advNodalValue a b v Δt U₁ 1 t) / 2 +
          (advNodalValue a b v Δt U₁ 3 t - advNodalValue a b v Δt U₁ 2 t) / 2) -
          W₂ * ((advNodalValue a b v Δt U₁ 1 t / 6 + advNodalValue a b v Δt U₁ 2 t / 3) -
            (advNodalValue a b v Δt U₁ 2 t / 3 + advNodalValue a b v Δt U₁ 3 t / 6))
      | _ => 0 := rfl

/-- Spatial P1 mass inner product $\int_{-1}^2 u^h(\cdot, t) \phi_i(\cdot, t)\,\mathrm{d}x$
at time `t` on the 3-element mesh. -/
def advSpatialMassInner (a b v Δt U₁ Δx : ℝ) (i : Fin 4) (t : ℝ) : ℝ :=
  match i with
  | 1 => 1 * (advNodalValue a b v Δt U₁ 0 t / 6 + advNodalValue a b v Δt U₁ 1 t / 3) +
      advNodePos Δx Δt 2 t *
        (advNodalValue a b v Δt U₁ 1 t / 3 + advNodalValue a b v Δt U₁ 2 t / 6)
  | 2 => advNodePos Δx Δt 2 t *
        (advNodalValue a b v Δt U₁ 1 t / 6 + advNodalValue a b v Δt U₁ 2 t / 3) +
      (2 - advNodePos Δx Δt 2 t) *
        (advNodalValue a b v Δt U₁ 2 t / 3 + advNodalValue a b v Δt U₁ 3 t / 6)
  | _ => 0
theorem advSpatialMassInner_def (a b v Δt U₁ Δx : ℝ) :
    advSpatialMassInner a b v Δt U₁ Δx = fun i t ↦ match i with
      | 1 => 1 * (advNodalValue a b v Δt U₁ 0 t / 6 + advNodalValue a b v Δt U₁ 1 t / 3) +
          advNodePos Δx Δt 2 t *
            (advNodalValue a b v Δt U₁ 1 t / 3 + advNodalValue a b v Δt U₁ 2 t / 6)
      | 2 => advNodePos Δx Δt 2 t *
            (advNodalValue a b v Δt U₁ 1 t / 6 + advNodalValue a b v Δt U₁ 2 t / 3) +
          (2 - advNodePos Δx Δt 2 t) *
            (advNodalValue a b v Δt U₁ 2 t / 3 + advNodalValue a b v Δt U₁ 3 t / 6)
      | _ => 0 := rfl
@[simp, grind =] theorem advSpatialMassInner_apply (a b v Δt U₁ Δx : ℝ) (i : Fin 4) (t : ℝ) :
    advSpatialMassInner a b v Δt U₁ Δx i t = match i with
      | 1 => 1 * (advNodalValue a b v Δt U₁ 0 t / 6 + advNodalValue a b v Δt U₁ 1 t / 3) +
          advNodePos Δx Δt 2 t *
            (advNodalValue a b v Δt U₁ 1 t / 3 + advNodalValue a b v Δt U₁ 2 t / 6)
      | 2 => advNodePos Δx Δt 2 t *
            (advNodalValue a b v Δt U₁ 1 t / 6 + advNodalValue a b v Δt U₁ 2 t / 3) +
          (2 - advNodePos Δx Δt 2 t) *
            (advNodalValue a b v Δt U₁ 2 t / 3 + advNodalValue a b v Δt U₁ 3 t / 6)
      | _ => 0 := rfl

private lemma integral_affine_zero_to_dt (c₀ c₁ Δt : ℝ) (hΔt : Δt ≠ 0) :
    ∫ t in (0 : ℝ)..Δt, (c₀ + c₁ * (t / Δt)) = Δt * (c₀ + c₁ / 2) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Δt,
      HasDerivAt (fun s ↦ c₀ * s + c₁ / (2 * Δt) * s ^ 2) (c₀ + c₁ * (t / Δt)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ c₀ * s) c₀ t := by simpa using (hasDerivAt_id t).const_mul c₀
    have h2 : HasDerivAt (fun s : ℝ ↦ c₁ / (2 * Δt) * s ^ 2) (c₁ * (t / Δt)) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hs.const_mul (c₁ / (2 * Δt)) using 1; field_simp [hΔt]
    exact h1.add h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.add (continuous_const.mul (continuous_id.div_const Δt))).intervalIntegrable
      0 Δt)]
  field_simp [hΔt]; ring

/-- Exact space-time integral derivation (`eq:weakAdv1Dex`): for `Δt ≠ 0` and `i ∈ {1, 2}`,
`advWeakResidual` equals $[M_i(t)]_0^{\Delta t} - \int_0^{\Delta t} C_i(t)\,\mathrm{d}t$. -/
theorem advWeakResidual_eq_spaceTimeIntegral (a b v Δt U₁ Δx W₂ : ℝ) (hΔt : Δt ≠ 0)
    {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    advWeakResidual a b v Δt U₁ Δx W₂ i =
      (advSpatialMassInner a b v Δt U₁ Δx i Δt - advSpatialMassInner a b v Δt U₁ Δx i 0) -
        ∫ t in (0 : ℝ)..Δt, advSpatialConvectiveIntegrand a b v Δt U₁ W₂ i t := by
  rcases hi with rfl | rfl
  · have hlin : (fun t ↦ advSpatialConvectiveIntegrand a b v Δt U₁ W₂ 1 t) =
        fun t ↦ (v * (a + b) / 2 - W₂ * b / 3) +
          (v * (a * (1 + v * Δt) - a - b) / 2 + W₂ * (U₁ + 2 * b) / 6) * (t / Δt) := by
      ext t; simp only [advSpatialConvectiveIntegrand_apply, advNodalValue_apply,
        advInitNodal_apply, advFinalNodal_apply]; field_simp [hΔt]; ring
    rw [hlin, integral_affine_zero_to_dt _ _ Δt hΔt]
    simp only [advWeakResidual_apply, advSpatialMassInner_apply, advNodePos_apply,
      advNodalValue_apply, advInitNodal_apply, advFinalNodal_apply]; field_simp [hΔt]; ring
  · have hlin : (fun t ↦ advSpatialConvectiveIntegrand a b v Δt U₁ W₂ 2 t) =
        fun t ↦ ((3 * v - W₂) * b / 3) +
          ((3 * v - W₂) * (U₁ - b * v * Δt) / 6) * (t / Δt) := by
      ext t; simp only [advSpatialConvectiveIntegrand_apply, advNodalValue_apply,
        advInitNodal_apply, advFinalNodal_apply]; field_simp [hΔt]; ring
    rw [hlin, integral_affine_zero_to_dt _ _ Δt hΔt]
    simp only [advWeakResidual_apply, advSpatialMassInner_apply, advNodePos_apply,
      advNodalValue_apply, advInitNodal_apply, advFinalNodal_apply]; field_simp [hΔt]; ring

/-- Discrete space-time P1-ALE weak system on `[0, Δt]` under two-phase nodal velocity
(`W₂ = Δx / Δt`, `eq:defaultWann`). -/
def TwoPhaseAdvWeakSystem (a b v Δt U₁ Δx : ℝ) : Prop :=
  advWeakResidual a b v Δt U₁ Δx (Δx / Δt) 1 = 0 ∧
    advWeakResidual a b v Δt U₁ Δx (Δx / Δt) 2 = 0
theorem twoPhaseAdvWeakSystem_def (a b v Δt U₁ Δx : ℝ) :
    TwoPhaseAdvWeakSystem a b v Δt U₁ Δx ↔
      advWeakResidual a b v Δt U₁ Δx (Δx / Δt) 1 = 0 ∧
        advWeakResidual a b v Δt U₁ Δx (Δx / Δt) 2 = 0 := Iff.rfl
@[simp, grind =] theorem twoPhaseAdvWeakSystem_iff (a b v Δt U₁ Δx : ℝ) :
    TwoPhaseAdvWeakSystem a b v Δt U₁ Δx ↔
      advWeakResidual a b v Δt U₁ Δx (Δx / Δt) 1 = 0 ∧
        advWeakResidual a b v Δt U₁ Δx (Δx / Δt) 2 = 0 := Iff.rfl

private lemma twoPhaseAdvWeakResidual_one_eq (a b v Δt U₁ Δx : ℝ) (hΔt : Δt ≠ 0) :
    advWeakResidual a b v Δt U₁ Δx (Δx / Δt) 1 =
      ((8 + 3 * Δx) * U₁ - (v * Δt * (4 * a + 3 * b + 3 * a * v * Δt) -
        2 * b * (1 + Δx))) / 12 := by simp only [advWeakResidual_apply]; field_simp [hΔt]; ring

private lemma twoPhaseAdvWeakResidual_two_eq (a b v Δt U₁ Δx : ℝ) (hΔt : Δt ≠ 0) :
    advWeakResidual a b v Δt U₁ Δx (Δx / Δt) 2 =
      ((2 + 3 * Δx - 3 * v * Δt) * U₁ -
        b * (-8 * (1 + Δx) + v * Δt * (10 + 3 * Δx) - 3 * (v * Δt) ^ 2)) / 12 := by
  simp only [advWeakResidual_apply]; field_simp [hΔt]; ring

/-- Closed-form nodal value $U^1_{\Delta t} = \frac{a v \Delta t (3 v \Delta t + 4)}
{3 v \Delta t + 6}$ for `b = 0` under two-phase mesh velocity (`eq:solAdv1Ddiscr`, case 1). -/
def twoPhaseAdvSolU1Zero (a v Δt : ℝ) : ℝ := a * v * Δt * (3 * v * Δt + 4) / (3 * v * Δt + 6)
theorem twoPhaseAdvSolU1Zero_def (a v : ℝ) :
    twoPhaseAdvSolU1Zero a v = fun Δt ↦ a * v * Δt * (3 * v * Δt + 4) / (3 * v * Δt + 6) := rfl
@[simp, grind =] theorem twoPhaseAdvSolU1Zero_apply (a v Δt : ℝ) :
    twoPhaseAdvSolU1Zero a v Δt = a * v * Δt * (3 * v * Δt + 4) / (3 * v * Δt + 6) := rfl

/-- Closed-form displacement $\Delta x = \frac{3 v \Delta t - 2}{3}$ for `b = 0` under two-phase
mesh velocity (`eq:solAdv1Ddiscr`, case 1). -/
def twoPhaseAdvSolDxZero (v Δt : ℝ) : ℝ := (3 * v * Δt - 2) / 3
theorem twoPhaseAdvSolDxZero_def (v : ℝ) :
    twoPhaseAdvSolDxZero v = fun Δt ↦ (3 * v * Δt - 2) / 3 := rfl
@[simp, grind =] theorem twoPhaseAdvSolDxZero_apply (v Δt : ℝ) :
    twoPhaseAdvSolDxZero v Δt = (3 * v * Δt - 2) / 3 := rfl

/-- Exact solution of `TwoPhaseAdvWeakSystem` for `b = 0` (`eq:solAdv1Ddiscr`, case 1). -/
theorem twoPhaseAdvWeakSystem_b_zero_sol (a v Δt : ℝ) (hv : 0 < v) (hΔt : 0 < Δt) :
    TwoPhaseAdvWeakSystem a 0 v Δt (twoPhaseAdvSolU1Zero a v Δt)
      (twoPhaseAdvSolDxZero v Δt) := by
  have hden : 3 * v * Δt + 6 ≠ 0 := by nlinarith
  rw [twoPhaseAdvWeakSystem_iff, twoPhaseAdvWeakResidual_one_eq _ _ _ _ _ _ (ne_of_gt hΔt),
    twoPhaseAdvWeakResidual_two_eq _ _ _ _ _ _ (ne_of_gt hΔt)]
  simp only [twoPhaseAdvSolU1Zero_apply, twoPhaseAdvSolDxZero_apply]
  constructor <;> · field_simp [hden]; ring

/-- Uniqueness and equivalence for `b = 0` (`eq:solAdv1Ddiscr`, case 1). -/
theorem twoPhaseAdvWeakSystem_b_zero_iff (a v Δt U₁ Δx : ℝ) (hv : 0 < v) (hΔt : 0 < Δt)
    (hU : U₁ ≠ 0) :
    TwoPhaseAdvWeakSystem a 0 v Δt U₁ Δx ↔
      U₁ = twoPhaseAdvSolU1Zero a v Δt ∧ Δx = twoPhaseAdvSolDxZero v Δt := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [twoPhaseAdvWeakResidual_one_eq _ _ _ _ _ _ (ne_of_gt hΔt)] at h1
    rw [twoPhaseAdvWeakResidual_two_eq _ _ _ _ _ _ (ne_of_gt hΔt)] at h2
    have h2' : (2 + 3 * Δx - 3 * v * Δt) * U₁ = 0 := by linarith
    have hdx : Δx = twoPhaseAdvSolDxZero v Δt := by
      have := (mul_eq_zero.mp h2').resolve_right hU; rw [twoPhaseAdvSolDxZero_apply]; linarith
    have hden : 3 * v * Δt + 6 ≠ 0 := by nlinarith
    have h1' : (8 + 3 * Δx) * U₁ = v * Δt * (4 * a + 3 * a * v * Δt) := by linarith
    rw [hdx, twoPhaseAdvSolDxZero_apply] at h1'
    exact ⟨by rw [twoPhaseAdvSolU1Zero_apply, eq_div_iff hden]; linarith, hdx⟩
  · rintro ⟨rfl, rfl⟩; exact twoPhaseAdvWeakSystem_b_zero_sol a v Δt hv hΔt

/-- Spurious thin-sheet spreading limit (`eq:solAdv1Ddiscr`, line 965): for `b = 0`,
$\lim_{\Delta t \to 0^+} \Delta x = -2/3$. -/
theorem tendsto_twoPhaseAdvSolDxZero_nhdsWithin (v : ℝ) :
    Tendsto (twoPhaseAdvSolDxZero v) (𝓝[>] 0) (𝓝 (-2 / 3)) := by
  have hcont : Continuous (twoPhaseAdvSolDxZero v) := by unfold twoPhaseAdvSolDxZero; fun_prop
  have h0 : twoPhaseAdvSolDxZero v 0 = -2 / 3 := by simp [twoPhaseAdvSolDxZero_apply]
  rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Quadratic coefficient $A(\tau) = 9 b (2 - \tau)$ for $y = 1 + \Delta x$ when `b > 0`. -/
def twoPhaseQuadA (b τ : ℝ) : ℝ := 9 * b * (2 - τ)
theorem twoPhaseQuadA_def (b : ℝ) : twoPhaseQuadA b = fun τ ↦ 9 * b * (2 - τ) := rfl
@[simp, grind =] theorem twoPhaseQuadA_apply (b τ : ℝ) : twoPhaseQuadA b τ = 9 * b * (2 - τ) := rfl

/-- Linear coefficient $B(a, b, \tau) = 42 b + (12 a - 21 b)\tau + 9(a + b)\tau^2$. -/
def twoPhaseQuadB (a b τ : ℝ) : ℝ := 42 * b + (12 * a - 21 * b) * τ + 9 * (a + b) * τ ^ 2
theorem twoPhaseQuadB_def (a b : ℝ) :
    twoPhaseQuadB a b = fun τ ↦ 42 * b + (12 * a - 21 * b) * τ + 9 * (a + b) * τ ^ 2 := rfl
@[simp, grind =] theorem twoPhaseQuadB_apply (a b τ : ℝ) :
    twoPhaseQuadB a b τ = 42 * b + (12 * a - 21 * b) * τ + 9 * (a + b) * τ ^ 2 := rfl

/-- Constant-term numerator $C(a, b, \tau) = \tau (2(2a + 19b) + (15a - 6b)\tau + 9a\tau^2)$ in
$A y^2 + B y - C = 0$. -/
def twoPhaseQuadC (a b τ : ℝ) : ℝ :=
  τ * (2 * (2 * a + 19 * b) + (15 * a - 6 * b) * τ + 9 * a * τ ^ 2)
theorem twoPhaseQuadC_def (a b : ℝ) :
    twoPhaseQuadC a b = fun τ ↦
      τ * (2 * (2 * a + 19 * b) + (15 * a - 6 * b) * τ + 9 * a * τ ^ 2) := rfl
@[simp, grind =] theorem twoPhaseQuadC_apply (a b τ : ℝ) :
    twoPhaseQuadC a b τ = τ * (2 * (2 * a + 19 * b) + (15 * a - 6 * b) * τ + 9 * a * τ ^ 2) := rfl

/-- Exact physical root $y = 1 + \Delta x = \frac{2 C}{B + \sqrt{B^2 + 4 A C}}$ for `b > 0`
(`eq:solAdv1Ddiscr`, case 2). -/
def twoPhaseAdvShiftPos (a b v Δt : ℝ) : ℝ :=
  2 * twoPhaseQuadC a b (v * Δt) / (twoPhaseQuadB a b (v * Δt) +
    Real.sqrt (twoPhaseQuadB a b (v * Δt) ^ 2 +
      4 * twoPhaseQuadA b (v * Δt) * twoPhaseQuadC a b (v * Δt)))
theorem twoPhaseAdvShiftPos_def (a b v : ℝ) :
    twoPhaseAdvShiftPos a b v = fun Δt ↦ 2 * twoPhaseQuadC a b (v * Δt) /
      (twoPhaseQuadB a b (v * Δt) + Real.sqrt (twoPhaseQuadB a b (v * Δt) ^ 2 +
        4 * twoPhaseQuadA b (v * Δt) * twoPhaseQuadC a b (v * Δt))) := rfl
@[simp, grind =] theorem twoPhaseAdvShiftPos_apply (a b v Δt : ℝ) :
    twoPhaseAdvShiftPos a b v Δt = 2 * twoPhaseQuadC a b (v * Δt) /
      (twoPhaseQuadB a b (v * Δt) + Real.sqrt (twoPhaseQuadB a b (v * Δt) ^ 2 +
        4 * twoPhaseQuadA b (v * Δt) * twoPhaseQuadC a b (v * Δt))) := rfl

/-- Exact node displacement $\Delta x = -1 + y$ for `b > 0` (`eq:solAdv1Ddiscr`, case 2). -/
def twoPhaseAdvSolDxPos (a b v Δt : ℝ) : ℝ := -1 + twoPhaseAdvShiftPos a b v Δt
theorem twoPhaseAdvSolDxPos_def (a b v : ℝ) :
    twoPhaseAdvSolDxPos a b v = fun Δt ↦ -1 + twoPhaseAdvShiftPos a b v Δt := rfl
@[simp, grind =] theorem twoPhaseAdvSolDxPos_apply (a b v Δt : ℝ) :
    twoPhaseAdvSolDxPos a b v Δt = -1 + twoPhaseAdvShiftPos a b v Δt := rfl

/-- Exact nodal value $U^1_{\Delta t}$ for `b > 0` (`eq:solAdv1Ddiscr`, case 2). -/
def twoPhaseAdvSolU1Pos (a b v Δt : ℝ) : ℝ :=
  (v * Δt * (4 * a + 3 * b + 3 * a * (v * Δt)) - 2 * b * twoPhaseAdvShiftPos a b v Δt) /
    (3 * twoPhaseAdvShiftPos a b v Δt + 5)
theorem twoPhaseAdvSolU1Pos_def (a b v : ℝ) :
    twoPhaseAdvSolU1Pos a b v = fun Δt ↦
      (v * Δt * (4 * a + 3 * b + 3 * a * (v * Δt)) - 2 * b * twoPhaseAdvShiftPos a b v Δt) /
        (3 * twoPhaseAdvShiftPos a b v Δt + 5) := rfl
@[simp, grind =] theorem twoPhaseAdvSolU1Pos_apply (a b v Δt : ℝ) :
    twoPhaseAdvSolU1Pos a b v Δt =
      (v * Δt * (4 * a + 3 * b + 3 * a * (v * Δt)) - 2 * b * twoPhaseAdvShiftPos a b v Δt) /
        (3 * twoPhaseAdvShiftPos a b v Δt + 5) := rfl

private lemma twoPhaseQuad_pos_of_tau_mem {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 < twoPhaseQuadA b τ ∧ 0 < twoPhaseQuadB a b τ ∧ 0 ≤ twoPhaseQuadC a b τ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [twoPhaseQuadA_apply]; nlinarith
  · rw [twoPhaseQuadB_apply]; have hτ2 : τ ^ 2 ≤ τ := by nlinarith
    nlinarith
  · rw [twoPhaseQuadC_apply]; have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
    exact mul_nonneg hτ0 (by nlinarith)

private lemma twoPhaseAdvShiftPos_quad_eq {a b v Δt : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτ0 : 0 ≤ v * Δt) (hτ1 : v * Δt ≤ 1) :
    twoPhaseQuadA b (v * Δt) * twoPhaseAdvShiftPos a b v Δt ^ 2 +
      twoPhaseQuadB a b (v * Δt) * twoPhaseAdvShiftPos a b v Δt -
      twoPhaseQuadC a b (v * Δt) = 0 := by
  set τ := v * Δt
  obtain ⟨hA, hB, hC⟩ := twoPhaseQuad_pos_of_tau_mem ha hb hτ0 hτ1
  set A := twoPhaseQuadA b τ; set B := twoPhaseQuadB a b τ; set C := twoPhaseQuadC a b τ
  have hdisc : 0 ≤ B ^ 2 + 4 * A * C := by positivity
  set S := Real.sqrt (B ^ 2 + 4 * A * C)
  have hS2 : S ^ 2 = B ^ 2 + 4 * A * C := Real.sq_sqrt hdisc
  have hSpos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hden : B + S ≠ 0 := by linarith
  rw [twoPhaseAdvShiftPos_apply]
  change A * (2 * C / (B + S)) ^ 2 + B * (2 * C / (B + S)) - C = 0
  have hnum : 4 * A * C ^ 2 + 2 * B * C * (B + S) - C * (B + S) ^ 2 = 0 := by
    have h0 : 4 * A * C + B ^ 2 - S ^ 2 = 0 := by linarith
    calc 4 * A * C ^ 2 + 2 * B * C * (B + S) - C * (B + S) ^ 2
        = C * (4 * A * C + B ^ 2 - S ^ 2) := by ring
      _ = 0 := by rw [h0, mul_zero]
  calc A * (2 * C / (B + S)) ^ 2 + B * (2 * C / (B + S)) - C
      = (4 * A * C ^ 2 + 2 * B * C * (B + S) - C * (B + S) ^ 2) / (B + S) ^ 2 := by
          field_simp [hden]; ring
    _ = 0 := by rw [hnum, zero_div]

private lemma twoPhaseAdvShiftPos_nonneg {a b v Δt : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτ0 : 0 ≤ v * Δt) (hτ1 : v * Δt ≤ 1) : 0 ≤ twoPhaseAdvShiftPos a b v Δt := by
  obtain ⟨_, hB, hC⟩ := twoPhaseQuad_pos_of_tau_mem ha hb hτ0 hτ1
  rw [twoPhaseAdvShiftPos_apply]
  have hS : 0 ≤ Real.sqrt (twoPhaseQuadB a b (v * Δt) ^ 2 +
      4 * twoPhaseQuadA b (v * Δt) * twoPhaseQuadC a b (v * Δt)) := Real.sqrt_nonneg _
  positivity

/-- Exact solvability of `TwoPhaseAdvWeakSystem` for `b > 0` (`eq:solAdv1Ddiscr`, case 2). -/
theorem twoPhaseAdvWeakSystem_b_pos_sol {a b v Δt : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv : 0 < v) (hΔt : 0 < Δt) (hτ1 : v * Δt ≤ 1) :
    TwoPhaseAdvWeakSystem a b v Δt (twoPhaseAdvSolU1Pos a b v Δt)
      (twoPhaseAdvSolDxPos a b v Δt) := by
  have hτ0 : 0 ≤ v * Δt := mul_nonneg (le_of_lt hv) (le_of_lt hΔt)
  set y := twoPhaseAdvShiftPos a b v Δt
  have hy0 : 0 ≤ y := twoPhaseAdvShiftPos_nonneg ha hb hτ0 hτ1
  have hden : 3 * y + 5 ≠ 0 := by linarith
  have hquad := twoPhaseAdvShiftPos_quad_eq ha hb hτ0 hτ1
  change twoPhaseQuadA b (v * Δt) * y ^ 2 + twoPhaseQuadB a b (v * Δt) * y -
    twoPhaseQuadC a b (v * Δt) = 0 at hquad
  simp only [twoPhaseQuadA_apply, twoPhaseQuadB_apply, twoPhaseQuadC_apply] at hquad
  rw [twoPhaseAdvWeakSystem_iff, twoPhaseAdvWeakResidual_one_eq _ _ _ _ _ _ (ne_of_gt hΔt),
    twoPhaseAdvWeakResidual_two_eq _ _ _ _ _ _ (ne_of_gt hΔt)]
  simp only [twoPhaseAdvSolU1Pos_apply, twoPhaseAdvSolDxPos_apply]
  change (((8 + 3 * (-1 + y)) *
        ((v * Δt * (4 * a + 3 * b + 3 * a * (v * Δt)) - 2 * b * y) / (3 * y + 5)) -
      (v * Δt * (4 * a + 3 * b + 3 * a * v * Δt) - 2 * b * (1 + (-1 + y)))) / 12 = 0) ∧
    (((2 + 3 * (-1 + y) - 3 * v * Δt) *
        ((v * Δt * (4 * a + 3 * b + 3 * a * (v * Δt)) - 2 * b * y) / (3 * y + 5)) -
      b * (-8 * (1 + (-1 + y)) + v * Δt * (10 + 3 * (-1 + y)) - 3 * (v * Δt) ^ 2)) / 12 = 0)
  constructor <;> · field_simp [hden]; linarith

/-- Limit of `twoPhaseAdvShiftPos a b v Δt` as `Δt → 0` is `0`. -/
theorem tendsto_twoPhaseAdvShiftPos_nhds (a b v : ℝ) (hb : 0 < b) :
    Tendsto (twoPhaseAdvShiftPos a b v) (𝓝 0) (𝓝 0) := by
  have hC : Continuous (fun Δt ↦ 2 * twoPhaseQuadC a b (v * Δt)) := by
    unfold twoPhaseQuadC; fun_prop
  have hB : Continuous (fun Δt ↦ twoPhaseQuadB a b (v * Δt)) := by
    unfold twoPhaseQuadB; fun_prop
  have hS : Continuous (fun Δt ↦ Real.sqrt (twoPhaseQuadB a b (v * Δt) ^ 2 +
      4 * twoPhaseQuadA b (v * Δt) * twoPhaseQuadC a b (v * Δt))) := by
    unfold twoPhaseQuadA twoPhaseQuadB twoPhaseQuadC; fun_prop
  have hden0 : twoPhaseQuadB a b (v * 0) +
      Real.sqrt (twoPhaseQuadB a b (v * 0) ^ 2 +
        4 * twoPhaseQuadA b (v * 0) * twoPhaseQuadC a b (v * 0)) ≠ 0 := by
    simp only [mul_zero, twoPhaseQuadB_apply, twoPhaseQuadA_apply, twoPhaseQuadC_apply,
      add_zero, zero_mul]
    rw [Real.sqrt_sq (by linarith)]; linarith
  have hquot : ContinuousAt (twoPhaseAdvShiftPos a b v) 0 :=
    hC.continuousAt.div (hB.continuousAt.add hS.continuousAt) hden0
  have h0 : (0 : ℝ) = twoPhaseAdvShiftPos a b v 0 := by
    simp [twoPhaseAdvShiftPos_apply, twoPhaseQuadC_apply]
  nth_rw 2 [h0]; exact hquot.tendsto

/-- Expected two-phase interface limit (`eq:solAdv1Ddiscr`, line 965): for `b > 0`,
$\lim_{\Delta t \to 0^+} \Delta x = -1$. -/
theorem tendsto_twoPhaseAdvSolDxPos_nhdsWithin (a b v : ℝ) (hb : 0 < b) :
    Tendsto (twoPhaseAdvSolDxPos a b v) (𝓝[>] 0) (𝓝 (-1)) := by
  have h := (tendsto_const_nhds (x := (-1 : ℝ))).add (tendsto_twoPhaseAdvShiftPos_nhds a b v hb)
  rw [add_zero] at h; exact h.mono_left nhdsWithin_le_nhds

/-- First-order slope of $\Delta x + 1$ as $\Delta t \to 0^+$ for `b > 0` (`eq:solAdv1Ddiscr`,
line 959): $\lim_{\Delta t \to 0^+} \frac{\Delta x - (-1)}{\Delta t} = \frac{2a + 19b}{21b} v$. -/
theorem tendsto_twoPhaseAdvSolDxPos_add_one_div_nhdsWithin (a b v : ℝ) (hb : 0 < b) :
    Tendsto (fun Δt ↦ (twoPhaseAdvSolDxPos a b v Δt - (-1)) / Δt) (𝓝[>] 0)
      (𝓝 ((2 * a + 19 * b) / (21 * b) * v)) := by
  let num : ℝ → ℝ := fun Δt ↦
    2 * v * (2 * (2 * a + 19 * b) + (15 * a - 6 * b) * (v * Δt) + 9 * a * (v * Δt) ^ 2)
  let den : ℝ → ℝ := fun Δt ↦
    twoPhaseQuadB a b (v * Δt) + Real.sqrt (twoPhaseQuadB a b (v * Δt) ^ 2 +
      4 * twoPhaseQuadA b (v * Δt) * twoPhaseQuadC a b (v * Δt))
  have hnum_cont : Continuous num := by dsimp [num]; fun_prop
  have hden_cont : Continuous den := by
    dsimp [den, twoPhaseQuadA, twoPhaseQuadB, twoPhaseQuadC]; fun_prop
  have hden0 : den 0 ≠ 0 := by
    simp only [den, mul_zero, twoPhaseQuadB_apply, twoPhaseQuadA_apply, twoPhaseQuadC_apply,
      add_zero, zero_mul]
    rw [Real.sqrt_sq (by linarith)]; linarith
  have hlim : Tendsto (fun Δt ↦ num Δt / den Δt) (𝓝[>] 0) (𝓝 (num 0 / den 0)) :=
    (hnum_cont.continuousAt.div hden_cont.continuousAt hden0).tendsto.mono_left nhdsWithin_le_nhds
  have hval : num 0 / den 0 = (2 * a + 19 * b) / (21 * b) * v := by
    simp only [num, den, mul_zero, twoPhaseQuadB_apply, twoPhaseQuadA_apply, twoPhaseQuadC_apply,
      add_zero, zero_mul]
    rw [Real.sqrt_sq (by linarith)]; field_simp [ne_of_gt hb]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
  simp only [twoPhaseAdvSolDxPos_apply, twoPhaseAdvShiftPos_apply, twoPhaseQuadC_apply, num, den]
  have hΔt0 : Δt ≠ 0 := ne_of_gt hΔt
  field_simp [hΔt0]; ring

private lemma isLittleO_nhdsWithin_zero_of_tendsto_div {f : ℝ → ℝ} {c L : ℝ}
    (h : Tendsto (fun Δt ↦ (f Δt - c) / Δt) (𝓝[>] 0) (𝓝 L)) :
    (fun Δt ↦ f Δt - (c + L * Δt)) =o[𝓝[>] 0] (fun Δt ↦ Δt) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt) h0
    exact absurd h0 (ne_of_gt hΔt))]
  have h' := h.sub_const L
  rw [sub_self] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
  have hΔt0 : Δt ≠ 0 := ne_of_gt hΔt
  field_simp [hΔt0]; ring

/-- Asymptotic expansion $\Delta x = -1 + \frac{2a + 19b}{21b} v \Delta t + o(\Delta t)$
as $\Delta t \to 0^+$ (`eq:solAdv1Ddiscr`, line 959). -/
theorem isLittleO_twoPhaseAdvSolDxPos (a b v : ℝ) (hb : 0 < b) :
    (fun Δt ↦ twoPhaseAdvSolDxPos a b v Δt - (-1 + (2 * a + 19 * b) / (21 * b) * v * Δt))
      =o[𝓝[>] 0] (fun Δt ↦ Δt) :=
  isLittleO_nhdsWithin_zero_of_tendsto_div
    (tendsto_twoPhaseAdvSolDxPos_add_one_div_nhdsWithin a b v hb)

/-- First-order slope of $U^1_{\Delta t}$ as $\Delta t \to 0^+$ for `b > 0` (`eq:solAdv1Ddiscr`,
line 958): $\lim_{\Delta t \to 0^+} \frac{U^1_{\Delta t}}{\Delta t} = \frac{16a + 5b}{21} v$. -/
theorem tendsto_twoPhaseAdvSolU1Pos_div_nhdsWithin (a b v : ℝ) (hb : 0 < b) :
    Tendsto (fun Δt ↦ twoPhaseAdvSolU1Pos a b v Δt / Δt) (𝓝[>] 0)
      (𝓝 ((16 * a + 5 * b) / 21 * v)) := by
  have hshift_div : Tendsto (fun Δt ↦ twoPhaseAdvShiftPos a b v Δt / Δt) (𝓝[>] 0)
      (𝓝 ((2 * a + 19 * b) / (21 * b) * v)) := by
    refine (tendsto_twoPhaseAdvSolDxPos_add_one_div_nhdsWithin a b v hb).congr fun Δt ↦ ?_
    simp [twoPhaseAdvSolDxPos_apply]
  have hshift0 := tendsto_twoPhaseAdvShiftPos_nhds a b v hb
  have hlin : Tendsto (fun Δt : ℝ ↦ v * (4 * a + 3 * b + 3 * a * (v * Δt))) (𝓝[>] 0)
      (𝓝 (v * (4 * a + 3 * b + 3 * a * (v * 0)))) :=
    (by fun_prop : Continuous fun Δt : ℝ ↦
      v * (4 * a + 3 * b + 3 * a * (v * Δt))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnum := hlin.sub (hshift_div.const_mul (2 * b))
  have hden : Tendsto (fun Δt ↦ 3 * twoPhaseAdvShiftPos a b v Δt + 5) (𝓝[>] 0) (𝓝 (3 * 0 + 5)) :=
    ((hshift0.const_mul 3).add_const 5).mono_left nhdsWithin_le_nhds
  have hquot := hnum.div hden (by norm_num)
  have hval : (v * (4 * a + 3 * b + 3 * a * (v * 0)) -
      2 * b * ((2 * a + 19 * b) / (21 * b) * v)) / (3 * 0 + 5) =
      (16 * a + 5 * b) / 21 * v := by field_simp [ne_of_gt hb]; ring
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
  have hΔt0 : Δt ≠ 0 := ne_of_gt hΔt
  simp only [Pi.div_apply, twoPhaseAdvSolU1Pos_apply]
  field_simp [hΔt0]

/-- Asymptotic expansion $U^1_{\Delta t} = \frac{16a + 5b}{21} v \Delta t + o(\Delta t)$
as $\Delta t \to 0^+$ (`eq:solAdv1Ddiscr`, line 958). -/
theorem isLittleO_twoPhaseAdvSolU1Pos (a b v : ℝ) (hb : 0 < b) :
    (fun Δt ↦ twoPhaseAdvSolU1Pos a b v Δt - (16 * a + 5 * b) / 21 * v * Δt)
      =o[𝓝[>] 0] (fun Δt ↦ Δt) := by
  have h : Tendsto (fun Δt ↦ (twoPhaseAdvSolU1Pos a b v Δt - 0) / Δt) (𝓝[>] 0)
      (𝓝 ((16 * a + 5 * b) / 21 * v)) := by
    simpa using tendsto_twoPhaseAdvSolU1Pos_div_nhdsWithin a b v hb
  simpa using isLittleO_nhdsWithin_zero_of_tendsto_div h

/-- Discrete space-time P1-ALE weak system on `[0, Δt]` under modified one-phase nodal velocity
with target $q^0_{N_2} = N_1$ (`W₂ = (1 + Δx) / Δt`, `eq:newWdefSimple`). -/
def OnePhaseAdvWeakSystem (a b v Δt U₁ Δx : ℝ) : Prop :=
  advWeakResidual a b v Δt U₁ Δx ((1 + Δx) / Δt) 1 = 0 ∧
    advWeakResidual a b v Δt U₁ Δx ((1 + Δx) / Δt) 2 = 0
theorem onePhaseAdvWeakSystem_def (a b v Δt U₁ Δx : ℝ) :
    OnePhaseAdvWeakSystem a b v Δt U₁ Δx ↔
      advWeakResidual a b v Δt U₁ Δx ((1 + Δx) / Δt) 1 = 0 ∧
        advWeakResidual a b v Δt U₁ Δx ((1 + Δx) / Δt) 2 = 0 := Iff.rfl
@[simp, grind =] theorem onePhaseAdvWeakSystem_iff (a b v Δt U₁ Δx : ℝ) :
    OnePhaseAdvWeakSystem a b v Δt U₁ Δx ↔
      advWeakResidual a b v Δt U₁ Δx ((1 + Δx) / Δt) 1 = 0 ∧
        advWeakResidual a b v Δt U₁ Δx ((1 + Δx) / Δt) 2 = 0 := Iff.rfl

private lemma onePhaseAdvWeakResidual_one_eq (a b v Δt U₁ Δx : ℝ) (hΔt : Δt ≠ 0) :
    advWeakResidual a b v Δt U₁ Δx ((1 + Δx) / Δt) 1 =
      ((7 + 3 * Δx) * U₁ - (v * Δt * (4 * a + 3 * b + 3 * a * v * Δt) -
        2 * b * (2 + Δx))) / 12 := by simp only [advWeakResidual_apply]; field_simp [hΔt]; ring

private lemma onePhaseAdvWeakResidual_two_eq (a b v Δt U₁ Δx : ℝ) (hΔt : Δt ≠ 0) :
    advWeakResidual a b v Δt U₁ Δx ((1 + Δx) / Δt) 2 =
      ((3 + 3 * Δx - 3 * v * Δt) * U₁ -
        b * (-12 - 8 * Δx + v * Δt * (11 + 3 * Δx) - 3 * (v * Δt) ^ 2)) / 12 := by
  simp only [advWeakResidual_apply]; field_simp [hΔt]; ring

/-- Closed-form nodal value $U^1_{\Delta t} = a v \Delta t$ for `b = 0` under modified one-phase
mesh velocity (`eq:resWuncorr2`). -/
def onePhaseAdvSolU1Zero (a v Δt : ℝ) : ℝ := a * v * Δt
theorem onePhaseAdvSolU1Zero_def (a v : ℝ) : onePhaseAdvSolU1Zero a v = fun Δt ↦ a * v * Δt := rfl
@[simp, grind =] theorem onePhaseAdvSolU1Zero_apply (a v Δt : ℝ) :
    onePhaseAdvSolU1Zero a v Δt = a * v * Δt := rfl

/-- Closed-form displacement $\Delta x = -1 + v \Delta t$ for `b = 0` under modified one-phase
mesh velocity (`eq:resWuncorr2`). -/
def onePhaseAdvSolDxZero (v Δt : ℝ) : ℝ := -1 + v * Δt
theorem onePhaseAdvSolDxZero_def (v : ℝ) : onePhaseAdvSolDxZero v = fun Δt ↦ -1 + v * Δt := rfl
@[simp, grind =] theorem onePhaseAdvSolDxZero_apply (v Δt : ℝ) :
    onePhaseAdvSolDxZero v Δt = -1 + v * Δt := rfl

/-- Exact solution of `OnePhaseAdvWeakSystem` for `b = 0` (`eq:resWuncorr2`). -/
theorem onePhaseAdvWeakSystem_b_zero_sol (a v Δt : ℝ) (hΔt : Δt ≠ 0) :
    OnePhaseAdvWeakSystem a 0 v Δt (onePhaseAdvSolU1Zero a v Δt)
      (onePhaseAdvSolDxZero v Δt) := by
  rw [onePhaseAdvWeakSystem_iff, onePhaseAdvWeakResidual_one_eq _ _ _ _ _ _ hΔt,
    onePhaseAdvWeakResidual_two_eq _ _ _ _ _ _ hΔt]
  simp only [onePhaseAdvSolU1Zero_apply, onePhaseAdvSolDxZero_apply]
  constructor <;> · ring

/-- Uniqueness and equivalence for `b = 0` under modified one-phase mesh velocity
(`eq:resWuncorr2`). -/
theorem onePhaseAdvWeakSystem_b_zero_iff (a v Δt U₁ Δx : ℝ) (hv : 0 < v) (hΔt : 0 < Δt)
    (hU : U₁ ≠ 0) :
    OnePhaseAdvWeakSystem a 0 v Δt U₁ Δx ↔
      U₁ = onePhaseAdvSolU1Zero a v Δt ∧ Δx = onePhaseAdvSolDxZero v Δt := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [onePhaseAdvWeakResidual_one_eq _ _ _ _ _ _ (ne_of_gt hΔt)] at h1
    rw [onePhaseAdvWeakResidual_two_eq _ _ _ _ _ _ (ne_of_gt hΔt)] at h2
    have h2' : (3 + 3 * Δx - 3 * v * Δt) * U₁ = 0 := by linarith
    have hdx : Δx = onePhaseAdvSolDxZero v Δt := by
      have := (mul_eq_zero.mp h2').resolve_right hU; rw [onePhaseAdvSolDxZero_apply]; linarith
    have hden : 4 + 3 * v * Δt ≠ 0 := by nlinarith
    have h1' : (7 + 3 * Δx) * U₁ = v * Δt * (4 * a + 3 * a * v * Δt) := by linarith
    rw [hdx, onePhaseAdvSolDxZero_apply] at h1'
    exact ⟨by rw [onePhaseAdvSolU1Zero_apply]; apply mul_left_cancel₀ hden; linarith, hdx⟩
  · rintro ⟨rfl, rfl⟩; exact onePhaseAdvWeakSystem_b_zero_sol a v Δt (ne_of_gt hΔt)

/-- Convergence of the modified one-phase displacement (`eq:resWuncorr2`, line 1067):
$\lim_{\Delta t \to 0^+} \Delta x = -1$ ($N_2 \to N_1$ as $\Delta t \to 0^+$). -/
theorem tendsto_onePhaseAdvSolDxZero_nhdsWithin (v : ℝ) :
    Tendsto (onePhaseAdvSolDxZero v) (𝓝[>] 0) (𝓝 (-1)) := by
  have hcont : Continuous (onePhaseAdvSolDxZero v) := by unfold onePhaseAdvSolDxZero; fun_prop
  have h0 : onePhaseAdvSolDxZero v 0 = -1 := by simp [onePhaseAdvSolDxZero_apply]
  rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Exact interface position (`eq:resWuncorr2`): at $t = \Delta t$, node $N_2$ sits at
$X(N_2, \Delta t) = 1 + \Delta x = v \Delta t$, matching the exact traveling front. -/
theorem onePhase_interface_pos_eq (v Δt : ℝ) (hΔt : Δt ≠ 0) :
    advNodePos (onePhaseAdvSolDxZero v Δt) Δt 2 Δt = v * Δt := by
  simp only [advNodePos_apply, onePhaseAdvSolDxZero_apply]; field_simp [hΔt]; ring

end DiscreteAdvection1D

end Papers.arxiv_2501_03083
