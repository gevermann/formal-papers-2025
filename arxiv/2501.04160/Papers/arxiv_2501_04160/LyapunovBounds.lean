module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristian F. Nino, Omkar Sudhir Patil, Christopher D. Petersen, Sean Phillips, and Warren E. Dixon,
"Collaborative Spacecraft Servicing under Partial Feedback using Lyapunov-based Deep Neural
Networks", arXiv:2501.04160 (v1), https://arxiv.org/abs/2501.04160. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_04160.EnsembleDynamics
public import Papers.arxiv_2501_04160.LbDNN

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Lyapunov Candidate, Compact Domain Inclusions, and Closed-Loop Derivative Bounds

This module formalizes the Lyapunov function candidate, invariant set hierarchy, and closed-loop
derivative inequalities from Section 5 of `arXiv:2501.04160v1`:

- Compact trajectory ball `localDomain` (`\mathcal{D}`, `eq:Local Domain`), stabilizing initial
  condition ball `stabilizingSet` (`\mathcal{S}`, `eq:initial conditions`), uniformly ultimately
  bounded (UUB) ball `uubSet` (`\mathcal{U}`, `eq:equilibrium set`), UAT compact input radius
  `upsilonRadius` (`\Upsilon`, line 1022), and strict set inclusions `\mathcal{U} \subset`
  `\mathcal{S} \subset \mathcal{D}` under `FeasibleDomainBound` (line 908).
- Input norm bound `norm_pack6_η_ζhat_le_upsilonRadius` (`\Vert \kappa_i \Vert \le \Upsilon`,
  line 1027), velocity estimate norm bound `norm_stack3_ζhat_le` (`eq:zetaHat`), and Lipschitz
  dynamics mismatch bound `norm_stack3_ftilde_le` (`eq:fTilde`).
- Lyapunov candidate `lyapunovV` (`eq:Lyapunov`) and Rayleigh quotient sandwich
  `lyapunovV_rayleigh_sandwich` (`eq: RQ`).
- Ensemble Krstic projection inequality `ensemble_krsticProj_ineq` (`eq:projection inequality`) and
  exact closed-loop Lyapunov derivative `lyapunovV_hasDerivAt` (`eq:Vdot`).

## Main declarations

- `upsilonRadius`, `localDomain`, `stabilizingSet`, `uubSet`, `FeasibleDomainBound`
- `FeasibleDomainBound.uubSet_subset_stabilizingSet`,
  `FeasibleDomainBound.stabilizingSet_subset_localDomain`
- `norm_stack3_relPosError_le`, `norm_stack3_ζhat_le`, `norm_pack6_η_ζhat_le_upsilonRadius`,
  `norm_stack3_ftilde_le_on_ball`, `norm_stack3_ftilde_le`
- `lyapunovV`, `inv_posDef_quadratic_sandwich`, `lyapunovV_rayleigh_sandwich`
- `ensemble_krsticProj_ineq`, `lyapunovV_hasDerivAt`

## Source correspondence

- Section 4.1 & Section 5 (`\label{eq:Omega}`, line 1022, line 1027): `upsilonRadius`,
  `norm_pack6_η_ζhat_le_upsilonRadius`.
- Section 5 (`\label{eq:Local Domain}`, `\label{eq:initial conditions}`,
  `\label{eq:equilibrium set}`, line 908): `localDomain`, `stabilizingSet`, `uubSet`,
  `FeasibleDomainBound`.
- Section 5 (`\label{eq:Lyapunov}`, `\label{eq: RQ}`): `lyapunovV`,
  `lyapunovV_rayleigh_sandwich`.
- Section 5 (`\label{eq:Vdot}`, `\label{eq:projection inequality}`, `\label{eq:zetaHat}`,
  `\label{eq:fTilde}`): `ensemble_krsticProj_ineq`, `lyapunovV_hasDerivAt`, `norm_stack3_ζhat_le`,
  `norm_stack3_ftilde_le`.

The UAT compact input radius is `\Upsilon = (\overline{\lambda}_{\mathcal{H}}(k_1 + 2) + k_3 +
2)\chi`,
and the dynamics mismatch bound `norm_stack3_ftilde_le` holds for general `0 \le k_1` with the
factor-`2` contribution from `\hat{\zeta}_i` entering both `f_0` and `f_i`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_04160

/-! ### 1. Invariant Sets `\mathcal{D}`, `\mathcal{S}`, `\mathcal{U}`, and UAT Radius `\Upsilon` -/

section InvariantSets

/-- UAT compact input radius `\Upsilon = (\overline{\lambda}_{\mathcal{H}}(k_1 + 2) + k_3 + 2)\chi`
bounding `\Vert \kappa_i \Vert \le \Vert \eta_i \Vert + \Vert \hat{\zeta}_i \Vert` on
`\mathcal{D}` (`main.tex` lines 1022 & 1027). -/
def upsilonRadius (lamHBar k1 k3 χ : ℝ) : ℝ :=
  (lamHBar * (k1 + 2) + k3 + 2) * χ

lemma upsilonRadius_def (lamHBar k1 k3 χ : ℝ) :
    upsilonRadius lamHBar k1 k3 χ = (lamHBar * (k1 + 2) + k3 + 2) * χ := rfl

/-- Compact trajectory domain `\mathcal{D} = \{z \in \mathbb{R}^\varphi : \Vert z \Vert \le \chi\}`
(`eq:Local Domain`, line 824). -/
def localDomain {N p : ℕ} (χ : ℝ) : Set (ClosedLoopState N p) :=
  {z | z.norm ≤ χ}

/-- Set of stabilizing initial conditions
`\mathcal{S} = \{z : \Vert z \Vert \le \sqrt{(\lambda_1/\lambda_2)\chi^2 - \delta/\lambda_3}\}`
(`eq:initial conditions`, line 875). -/
noncomputable def stabilizingSet {N p : ℕ} (lam1 lam2 lam3 δ χ : ℝ) : Set (ClosedLoopState N p) :=
  {z | z.norm ≤ Real.sqrt ((lam1 / lam2) * χ ^ 2 - δ / lam3)}

lemma stabilizingSet_def {N p : ℕ} (lam1 lam2 lam3 δ χ : ℝ) :
    stabilizingSet (N := N) (p := p) lam1 lam2 lam3 δ χ =
      {z | z.norm ≤ Real.sqrt ((lam1 / lam2) * χ ^ 2 - δ / lam3)} := rfl

/-- Uniformly ultimately bounded (UUB) target set
`\mathcal{U} = \{z : \Vert z \Vert \le \sqrt{(\lambda_2/\lambda_1)(\delta/\lambda_3)}\}`
(`eq:equilibrium set`, line 880). -/
noncomputable def uubSet {N p : ℕ} (lam1 lam2 lam3 δ : ℝ) : Set (ClosedLoopState N p) :=
  {z | z.norm ≤ Real.sqrt ((lam2 / lam1) * (δ / lam3))}

/-- Domain feasibility condition (`main.tex` line 908):
`\chi > \sqrt{(\lambda_2/\lambda_1)(\delta/\lambda_3)}\sqrt{\lambda_2/\lambda_1 + 1}`. -/
def FeasibleDomainBound (lam1 lam2 lam3 δ χ : ℝ) : Prop :=
  Real.sqrt ((lam2 / lam1) * (δ / lam3)) * Real.sqrt (lam2 / lam1 + 1) < χ

lemma FeasibleDomainBound_def (lam1 lam2 lam3 δ χ : ℝ) :
    FeasibleDomainBound lam1 lam2 lam3 δ χ =
      (Real.sqrt ((lam2 / lam1) * (δ / lam3)) * Real.sqrt (lam2 / lam1 + 1) < χ) := rfl

/-- Squaring `FeasibleDomainBound` yields `(\lambda_2/\lambda_1)(\delta/\lambda_3) <`
`(\lambda_1/\lambda_2)\chi^2 - \delta/\lambda_3`, ensuring `\mathcal{S}` is nonempty and contains
`\mathcal{U}`. -/
theorem FeasibleDomainBound.uub_lt_radicand {lam1 lam2 lam3 δ χ : ℝ}
    (h1 : 0 < lam1) (h12 : lam1 ≤ lam2) (h3 : 0 < lam3) (hδ : 0 < δ)
    (hfeas : FeasibleDomainBound lam1 lam2 lam3 δ χ) :
    (lam2 / lam1) * (δ / lam3) < (lam1 / lam2) * χ ^ 2 - δ / lam3 := by
  have h2 : 0 < lam2 := lt_of_lt_of_le h1 h12
  have hq : 0 < lam2 / lam1 := div_pos h2 h1
  have hd : 0 < δ / lam3 := div_pos hδ h3
  have hprod_nn : 0 ≤ Real.sqrt ((lam2 / lam1) * (δ / lam3)) * Real.sqrt (lam2 / lam1 + 1) := by
    positivity
  have hχ_pos : 0 < χ := lt_of_le_of_lt hprod_nn hfeas
  have hsq : (Real.sqrt ((lam2 / lam1) * (δ / lam3)) * Real.sqrt (lam2 / lam1 + 1)) ^ 2 < χ ^ 2 :=
    pow_lt_pow_left₀ hfeas hprod_nn two_ne_zero
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have hmul : (lam1 / lam2) * ((lam2 / lam1) * (δ / lam3) * (lam2 / lam1 + 1)) <
      (lam1 / lam2) * χ ^ 2 :=
    mul_lt_mul_of_pos_left hsq (div_pos h1 h2)
  have hid : (lam1 / lam2) * ((lam2 / lam1) * (δ / lam3) * (lam2 / lam1 + 1)) =
      (lam2 / lam1) * (δ / lam3) + δ / lam3 := by
    field_simp [h1.ne', h2.ne', h3.ne']
  linarith

/-- Under `FeasibleDomainBound`, `\mathcal{U} \subseteq \mathcal{S}` (`main.tex` line 1029). -/
theorem FeasibleDomainBound.uubSet_subset_stabilizingSet {N p : ℕ} {lam1 lam2 lam3 δ χ : ℝ}
    (h1 : 0 < lam1) (h12 : lam1 ≤ lam2) (h3 : 0 < lam3) (hδ : 0 < δ)
    (hfeas : FeasibleDomainBound lam1 lam2 lam3 δ χ) :
    uubSet (N := N) (p := p) lam1 lam2 lam3 δ ⊆ stabilizingSet lam1 lam2 lam3 δ χ := by
  intro z hz
  have hlt := hfeas.uub_lt_radicand h1 h12 h3 hδ
  exact hz.trans (Real.sqrt_le_sqrt hlt.le)

/-- Under `FeasibleDomainBound`, `\mathcal{S} \subseteq \mathcal{D}` (`main.tex` line 1029). -/
theorem FeasibleDomainBound.stabilizingSet_subset_localDomain {N p : ℕ} {lam1 lam2 lam3 δ χ : ℝ}
    (h1 : 0 < lam1) (h12 : lam1 ≤ lam2) (h3 : 0 < lam3) (hδ : 0 < δ)
    (hfeas : FeasibleDomainBound lam1 lam2 lam3 δ χ) :
    stabilizingSet (N := N) (p := p) lam1 lam2 lam3 δ χ ⊆ localDomain χ := by
  intro z hz
  have h2 : 0 < lam2 := lt_of_lt_of_le h1 h12
  have hprod_nn : 0 ≤ Real.sqrt ((lam2 / lam1) * (δ / lam3)) * Real.sqrt (lam2 / lam1 + 1) := by
    positivity
  have hχ_pos : 0 < χ := lt_of_le_of_lt hprod_nn hfeas
  have hrad_lt : (lam1 / lam2) * χ ^ 2 - δ / lam3 < χ ^ 2 := by
    have hdiv_le : lam1 / lam2 ≤ 1 := (div_le_one h2).mpr h12
    have hpos : 0 < δ / lam3 := div_pos hδ h3
    nlinarith [sq_nonneg χ]
  exact hz.trans ((Real.sqrt_le_sqrt hrad_lt.le).trans_eq (Real.sqrt_sq hχ_pos.le))

/-- Under `FeasibleDomainBound`, `(\lambda_2 \delta)/\lambda_3 < \lambda_1 \chi^2`, ensuring the
UUB invariant ball lies strictly inside the Lyapunov level set `\{V \le \lambda_1 \chi^2\}`. -/
theorem FeasibleDomainBound.steady_lyapunov_lt_barrier {lam1 lam2 lam3 δ χ : ℝ}
    (h1 : 0 < lam1) (h12 : lam1 ≤ lam2) (h3 : 0 < lam3) (hδ : 0 < δ)
    (hfeas : FeasibleDomainBound lam1 lam2 lam3 δ χ) :
    (lam2 * δ) / lam3 < lam1 * χ ^ 2 := by
  have h2 : 0 < lam2 := lt_of_lt_of_le h1 h12
  have hlt := hfeas.uub_lt_radicand h1 h12 h3 hδ
  have hmul : lam2 * ((lam2 / lam1) * (δ / lam3)) < lam2 * ((lam1 / lam2) * χ ^ 2 - δ / lam3) :=
    mul_lt_mul_of_pos_left hlt h2
  have h1' : lam2 * ((lam1 / lam2) * χ ^ 2 - δ / lam3) = lam1 * χ ^ 2 - (lam2 * δ) / lam3 := by
    field_simp [h2.ne', h3.ne']
  have h2' : 0 ≤ lam2 * ((lam2 / lam1) * (δ / lam3)) := by positivity
  linarith

end InvariantSets

/-! ### 2. Ensemble Norm Bounds (`\eta`, `\hat{\zeta}`, `\kappa_i`, and `\tilde{f}`) -/

section EnsembleNormBounds

/-- Ensemble relative position error norm bound
`\Vert \eta \Vert \le \overline{\lambda}_{\mathcal{H}} \Vert e \Vert`. -/
theorem norm_stack3_relPosError_le {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (q0 : EuclideanSpace ℝ (Fin 3)) (q : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ‖stack3 (relPosError G b C q0 q)‖ ≤
      maxEigInteraction G b C * ‖stack3 (fun i ↦ trackingError q0 (q i))‖ := by
  rw [stack3_relPosError_eq]
  exact norm_interactionMatrix_toEuclideanLin_le G hb C _

/-- Ensemble velocity estimate norm bound (`eq:zetaHat`, line 947):
`\Vert \hat{\zeta} \Vert \le k_1 \overline{\lambda}_{\mathcal{H}}\Vert e \Vert +`
`\overline{\lambda}_{\mathcal{H}}\Vert r \Vert + k_3 \Vert \tilde{\eta} \Vert +`
`\Vert \tilde{r} \Vert + \Vert \rho \Vert` (for `0 \le k_1` and `0 \le k_3`). -/
theorem norm_stack3_ζhat_le {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    {k1 k3 : ℝ} (hk1 : 0 ≤ k1) (hk3 : 0 ≤ k3)
    (q0 q0dot : EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → EuclideanSpace ℝ (Fin 3)) :
    let z : ClosedLoopState N 0 :=
      closedLoopStateOfTraj G b C 0 k1 k3 (fun _ ↦ q0) (fun _ ↦ q0dot)
        (fun i _ ↦ q i) (fun i _ ↦ qdot i) (fun i _ ↦ ηhat i) (fun i _ ↦ ζhat i)
        (fun i _ ↦ ρ i) 0 0
    ‖stack3 ζhat‖ ≤
      k1 * maxEigInteraction G b C * ‖z.e‖ + maxEigInteraction G b C * ‖z.r‖ +
        k3 * ‖z.ηtilde‖ + ‖z.rtilde‖ + ‖z.ρ‖ := by
  dsimp only
  simp only [closedLoopStateOfTraj_e, closedLoopStateOfTraj_r, closedLoopStateOfTraj_ηtilde,
    closedLoopStateOfTraj_rtilde, closedLoopStateOfTraj_ρ]
  have hdecomp :
      stack3 ζhat =
        (interactionMatrix G b C).toEuclideanLin
            (stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)) -
          k1 • stack3 (relPosError G b C q0 q) +
          k3 • stack3 (fun i ↦ relPosError G b C q0 q i - ηhat i) +
          stack3 ρ -
          stack3 (fun i ↦
            (relPosError G b C q0dot qdot i - ζhat i) +
              k3 • (relPosError G b C q0 q i - ηhat i) + ρ i) := by
    rw [interactionMatrix_stack3_filteredError]
    ext ⟨i, a⟩
    simp only [stack3_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdecomp]
  have h1 : ‖(interactionMatrix G b C).toEuclideanLin
      (stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i))‖ ≤
      maxEigInteraction G b C *
        ‖stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)‖ :=
    norm_interactionMatrix_toEuclideanLin_le G hb C _
  have h2 : ‖k1 • stack3 (relPosError G b C q0 q)‖ ≤
      k1 * maxEigInteraction G b C * ‖stack3 fun i ↦ trackingError q0 (q i)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hk1]
    calc k1 * ‖stack3 (relPosError G b C q0 q)‖
        ≤ k1 * (maxEigInteraction G b C * ‖stack3 fun i ↦ trackingError q0 (q i)‖) :=
          mul_le_mul_of_nonneg_left (norm_stack3_relPosError_le G hb C q0 q) hk1
      _ = k1 * maxEigInteraction G b C * ‖stack3 fun i ↦ trackingError q0 (q i)‖ := by ring
  have h3 : ‖k3 • stack3 (fun i ↦ relPosError G b C q0 q i - ηhat i)‖ =
      k3 * ‖stack3 (fun i ↦ relPosError G b C q0 q i - ηhat i)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hk3]
  have htri :
      ‖(interactionMatrix G b C).toEuclideanLin
            (stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)) -
          k1 • stack3 (relPosError G b C q0 q) +
          k3 • stack3 (fun i ↦ relPosError G b C q0 q i - ηhat i) +
          stack3 ρ -
          stack3 (fun i ↦
            (relPosError G b C q0dot qdot i - ζhat i) +
              k3 • (relPosError G b C q0 q i - ηhat i) + ρ i)‖ ≤
        ‖(interactionMatrix G b C).toEuclideanLin
            (stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i))‖ +
          ‖k1 • stack3 (relPosError G b C q0 q)‖ +
          ‖k3 • stack3 (fun i ↦ relPosError G b C q0 q i - ηhat i)‖ +
          ‖stack3 ρ‖ +
          ‖stack3 (fun i ↦
            (relPosError G b C q0dot qdot i - ζhat i) +
              k3 • (relPosError G b C q0 q i - ηhat i) + ρ i)‖ := by
    calc _ ≤ ‖(interactionMatrix G b C).toEuclideanLin
              (stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)) -
            k1 • stack3 (relPosError G b C q0 q) +
            k3 • stack3 (fun i ↦ relPosError G b C q0 q i - ηhat i) +
            stack3 ρ‖ +
          ‖stack3 (fun i ↦
            (relPosError G b C q0dot qdot i - ζhat i) +
              k3 • (relPosError G b C q0 q i - ηhat i) + ρ i)‖ := norm_sub_le _ _
      _ ≤ ‖(interactionMatrix G b C).toEuclideanLin
              (stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)) -
            k1 • stack3 (relPosError G b C q0 q) +
            k3 • stack3 (fun i ↦ relPosError G b C q0 q i - ηhat i)‖ +
          ‖stack3 ρ‖ + _ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖(interactionMatrix G b C).toEuclideanLin
              (stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)) -
            k1 • stack3 (relPosError G b C q0 q)‖ +
          ‖k3 • stack3 (fun i ↦ relPosError G b C q0 q i - ηhat i)‖ + _ + _ := by
            gcongr; exact norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  linarith

/-- UAT compact ball containment (`main.tex` line 1027): whenever `z \in \mathcal{D}`,
`\Vert \kappa_i \Vert = \Vert [\eta_i^T, \hat{\zeta}_i^T]^T \Vert \le \Upsilon` for all
`i \in \mathcal{V}`. -/
theorem norm_pack6_η_ζhat_le_upsilonRadius {N p : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (θstar : Fin N → EuclideanSpace ℝ (Fin p)) {k1 k3 χ : ℝ}
    (hk1 : 0 ≤ k1) (hk3 : 0 ≤ k3)
    (q0 q0dot : EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → EuclideanSpace ℝ (Fin p))
    (hzD : closedLoopStateOfTraj G b C θstar k1 k3 (fun _ ↦ q0) (fun _ ↦ q0dot)
      (fun i _ ↦ q i) (fun i _ ↦ qdot i) (fun i _ ↦ ηhat i) (fun i _ ↦ ζhat i)
      (fun i _ ↦ ρ i) (fun i _ ↦ θhat i) 0 ∈ localDomain χ) (i : Fin N) :
    ‖pack6 (relPosError G b C q0 q i) (ζhat i)‖ ≤
      upsilonRadius (maxEigInteraction G b C) k1 k3 χ := by
  set z := closedLoopStateOfTraj G b C θstar k1 k3 (fun _ ↦ q0) (fun _ ↦ q0dot)
    (fun i _ ↦ q i) (fun i _ ↦ qdot i) (fun i _ ↦ ηhat i) (fun i _ ↦ ζhat i)
    (fun i _ ↦ ρ i) (fun i _ ↦ θhat i) 0
  have hlamH_nn : 0 ≤ maxEigInteraction G b C :=
    (posSemidef_interactionMatrix G hb C).eigenvalues₀_nonneg _
  have hηi : ‖relPosError G b C q0 q i‖ ≤ maxEigInteraction G b C * χ := by
    have h1 : ‖relPosError G b C q0 q i‖ ≤ ‖stack3 (relPosError G b C q0 q)‖ := by
      simpa using norm_unstack3_le (stack3 (relPosError G b C q0 q)) i
    have h2 : ‖stack3 (relPosError G b C q0 q)‖ ≤ maxEigInteraction G b C * ‖z.e‖ :=
      norm_stack3_relPosError_le G hb C q0 q
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (z.norm_e_le.trans hzD) hlamH_nn))
  have hζ_stack := norm_stack3_ζhat_le G hb C hk1 hk3 q0 q0dot q qdot ηhat ζhat ρ
  have hζi : ‖ζhat i‖ ≤ (maxEigInteraction G b C * (k1 + 1) + k3 + 2) * χ := by
    have h1 : ‖ζhat i‖ ≤ ‖stack3 ζhat‖ := by
      simpa using norm_unstack3_le (stack3 ζhat) i
    have he : ‖z.e‖ ≤ χ := z.norm_e_le.trans hzD
    have hr : ‖z.r‖ ≤ χ := z.norm_r_le.trans hzD
    have hηt : ‖z.ηtilde‖ ≤ χ := z.norm_ηtilde_le.trans hzD
    have hrt : ‖z.rtilde‖ ≤ χ := z.norm_rtilde_le.trans hzD
    have hρ : ‖z.ρ‖ ≤ χ := z.norm_ρ_le.trans hzD
    have hmul1 : k1 * maxEigInteraction G b C * ‖z.e‖ ≤ k1 * maxEigInteraction G b C * χ :=
      mul_le_mul_of_nonneg_left he (by positivity)
    have hmul2 : maxEigInteraction G b C * ‖z.r‖ ≤ maxEigInteraction G b C * χ :=
      mul_le_mul_of_nonneg_left hr hlamH_nn
    have hmul3 : k3 * ‖z.ηtilde‖ ≤ k3 * χ :=
      mul_le_mul_of_nonneg_left hηt hk3
    calc ‖ζhat i‖ ≤ ‖stack3 ζhat‖ := h1
      _ ≤ k1 * maxEigInteraction G b C * ‖z.e‖ + maxEigInteraction G b C * ‖z.r‖ +
            k3 * ‖z.ηtilde‖ + ‖z.rtilde‖ + ‖z.ρ‖ := hζ_stack
      _ ≤ k1 * maxEigInteraction G b C * χ + maxEigInteraction G b C * χ +
            k3 * χ + χ + χ := by linarith
      _ = (maxEigInteraction G b C * (k1 + 1) + k3 + 2) * χ := by ring
  calc ‖pack6 (relPosError G b C q0 q i) (ζhat i)‖
      ≤ ‖relPosError G b C q0 q i‖ + ‖ζhat i‖ := norm_pack6_le_add _ _
    _ ≤ maxEigInteraction G b C * χ + (maxEigInteraction G b C * (k1 + 1) + k3 + 2) * χ :=
          add_le_add hηi hζi
    _ = (maxEigInteraction G b C * (k1 + 2) + k3 + 2) * χ := by ring

/-- Local Lipschitz dynamics mismatch bound on a closed ball (`eq:fTilde`, line 953 for general
`0 \le k_1`): whenever `f0` and `f i` are `LipschitzOnWith LNN` on `closedBall 0 R` and
`(q0, q0dot)`, `(\eta_i, \hat{\zeta}_i)`, and `(q_i, \dot{q}_i)` all lie inside `closedBall 0 R`,
`\Vert \tilde{f} \Vert \le L N ((1 + k_1)(2\overline{\lambda}_{\mathcal{H}} + 1)\Vert e \Vert +`
`(2\overline{\lambda}_{\mathcal{H}} + 1)\Vert r \Vert + 2 k_3 \Vert \tilde{\eta} \Vert +`
`2 \Vert \tilde{r} \Vert + 2 \Vert \rho \Vert + 2 N (\overline{q}_0 + \overline{\dot{q}}_0))`. -/
theorem norm_stack3_ftilde_le_on_ball {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    {f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3)}
    {f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3)}
    {R : ℝ} {LNN : NNReal}
    (hf0 : LipschitzOnWith LNN f0 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R))
    (hf : ∀ i, LipschitzOnWith LNN (f i) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R))
    {k1 k3 q0Bar q0DotBar : ℝ} (hk1 : 0 ≤ k1) (hk3 : 0 ≤ k3)
    {q0 q0dot : EuclideanSpace ℝ (Fin 3)} (hq0 : ‖q0‖ ≤ q0Bar) (hq0dot : ‖q0dot‖ ≤ q0DotBar)
    (q qdot ηhat ζhat ρ : Fin N → EuclideanSpace ℝ (Fin 3))
    (hq0_ball : pack6 q0 q0dot ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R)
    (hκ_ball : ∀ i, pack6 (relPosError G b C q0 q i) (ζhat i) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R)
    (hq_ball : ∀ i, pack6 (q i) (qdot i) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R) :
    let L : ℝ := (LNN : ℝ)
    let lamHBar := maxEigInteraction G b C
    let z : ClosedLoopState N 0 :=
      closedLoopStateOfTraj G b C 0 k1 k3 (fun _ ↦ q0) (fun _ ↦ q0dot)
        (fun i _ ↦ q i) (fun i _ ↦ qdot i) (fun i _ ↦ ηhat i) (fun i _ ↦ ζhat i)
        (fun i _ ↦ ρ i) 0 0
    let ftilde := stack3 fun i ↦
      let κi := pack6 (relPosError G b C q0 q i) (ζhat i)
      f0 (pack6 q0 q0dot) - f0 κi + f i κi - f i (pack6 (q i) (qdot i))
    ‖ftilde‖ ≤
      L * (N : ℝ) *
        ((1 + k1) * (2 * lamHBar + 1) * ‖z.e‖ + (2 * lamHBar + 1) * ‖z.r‖ +
          2 * k3 * ‖z.ηtilde‖ + 2 * ‖z.rtilde‖ + 2 * ‖z.ρ‖ +
          2 * (N : ℝ) * (q0Bar + q0DotBar)) := by
  dsimp only
  simp only [closedLoopStateOfTraj_e, closedLoopStateOfTraj_r, closedLoopStateOfTraj_ηtilde,
    closedLoopStateOfTraj_rtilde, closedLoopStateOfTraj_ρ]
  set L : ℝ := (LNN : ℝ)
  set lamHBar := maxEigInteraction G b C
  have hL_nn : 0 ≤ L := LNN.coe_nonneg
  have hlamH_nn : 0 ≤ lamHBar := (posSemidef_interactionMatrix G hb C).eigenvalues₀_nonneg _
  have hagent : ∀ i : Fin N,
      ‖f0 (pack6 q0 q0dot) - f0 (pack6 (relPosError G b C q0 q i) (ζhat i)) +
          f i (pack6 (relPosError G b C q0 q i) (ζhat i)) - f i (pack6 (q i) (qdot i))‖ ≤
        L * (2 * ‖relPosError G b C q0 q i‖ + 2 * ‖ζhat i‖ +
          (1 + k1) * ‖trackingError q0 (q i)‖ + ‖(q0dot - qdot i) + k1 • trackingError q0 (q i)‖ +
          2 * (q0Bar + q0DotBar)) := by
    intro i
    set κi := pack6 (relPosError G b C q0 q i) (ζhat i)
    have h1 : ‖f0 (pack6 q0 q0dot) - f0 κi‖ ≤ L * ‖pack6 q0 q0dot - κi‖ := by
      simpa [dist_eq_norm, L] using hf0.dist_le_mul (pack6 q0 q0dot) hq0_ball κi (hκ_ball i)
    have h2 : ‖f i κi - f i (pack6 (q i) (qdot i))‖ ≤ L * ‖κi - pack6 (q i) (qdot i)‖ := by
      simpa [dist_eq_norm, L] using
        (hf i).dist_le_mul κi (hκ_ball i) (pack6 (q i) (qdot i)) (hq_ball i)
    have hsplit :
        f0 (pack6 q0 q0dot) - f0 κi + f i κi - f i (pack6 (q i) (qdot i)) =
          (f0 (pack6 q0 q0dot) - f0 κi) + (f i κi - f i (pack6 (q i) (qdot i))) := by abel
    have hd1 : ‖pack6 q0 q0dot - κi‖ ≤
        ‖q0‖ + ‖relPosError G b C q0 q i‖ + ‖q0dot‖ + ‖ζhat i‖ := by
      have heq : pack6 q0 q0dot - κi =
          pack6 (q0 - relPosError G b C q0 q i) (q0dot - ζhat i) := by
        dsimp only [κi]
        exact pack6_sub q0 q0dot (relPosError G b C q0 q i) (ζhat i)
      rw [heq]
      calc ‖pack6 (q0 - relPosError G b C q0 q i) (q0dot - ζhat i)‖
          ≤ ‖q0 - relPosError G b C q0 q i‖ + ‖q0dot - ζhat i‖ := norm_pack6_le_add _ _
        _ ≤ (‖q0‖ + ‖relPosError G b C q0 q i‖) + (‖q0dot‖ + ‖ζhat i‖) :=
              add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
        _ = ‖q0‖ + ‖relPosError G b C q0 q i‖ + ‖q0dot‖ + ‖ζhat i‖ := by ring
    have hd2 : ‖κi - pack6 (q i) (qdot i)‖ ≤
        ‖relPosError G b C q0 q i‖ + ‖q0‖ + (1 + k1) * ‖trackingError q0 (q i)‖ +
          ‖ζhat i‖ + ‖q0dot‖ + ‖(q0dot - qdot i) + k1 • trackingError q0 (q i)‖ := by
      have heq : κi - pack6 (q i) (qdot i) =
          pack6 (relPosError G b C q0 q i - q i) (ζhat i - qdot i) := by
        dsimp only [κi]
        exact pack6_sub (relPosError G b C q0 q i) (ζhat i) (q i) (qdot i)
      have hpos : relPosError G b C q0 q i - q i =
          relPosError G b C q0 q i - q0 + trackingError q0 (q i) := by
        rw [trackingError_def]; abel
      have hvel : ζhat i - qdot i =
          ζhat i - q0dot + ((q0dot - qdot i) + k1 • trackingError q0 (q i)) -
            k1 • trackingError q0 (q i) := by
        abel
      rw [heq]
      have hp_bd : ‖relPosError G b C q0 q i - q i‖ ≤
          ‖relPosError G b C q0 q i‖ + ‖q0‖ + ‖trackingError q0 (q i)‖ := by
        rw [hpos]
        calc ‖relPosError G b C q0 q i - q0 + trackingError q0 (q i)‖
            ≤ ‖relPosError G b C q0 q i - q0‖ + ‖trackingError q0 (q i)‖ := norm_add_le _ _
          _ ≤ ‖relPosError G b C q0 q i‖ + ‖q0‖ + ‖trackingError q0 (q i)‖ := by
                gcongr; exact norm_sub_le _ _
      have hv_bd : ‖ζhat i - qdot i‖ ≤
          ‖ζhat i‖ + ‖q0dot‖ + ‖(q0dot - qdot i) + k1 • trackingError q0 (q i)‖ +
            k1 * ‖trackingError q0 (q i)‖ := by
        have hk1_norm : ‖k1 • trackingError q0 (q i)‖ = k1 * ‖trackingError q0 (q i)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hk1]
        rw [hvel]
        calc ‖ζhat i - q0dot + ((q0dot - qdot i) + k1 • trackingError q0 (q i)) -
              k1 • trackingError q0 (q i)‖
            ≤ ‖ζhat i - q0dot + ((q0dot - qdot i) + k1 • trackingError q0 (q i))‖ +
                ‖k1 • trackingError q0 (q i)‖ := norm_sub_le _ _
          _ ≤ ‖ζhat i - q0dot‖ + ‖(q0dot - qdot i) + k1 • trackingError q0 (q i)‖ +
                k1 * ‖trackingError q0 (q i)‖ := by
                  rw [hk1_norm]; gcongr; exact norm_add_le _ _
          _ ≤ ‖ζhat i‖ + ‖q0dot‖ + ‖(q0dot - qdot i) + k1 • trackingError q0 (q i)‖ +
                k1 * ‖trackingError q0 (q i)‖ := by gcongr; exact norm_sub_le _ _
      calc ‖pack6 (relPosError G b C q0 q i - q i) (ζhat i - qdot i)‖
          ≤ ‖relPosError G b C q0 q i - q i‖ + ‖ζhat i - qdot i‖ := norm_pack6_le_add _ _
        _ ≤ _ := by linarith
    have htri : ‖f0 (pack6 q0 q0dot) - f0 κi + f i κi - f i (pack6 (q i) (qdot i))‖ ≤
        L * (‖pack6 q0 q0dot - κi‖ + ‖κi - pack6 (q i) (qdot i)‖) := by
      rw [hsplit]
      calc ‖(f0 (pack6 q0 q0dot) - f0 κi) + (f i κi - f i (pack6 (q i) (qdot i)))‖
          ≤ ‖f0 (pack6 q0 q0dot) - f0 κi‖ + ‖f i κi - f i (pack6 (q i) (qdot i))‖ :=
              norm_add_le _ _
        _ ≤ L * ‖pack6 q0 q0dot - κi‖ + L * ‖κi - pack6 (q i) (qdot i)‖ := add_le_add h1 h2
        _ = L * (‖pack6 q0 q0dot - κi‖ + ‖κi - pack6 (q i) (qdot i)‖) := by ring
    refine htri.trans (mul_le_mul_of_nonneg_left ?_ hL_nn)
    linarith [hq0, hq0dot]
  have hsum_norm :
      ‖stack3 fun i ↦
        let κi := pack6 (relPosError G b C q0 q i) (ζhat i)
        f0 (pack6 q0 q0dot) - f0 κi + f i κi - f i (pack6 (q i) (qdot i))‖ ≤
      ∑ i : Fin N,
        ‖f0 (pack6 q0 q0dot) - f0 (pack6 (relPosError G b C q0 q i) (ζhat i)) +
          f i (pack6 (relPosError G b C q0 q i) (ζhat i)) - f i (pack6 (q i) (qdot i))‖ := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    rw [norm_sq_stack3]
    set g : Fin N → ℝ := fun i ↦
      ‖f0 (pack6 q0 q0dot) - f0 (pack6 (relPosError G b C q0 q i) (ζhat i)) +
        f i (pack6 (relPosError G b C q0 q i) (ζhat i)) - f i (pack6 (q i) (qdot i))‖
    have hg : ∀ i, 0 ≤ g i := fun _ ↦ norm_nonneg _
    change ∑ i ∈ (Finset.univ : Finset (Fin N)), g i ^ 2 ≤
      (∑ i ∈ (Finset.univ : Finset (Fin N)), g i) ^ 2
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hs_nn : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg fun i _ ↦ hg i
      nlinarith [hg a]
  have hsum_le :
      (∑ i : Fin N,
        ‖f0 (pack6 q0 q0dot) - f0 (pack6 (relPosError G b C q0 q i) (ζhat i)) +
          f i (pack6 (relPosError G b C q0 q i) (ζhat i)) - f i (pack6 (q i) (qdot i))‖) ≤
      L * (N : ℝ) *
        (2 * ‖stack3 (relPosError G b C q0 q)‖ + 2 * ‖stack3 ζhat‖ +
          (1 + k1) * ‖stack3 fun i ↦ trackingError q0 (q i)‖ +
          ‖stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)‖ +
          2 * (q0Bar + q0DotBar)) := by
    calc (∑ i : Fin N, _)
        ≤ ∑ i : Fin N,
            L * (2 * ‖relPosError G b C q0 q i‖ + 2 * ‖ζhat i‖ +
              (1 + k1) * ‖trackingError q0 (q i)‖ +
              ‖(q0dot - qdot i) + k1 • trackingError q0 (q i)‖ +
              2 * (q0Bar + q0DotBar)) := Finset.sum_le_sum fun i _ ↦ hagent i
      _ = L * (2 * ∑ i : Fin N, ‖relPosError G b C q0 q i‖ +
            2 * ∑ i : Fin N, ‖ζhat i‖ +
            (1 + k1) * ∑ i : Fin N, ‖trackingError q0 (q i)‖ +
            ∑ i : Fin N, ‖(q0dot - qdot i) + k1 • trackingError q0 (q i)‖ +
            ∑ _i : Fin N, 2 * (q0Bar + q0DotBar)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ L * (2 * ((N : ℝ) * ‖stack3 (relPosError G b C q0 q)‖) +
            2 * ((N : ℝ) * ‖stack3 ζhat‖) +
            (1 + k1) * ((N : ℝ) * ‖stack3 fun i ↦ trackingError q0 (q i)‖) +
            (N : ℝ) * ‖stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)‖ +
            (N : ℝ) * (2 * (q0Bar + q0DotBar))) := by
            refine mul_le_mul_of_nonneg_left ?_ hL_nn
            have s1 := sum_norm_le_mul_norm_stack3 (relPosError G b C q0 q)
            have s2 := sum_norm_le_mul_norm_stack3 ζhat
            have s3 := sum_norm_le_mul_norm_stack3 (fun i ↦ trackingError q0 (q i))
            have s4 := sum_norm_le_mul_norm_stack3
              (fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i))
            have s1' := mul_le_mul_of_nonneg_left s1 (by norm_num : (0 : ℝ) ≤ 2)
            have s2' := mul_le_mul_of_nonneg_left s2 (by norm_num : (0 : ℝ) ≤ 2)
            have s3' := mul_le_mul_of_nonneg_left s3 (by linarith : 0 ≤ 1 + k1)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            linarith only [s1', s2', s3', s4]
      _ = L * (N : ℝ) *
            (2 * ‖stack3 (relPosError G b C q0 q)‖ + 2 * ‖stack3 ζhat‖ +
              (1 + k1) * ‖stack3 fun i ↦ trackingError q0 (q i)‖ +
              ‖stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)‖ +
              2 * (q0Bar + q0DotBar)) := by ring
  have hη_bd : 2 * ‖stack3 (relPosError G b C q0 q)‖ ≤
      2 * lamHBar * ‖stack3 fun i ↦ trackingError q0 (q i)‖ := by
    calc 2 * ‖stack3 (relPosError G b C q0 q)‖
        ≤ 2 * (lamHBar * ‖stack3 fun i ↦ trackingError q0 (q i)‖) := by
          gcongr
          exact norm_stack3_relPosError_le G hb C q0 q
      _ = 2 * lamHBar * ‖stack3 fun i ↦ trackingError q0 (q i)‖ := by ring
  have hζ_bd_raw := norm_stack3_ζhat_le G hb C hk1 hk3 q0 q0dot q qdot ηhat ζhat ρ
  dsimp only at hζ_bd_raw
  simp only [closedLoopStateOfTraj_e, closedLoopStateOfTraj_r, closedLoopStateOfTraj_ηtilde,
    closedLoopStateOfTraj_rtilde, closedLoopStateOfTraj_ρ] at hζ_bd_raw
  have hζ_bd : 2 * ‖stack3 ζhat‖ ≤
      2 * k1 * lamHBar * ‖stack3 fun i ↦ trackingError q0 (q i)‖ +
        2 * lamHBar * ‖stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)‖ +
        2 * k3 * ‖stack3 fun i ↦ relPosError G b C q0 q i - ηhat i‖ +
        2 * ‖stack3 fun i ↦
          (relPosError G b C q0dot qdot i - ζhat i) +
            k3 • (relPosError G b C q0 q i - ηhat i) + ρ i‖ +
        2 * ‖stack3 ρ‖ := by
    calc 2 * ‖stack3 ζhat‖
        ≤ 2 * (k1 * lamHBar * ‖stack3 fun i ↦ trackingError q0 (q i)‖ +
            lamHBar * ‖stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)‖ +
            k3 * ‖stack3 fun i ↦ relPosError G b C q0 q i - ηhat i‖ +
            ‖stack3 fun i ↦
              (relPosError G b C q0dot qdot i - ζhat i) +
                k3 • (relPosError G b C q0 q i - ηhat i) + ρ i‖ +
            ‖stack3 ρ‖) := by gcongr
      _ = _ := by ring
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hq0_nn : 0 ≤ q0Bar + q0DotBar := by
    linarith [norm_nonneg q0, norm_nonneg q0dot, hq0, hq0dot]
  have hN_lin : 2 * (q0Bar + q0DotBar) ≤ 2 * (N : ℝ) * (q0Bar + q0DotBar) := by
    nlinarith
  refine hsum_norm.trans
    (hsum_le.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL_nn (Nat.cast_nonneg N))))
  set eN := ‖stack3 fun i ↦ trackingError q0 (q i)‖
  set rN := ‖stack3 fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)‖
  set ηtN := ‖stack3 fun i ↦ relPosError G b C q0 q i - ηhat i‖
  set rtN := ‖stack3 fun i ↦
    (relPosError G b C q0dot qdot i - ζhat i) +
      k3 • (relPosError G b C q0 q i - ηhat i) + ρ i‖
  calc 2 * ‖stack3 (relPosError G b C q0 q)‖ + 2 * ‖stack3 ζhat‖ + (1 + k1) * eN + rN +
        2 * (q0Bar + q0DotBar)
      ≤ 2 * lamHBar * eN +
          (2 * k1 * lamHBar * eN + 2 * lamHBar * rN + 2 * k3 * ηtN + 2 * rtN + 2 * ‖stack3 ρ‖) +
          (1 + k1) * eN + rN + 2 * (N : ℝ) * (q0Bar + q0DotBar) := by
        gcongr
    _ = (1 + k1) * (2 * lamHBar + 1) * eN + (2 * lamHBar + 1) * rN + 2 * k3 * ηtN +
          2 * rtN + 2 * ‖stack3 ρ‖ + 2 * (N : ℝ) * (q0Bar + q0DotBar) := by ring

/-- Global Lipschitz corollary of `norm_stack3_ftilde_le_on_ball` (`eq:fTilde`, line 953 for
general `0 \le k_1`). -/
theorem norm_stack3_ftilde_le {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    {f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3)}
    {f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3)}
    {LNN : NNReal} (hf0 : LipschitzWith LNN f0) (hf : ∀ i, LipschitzWith LNN (f i))
    {k1 k3 q0Bar q0DotBar : ℝ} (hk1 : 0 ≤ k1) (hk3 : 0 ≤ k3)
    {q0 q0dot : EuclideanSpace ℝ (Fin 3)} (hq0 : ‖q0‖ ≤ q0Bar) (hq0dot : ‖q0dot‖ ≤ q0DotBar)
    (q qdot ηhat ζhat ρ : Fin N → EuclideanSpace ℝ (Fin 3)) :
    let L : ℝ := (LNN : ℝ)
    let lamHBar := maxEigInteraction G b C
    let z : ClosedLoopState N 0 :=
      closedLoopStateOfTraj G b C 0 k1 k3 (fun _ ↦ q0) (fun _ ↦ q0dot)
        (fun i _ ↦ q i) (fun i _ ↦ qdot i) (fun i _ ↦ ηhat i) (fun i _ ↦ ζhat i)
        (fun i _ ↦ ρ i) 0 0
    let ftilde := stack3 fun i ↦
      let κi := pack6 (relPosError G b C q0 q i) (ζhat i)
      f0 (pack6 q0 q0dot) - f0 κi + f i κi - f i (pack6 (q i) (qdot i))
    ‖ftilde‖ ≤
      L * (N : ℝ) *
        ((1 + k1) * (2 * lamHBar + 1) * ‖z.e‖ + (2 * lamHBar + 1) * ‖z.r‖ +
          2 * k3 * ‖z.ηtilde‖ + 2 * ‖z.rtilde‖ + 2 * ‖z.ρ‖ +
          2 * (N : ℝ) * (q0Bar + q0DotBar)) := by
  let g : Fin N → ℝ := fun i ↦
    max ‖pack6 (relPosError G b C q0 q i) (ζhat i)‖ ‖pack6 (q i) (qdot i)‖
  let R : ℝ := max ‖pack6 q0 q0dot‖ (Finset.univ.sup' Finset.univ_nonempty g)
  refine norm_stack3_ftilde_le_on_ball G hb C (hf0.lipschitzOnWith (s := Metric.closedBall 0 R))
    (fun i ↦ (hf i).lipschitzOnWith (s := Metric.closedBall 0 R)) hk1 hk3 hq0 hq0dot q qdot
    ηhat ζhat ρ ?_ ?_ ?_
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_left ‖pack6 q0 q0dot‖ (Finset.univ.sup' Finset.univ_nonempty g)
  · intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_left _ _).trans
      ((Finset.le_sup' g (Finset.mem_univ i)).trans (le_max_right ‖pack6 q0 q0dot‖ _))
  · intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_right _ _).trans
      ((Finset.le_sup' g (Finset.mem_univ i)).trans (le_max_right ‖pack6 q0 q0dot‖ _))

end EnsembleNormBounds

/-! ### 3. Lyapunov Function Candidate and Rayleigh Quotient Bounds (`eq:Lyapunov`, `eq: RQ`) -/

section LyapunovCandidate

/-- Quadratic Lyapunov function candidate
`V(z) = \frac{1}{2} z^T P z = \frac{1}{2}(\Vert e \Vert^2 + \Vert r \Vert^2 +`
`\Vert \tilde{\eta} \Vert^2 + \Vert \tilde{r} \Vert^2 + \Vert \rho \Vert^2 +`
`\sum_{i=1}^N \langle \tilde{\theta}_i, \Gamma_i^{-1} \tilde{\theta}_i \rangle)`
(`eq:Lyapunov`, line 846). -/
noncomputable def lyapunovV {N p : ℕ} (Γ : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (z : ClosedLoopState N p) : ℝ :=
  (1 / 2 : ℝ) * (‖z.e‖ ^ 2 + ‖z.r‖ ^ 2 + ‖z.ηtilde‖ ^ 2 + ‖z.rtilde‖ ^ 2 + ‖z.ρ‖ ^ 2 +
    ∑ i : Fin N, ⟪z.θtilde i, (Γ i)⁻¹.toEuclideanLin (z.θtilde i)⟫_ℝ)

/-- Inverse Rayleigh quotient sandwich for a symmetric positive-definite `p × p` matrix `Γ`:
`\lambda_{\max}(\Gamma)^{-1} \Vert v \Vert^2 \le \langle v, \Gamma^{-1} v \rangle \le`
`\lambda_{\min}(\Gamma)^{-1} \Vert v \Vert^2`. -/
theorem inv_posDef_quadratic_sandwich {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (v : EuclideanSpace ℝ (Fin p)) :
    let lamMin := hΓ.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let lamMax := hΓ.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    lamMax⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, Γ⁻¹.toEuclideanLin v⟫_ℝ ∧
      ⟪v, Γ⁻¹.toEuclideanLin v⟫_ℝ ≤ lamMin⁻¹ * ‖v‖ ^ 2 := by
  dsimp only
  set lamMin := hΓ.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMax := hΓ.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  let idxMin : Fin (Fintype.card (Fin p)) :=
    ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlamMin_pos : 0 < lamMin := by
    have heq : lamMin = hΓ.isHermitian.eigenvalues (e idxMin) :=
      (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hΓ.isHermitian idxMin).symm
    rw [heq]
    exact hΓ.eigenvalues_pos _
  have hlamMax_pos : 0 < lamMax :=
    lt_of_lt_of_le hlamMin_pos (hΓ.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
  have hinv_cancel : ∀ w : EuclideanSpace ℝ (Fin p), Γ.toEuclideanLin (Γ⁻¹.toEuclideanLin w) = w :=
    fun w ↦ by
      have := hΓ.isUnit.invertible
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  let b := hΓ.isHermitian.eigenvectorBasis
  let μ := hΓ.isHermitian.eigenvalues
  have hμ_bounds : ∀ k, lamMin ≤ μ k ∧ μ k ≤ lamMax := fun k ↦ by
    have heq : μ k = hΓ.isHermitian.eigenvalues₀ (e.symm k) := by
      have h1 := Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hΓ.isHermitian (e.symm k)
      rw [e.apply_symm_apply] at h1
      exact h1.symm
    rw [heq]
    exact ⟨hΓ.isHermitian.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm k).isLt),
      hΓ.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)⟩
  have hinv_basis : ∀ k, Γ⁻¹.toEuclideanLin (b k) = (μ k)⁻¹ • b k := fun k ↦ by
    have hμk_ne : μ k ≠ 0 := (lt_of_lt_of_le hlamMin_pos (hμ_bounds k).1).ne'
    have hmul : Γ.toEuclideanLin (b k) = μ k • b k := by
      ext i
      exact congrFun (hΓ.isHermitian.mulVec_eigenvectorBasis k) i
    have h1 := congrArg Γ⁻¹.toEuclideanLin hmul
    rw [map_smul] at h1
    have hcancel_b : Γ⁻¹.toEuclideanLin (Γ.toEuclideanLin (b k)) = b k := by
      have := hΓ.isUnit.invertible
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hcancel_b] at h1
    calc Γ⁻¹.toEuclideanLin (b k)
        = (μ k)⁻¹ • (μ k • Γ⁻¹.toEuclideanLin (b k)) := by
            rw [smul_smul, inv_mul_cancel₀ hμk_ne, one_smul]
      _ = (μ k)⁻¹ • b k := by rw [← h1]
  have hv_sum : v = ∑ k, b.repr v k • b k := (b.sum_repr v).symm
  have hquad_eq : ⟪v, Γ⁻¹.toEuclideanLin v⟫_ℝ = ∑ k, (μ k)⁻¹ * (b.repr v k) ^ 2 := by
    conv_lhs => rw [hv_sum]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    have hsingle :
        (∑ l : Fin p, ⟪b.repr v k • b k, Γ⁻¹.toEuclideanLin (b.repr v l • b l)⟫_ℝ) =
          ⟪b.repr v k • b k, Γ⁻¹.toEuclideanLin (b.repr v k • b k)⟫_ℝ := by
      refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
      rw [map_smul, hinv_basis, smul_smul, inner_smul_left, inner_smul_right,
        b.orthonormal.2 (Ne.symm hlk), mul_zero, mul_zero]
    rw [hsingle, map_smul, hinv_basis, smul_smul, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow,
      mul_one]
    ring
  have hnorm_eq : ‖v‖ ^ 2 = ∑ k, (b.repr v k) ^ 2 := by
    have h1 := b.repr.norm_map v
    rw [← h1, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hquad_eq, hnorm_eq, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun k _ ↦ ?_, Finset.sum_le_sum fun k _ ↦ ?_⟩
  · have hle := inv_anti₀ (lt_of_lt_of_le hlamMin_pos (hμ_bounds k).1) (hμ_bounds k).2
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · have hle := inv_anti₀ hlamMin_pos (hμ_bounds k).1
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Rayleigh quotient sandwich for `V(z)` (`eq: RQ`, line 853):
`\lambda_1 \Vert z \Vert^2 \le V(z) \le \lambda_2 \Vert z \Vert^2`. -/
theorem lyapunovV_rayleigh_sandwich {N p : ℕ} [NeZero p]
    {Γ : Fin N → Matrix (Fin p) (Fin p) ℝ} (hΓ : ∀ i, (Γ i).PosDef)
    {lamInvMin lamInvMax : ℝ}
    (hlow : ∀ i, lamInvMin ≤
      ((hΓ i).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)⁻¹)
    (hhigh : ∀ i,
      ((hΓ i).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ ≤ lamInvMax)
    (z : ClosedLoopState N p) :
    let lam1 := (1 / 2 : ℝ) * min 1 lamInvMin
    let lam2 := (1 / 2 : ℝ) * max 1 lamInvMax
    lam1 * z.normSq ≤ lyapunovV Γ z ∧ lyapunovV Γ z ≤ lam2 * z.normSq := by
  dsimp only
  have h2lam1_1 : 2 * ((1 / 2 : ℝ) * min 1 lamInvMin) ≤ 1 := by
    linarith [min_le_left (1 : ℝ) lamInvMin]
  have h2lam1_2 : 2 * ((1 / 2 : ℝ) * min 1 lamInvMin) ≤ lamInvMin := by
    linarith [min_le_right (1 : ℝ) lamInvMin]
  have h2lam2_1 : 1 ≤ 2 * ((1 / 2 : ℝ) * max 1 lamInvMax) := by
    linarith [le_max_left (1 : ℝ) lamInvMax]
  have h2lam2_2 : lamInvMax ≤ 2 * ((1 / 2 : ℝ) * max 1 lamInvMax) := by
    linarith [le_max_right (1 : ℝ) lamInvMax]
  have hsum_low :
      (2 * ((1 / 2 : ℝ) * min 1 lamInvMin)) * ∑ i : Fin N, ‖z.θtilde i‖ ^ 2 ≤
        ∑ i : Fin N, ⟪z.θtilde i, (Γ i)⁻¹.toEuclideanLin (z.θtilde i)⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsw := (inv_posDef_quadratic_sandwich (hΓ i) (z.θtilde i)).1
    exact (mul_le_mul_of_nonneg_right (h2lam1_2.trans (hlow i)) (sq_nonneg _)).trans hsw
  have hsum_high :
      (∑ i : Fin N, ⟪z.θtilde i, (Γ i)⁻¹.toEuclideanLin (z.θtilde i)⟫_ℝ) ≤
        (2 * ((1 / 2 : ℝ) * max 1 lamInvMax)) * ∑ i : Fin N, ‖z.θtilde i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsw := (inv_posDef_quadratic_sandwich (hΓ i) (z.θtilde i)).2
    exact hsw.trans (mul_le_mul_of_nonneg_right ((hhigh i).trans h2lam2_2) (sq_nonneg _))
  have hnonneg_base :
      0 ≤ ‖z.e‖ ^ 2 + ‖z.r‖ ^ 2 + ‖z.ηtilde‖ ^ 2 + ‖z.rtilde‖ ^ 2 + ‖z.ρ‖ ^ 2 := by
    positivity
  unfold lyapunovV
  rw [ClosedLoopState.normSq_def]
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

end LyapunovCandidate

/-! ### 4. Ensemble Projection Inequality & Lyapunov Derivative (`eq:Vdot`–`eq:vDot-3`) -/

section LyapunovDerivative

/-- Ensemble Krstic projection inequality (`eq:projection inequality`, line 930):
`-\sum_{i=1}^N \langle \tilde{\theta}_i, \Gamma_i^{-1} \mathrm{proj}(\Theta_i, \hat{\theta}_i)`
`\rangle \le -\sum_{i=1}^N \langle \tilde{\theta}_i, D_{\hat{\theta}_i}\Phi_i^T`
`(\hat{\zeta}_i + k_1 \eta_i) \rangle + k_6 \langle \tilde{\theta}, \mathcal{J} \theta^*`
`\rangle - k_6 \langle \tilde{\theta}, \mathcal{J} \tilde{\theta} \rangle`. -/
theorem ensemble_krsticProj_ineq {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {Γ : Fin N → Matrix (Fin p) (Fin p) ℝ} (hΓ : ∀ i, (Γ i).PosDef)
    {θbar eps : ℝ} (hθ : 0 < θbar) (heps : 0 < eps)
    {θstar : Fin N → EuclideanSpace ℝ (Fin p)} (hstar : ∀ i, ‖θstar i‖ ≤ θbar)
    (DΦ : Fin N → (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (k1 k6 : ℝ) (η ζhat : Fin N → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → EuclideanSpace ℝ (Fin p)) :
    let θtilde := fun i ↦ θstar i - θhat i
    let τ := fun i ↦
      (DΦ i).adjoint (ζhat i + k1 • η i) -
        k6 • (θhat i - ∑ j ∈ G.neighborFinset i, (θhat j - θhat i))
    (-∑ i : Fin N,
        ⟪θtilde i, (Γ i)⁻¹.toEuclideanLin (krsticProj (Γ i) θbar eps (τ i) (θhat i))⟫_ℝ) ≤
      (-∑ i : Fin N, ⟪θtilde i, (DΦ i).adjoint (ζhat i + k1 • η i)⟫_ℝ) +
        k6 * ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θstar)⟫_ℝ -
        k6 * ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θtilde)⟫_ℝ := by
  dsimp only
  set θtilde := fun i ↦ θstar i - θhat i
  set τ := fun i ↦
    (DΦ i).adjoint (ζhat i + k1 • η i) -
      k6 • (θhat i - ∑ j ∈ G.neighborFinset i, (θhat j - θhat i))
  have hsum_le :
      (-∑ i : Fin N,
          ⟪θtilde i, (Γ i)⁻¹.toEuclideanLin (krsticProj (Γ i) θbar eps (τ i) (θhat i))⟫_ℝ) ≤
        -∑ i : Fin N, ⟪θtilde i, τ i⟫_ℝ := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ inner_inv_krsticProj_le (hΓ i) hθ heps (hstar i)
  have hJ_split :
      ∀ i : Fin N,
        θhat i - ∑ j ∈ G.neighborFinset i, (θhat j - θhat i) =
          unstackP ((paramInteractionMatrix G p).toEuclideanLin (stackP θstar)) i -
            unstackP ((paramInteractionMatrix G p).toEuclideanLin (stackP θtilde)) i := by
    intro i
    rw [unstackP_paramInteractionMatrix_toEuclideanLin,
      unstackP_paramInteractionMatrix_toEuclideanLin]
    ext c
    have hsum_apply : ∀ (S : Finset (Fin N)) (f : Fin N → EuclideanSpace ℝ (Fin p)),
        (∑ j ∈ S, f j).ofLp c = ∑ j ∈ S, (f j).ofLp c := fun S f ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simp [Finset.sum_insert hj, ih]
    simp only [θtilde, PiLp.sub_apply]
    rw [hsum_apply, hsum_apply, hsum_apply]
    simp only [PiLp.sub_apply]
    have hdiff :
        (∑ j ∈ G.neighborFinset i, ((θstar j).ofLp c - (θhat j).ofLp c -
          ((θstar i).ofLp c - (θhat i).ofLp c))) =
          (∑ j ∈ G.neighborFinset i, ((θstar j).ofLp c - (θstar i).ofLp c)) -
            (∑ j ∈ G.neighborFinset i, ((θhat j).ofLp c - (θhat i).ofLp c)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdiff]
    ring
  have hrhs_eq :
      (-∑ i : Fin N, ⟪θtilde i, τ i⟫_ℝ) =
        (-∑ i : Fin N, ⟪θtilde i, (DΦ i).adjoint (ζhat i + k1 • η i)⟫_ℝ) +
          k6 * ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θstar)⟫_ℝ -
          k6 * ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θtilde)⟫_ℝ := by
    have hJ1 : ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θstar)⟫_ℝ =
        ∑ i : Fin N, ⟪θtilde i,
          unstackP ((paramInteractionMatrix G p).toEuclideanLin (stackP θstar)) i⟫_ℝ := by
      simpa [stackP_unstackP] using
        inner_stackP θtilde
          (unstackP ((paramInteractionMatrix G p).toEuclideanLin (stackP θstar)))
    have hJ2 : ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θtilde)⟫_ℝ =
        ∑ i : Fin N, ⟪θtilde i,
          unstackP ((paramInteractionMatrix G p).toEuclideanLin (stackP θtilde)) i⟫_ℝ := by
      simpa [stackP_unstackP] using
        inner_stackP θtilde
          (unstackP ((paramInteractionMatrix G p).toEuclideanLin (stackP θtilde)))
    rw [hJ1, hJ2, Finset.mul_sum, Finset.mul_sum]
    conv_rhs =>
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [τ]
    rw [hJ_split i, inner_sub_right, inner_smul_right, inner_sub_right]
    ring
  exact hsum_le.trans_eq hrhs_eq

private lemma lyapunovV_deriv_algebra {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k1 k2 k3 k4 k5 : ℝ) (θsum1 θsum2 : ℝ)
    (e0 r0 ηt0 rt0 ρ0 dΦ0 Hrv0 Hrhs0 rhs0 : E)
    (hDΦ : ⟪r0, dΦ0⟫_ℝ = θsum1) :
    (1 / 2 : ℝ) *
        (2 * ⟪e0, r0 - k1 • e0⟫_ℝ +
         2 * ⟪r0, dΦ0 - k2 • Hrv0 + k2 • rt0 + k1 • r0 - k1 ^ 2 • e0 + rhs0⟫_ℝ +
         2 * ⟪ηt0, rt0 - k3 • ηt0 - ρ0⟫_ℝ +
         2 * ⟪rt0, Hrhs0 + (k3 + k4) • ρ0 - ηt0 - k4 • rt0⟫_ℝ +
         2 * ⟪ρ0, ηt0 - (k3 + k4) • rt0 - k5 • ρ0⟫_ℝ +
         2 * θsum2) =
      -k1 * ‖e0‖ ^ 2 - k2 * ⟪r0, Hrv0⟫_ℝ - k3 * ‖ηt0‖ ^ 2 - k4 * ‖rt0‖ ^ 2 - k5 * ‖ρ0‖ ^ 2 +
        (1 - k1 ^ 2) * ⟪r0, e0⟫_ℝ + k2 * ⟪r0, rt0⟫_ℝ + k1 * ‖r0‖ ^ 2 +
        θsum1 + ⟪rt0, Hrhs0⟫_ℝ + ⟪r0, rhs0⟫_ℝ + θsum2 := by
  simp only [inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hre : ⟪e0, r0⟫_ℝ = ⟪r0, e0⟫_ℝ := real_inner_comm _ _
  have hηρ : ⟪ηt0, ρ0⟫_ℝ = ⟪ρ0, ηt0⟫_ℝ := real_inner_comm _ _
  have hrtρ : ⟪rt0, ρ0⟫_ℝ = ⟪ρ0, rt0⟫_ℝ := real_inner_comm _ _
  have hηrt : ⟪ηt0, rt0⟫_ℝ = ⟪rt0, ηt0⟫_ℝ := real_inner_comm _ _
  rw [hDΦ, hre, hηρ, hrtρ, hηrt]
  ring

/-- Right-hand side of the exact closed-loop Lyapunov derivative (`eq:Vdot`, line 917). -/
noncomputable def lyapunovVDerivRHS {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (Γ : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (DΦ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin p) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (θstar : Fin N → EuclideanSpace ℝ (Fin p))
    (ε : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (R1 : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (θbar eps k1 k2 k3 k4 k5 k6 : ℝ)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) : ℝ :=
  let z := closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t;
  let κ := fun i ↦ pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t);
  let h := stack3 fun i ↦ f0 (κ i) - f i (κ i);
  let ftilde := stack3 fun i ↦
    f0 (pack6 (q0 t) (q0dot t)) - f0 (κ i) + f i (κ i) - f i (pack6 (q i t) (qdot i t));
  let Δ := stack3 fun i ↦ R1 i (z.θtilde i) (κ i) + ε i (κ i);
  let τ := fun i ↦
    (DΦ i (κ i) (θhat i t)).adjoint
      (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i) -
      k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t));
  -k1 * ‖z.e‖ ^ 2 -
    k2 * ⟪z.r, (interactionMatrix G b C).toEuclideanLin z.r⟫_ℝ -
    k3 * ‖z.ηtilde‖ ^ 2 - k4 * ‖z.rtilde‖ ^ 2 - k5 * ‖z.ρ‖ ^ 2 +
    (1 - k1 ^ 2) * ⟪z.r, z.e⟫_ℝ + k2 * ⟪z.r, z.rtilde⟫_ℝ +
    k1 * ‖z.r‖ ^ 2 +
    (∑ i : Fin N, ⟪z.θtilde i, (DΦ i (κ i) (θhat i t)).adjoint (unstack3 z.r i)⟫_ℝ) +
    ⟪z.rtilde,
      (interactionMatrix G b C).toEuclideanLin (h - stack3 (fun _ ↦ ω t) + ftilde)⟫_ℝ +
    ⟪z.r, Δ - stack3 (fun _ ↦ ω t) + ftilde⟫_ℝ -
    ∑ i : Fin N,
      ⟪z.θtilde i, (Γ i)⁻¹.toEuclideanLin (krsticProj (Γ i) θbar eps (τ i) (θhat i t))⟫_ℝ

lemma lyapunovVDerivRHS_def {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (Γ : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (DΦ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin p) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (θstar : Fin N → EuclideanSpace ℝ (Fin p))
    (ε : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (R1 : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (θbar eps k1 k2 k3 k4 k5 k6 : ℝ)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    lyapunovVDerivRHS G b C Γ f0 f ω DΦ θstar ε R1 θbar eps k1 k2 k3 k4 k5 k6
      q0 q0dot q qdot ηhat ζhat ρ θhat t =
    let z := closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t;
    let κ := fun i ↦ pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t);
    let h := stack3 fun i ↦ f0 (κ i) - f i (κ i);
    let ftilde := stack3 fun i ↦
      f0 (pack6 (q0 t) (q0dot t)) - f0 (κ i) + f i (κ i) - f i (pack6 (q i t) (qdot i t));
    let Δ := stack3 fun i ↦ R1 i (z.θtilde i) (κ i) + ε i (κ i);
    let τ := fun i ↦
      (DΦ i (κ i) (θhat i t)).adjoint
        (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i) -
        k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t));
    -k1 * ‖z.e‖ ^ 2 -
      k2 * ⟪z.r, (interactionMatrix G b C).toEuclideanLin z.r⟫_ℝ -
      k3 * ‖z.ηtilde‖ ^ 2 - k4 * ‖z.rtilde‖ ^ 2 - k5 * ‖z.ρ‖ ^ 2 +
      (1 - k1 ^ 2) * ⟪z.r, z.e⟫_ℝ + k2 * ⟪z.r, z.rtilde⟫_ℝ +
      k1 * ‖z.r‖ ^ 2 +
      (∑ i : Fin N, ⟪z.θtilde i, (DΦ i (κ i) (θhat i t)).adjoint (unstack3 z.r i)⟫_ℝ) +
      ⟪z.rtilde,
        (interactionMatrix G b C).toEuclideanLin (h - stack3 (fun _ ↦ ω t) + ftilde)⟫_ℝ +
      ⟪z.r, Δ - stack3 (fun _ ↦ ω t) + ftilde⟫_ℝ -
      ∑ i : Fin N,
        ⟪z.θtilde i, (Γ i)⁻¹.toEuclideanLin (krsticProj (Γ i) θbar eps (τ i) (θhat i t))⟫_ℝ :=
  rfl

private lemma hasDerivAt_lyapunovV_of_fields {N p : ℕ} (Γ : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (hΓ : ∀ i, (Γ i).IsSymm) {z : ℝ → ClosedLoopState N p} {t : ℝ}
    {e' r' ηt' rt' ρ' : EuclideanSpace ℝ (Fin N × Fin 3)}
    {θt' : Fin N → EuclideanSpace ℝ (Fin p)}
    (hde : HasDerivAt (fun s ↦ (z s).e) e' t)
    (hdr : HasDerivAt (fun s ↦ (z s).r) r' t)
    (hdηt : HasDerivAt (fun s ↦ (z s).ηtilde) ηt' t)
    (hdrt : HasDerivAt (fun s ↦ (z s).rtilde) rt' t)
    (hdρ : HasDerivAt (fun s ↦ (z s).ρ) ρ' t)
    (hdθt : ∀ i, HasDerivAt (fun s ↦ (z s).θtilde i) (θt' i) t) :
    HasDerivAt (fun s ↦ lyapunovV Γ (z s))
      ((1 / 2 : ℝ) * (2 * ⟪(z t).e, e'⟫_ℝ + 2 * ⟪(z t).r, r'⟫_ℝ +
        2 * ⟪(z t).ηtilde, ηt'⟫_ℝ + 2 * ⟪(z t).rtilde, rt'⟫_ℝ +
        2 * ⟪(z t).ρ, ρ'⟫_ℝ +
        ∑ i : Fin N, 2 * ⟪(z t).θtilde i, (Γ i)⁻¹.toEuclideanLin (θt' i)⟫_ℝ)) t := by
  have hsq_deriv : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {x : ℝ → E} {x' : E} (hx : HasDerivAt x x' t),
      HasDerivAt (fun s ↦ ‖x s‖ ^ 2) (2 * ⟪x t, x'⟫_ℝ) t := fun hx ↦ by
    simpa only [real_inner_self_eq_norm_sq, two_mul, real_inner_comm] using hx.inner ℝ hx
  have hquad_θ : ∀ i : Fin N,
      HasDerivAt (fun s ↦ ⟪(z s).θtilde i, (Γ i)⁻¹.toEuclideanLin ((z s).θtilde i)⟫_ℝ)
        (2 * ⟪(z t).θtilde i, (Γ i)⁻¹.toEuclideanLin (θt' i)⟫_ℝ) t := fun i ↦ by
    have hL : HasDerivAt (fun s ↦ (Γ i)⁻¹.toEuclideanLin ((z s).θtilde i))
        ((Γ i)⁻¹.toEuclideanLin (θt' i)) t :=
      ((Γ i)⁻¹.toEuclideanLin.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t (hdθt i)
    have hinner := (hdθt i).inner ℝ hL
    have hsym : ⟪θt' i, (Γ i)⁻¹.toEuclideanLin ((z t).θtilde i)⟫_ℝ =
        ⟪(z t).θtilde i, (Γ i)⁻¹.toEuclideanLin (θt' i)⟫_ℝ := by
      have hinv_sym : ((Γ i)⁻¹).IsSymm := (hΓ i).inv
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv_sym.eq]
    refine hinner.congr_deriv ?_
    linarith [hsym]
  unfold lyapunovV
  exact (((((hsq_deriv hde).add (hsq_deriv hdr)).add (hsq_deriv hdηt)).add
    (hsq_deriv hdrt)).add (hsq_deriv hdρ)).add (HasDerivAt.fun_sum fun i _ ↦ hquad_θ i)
    |>.const_mul (1 / 2 : ℝ)

private lemma traj_e_eq {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (θstar : Fin N → EuclideanSpace ℝ (Fin p)) (k1 k3 : ℝ)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    (closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t).e =
      stack3 fun i ↦ trackingError (q0 t) (q i t) := rfl

private lemma traj_r_eq {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (θstar : Fin N → EuclideanSpace ℝ (Fin p)) (k1 k3 : ℝ)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    (closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t).r =
      stack3 fun i ↦ (q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t) := rfl

/-- Exact time derivative of `V(z(t))` along closed-loop trajectories (`eq:Vdot`, line 917). -/
theorem lyapunovV_hasDerivAt {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    {Γ : Fin N → Matrix (Fin p) (Fin p) ℝ} (hΓ : ∀ i, (Γ i).IsSymm)
    (f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (g : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (gInv : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_inv : ∀ i qv, g i qv * gInv i qv = 1)
    (ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (Φ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 3))
    (DΦ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin p) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (θstar : Fin N → EuclideanSpace ℝ (Fin p))
    (ε : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (R1 : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (happrox : ∀ i κ θhat,
      f0 κ - f i κ =
        Φ i κ θhat + DΦ i κ θhat (θstar i - θhat) + R1 i (θstar i - θhat) κ + ε i κ)
    (θbar eps k1 k2 k3 k4 k5 k6 : ℝ)
    {q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3)}
    {q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)}
    {θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)} {t : ℝ}
    (htarg : TargetDynamics f0 q0 q0dot t)
    (hserv : ∀ i, ServicerDynamics (f i) (g i) ω (q i) (qdot i)
      (fun s ↦
        let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
        let ηtildes := ηs - ηhat i s
        let κs := pack6 ηs (ζhat i s)
        distributedController (gInv i (q i s)) (Φ i κs (θhat i s)) k1 k2 k3
          ηs (ζhat i s) ηtildes (ρ i s)) t)
    (hobs : DistributedObserver G b C g k3 k4 k5 q
      (fun i s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i) ηhat ζhat ρ
      (fun i s ↦
        let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
        let ηtildes := ηs - ηhat i s
        let κs := pack6 ηs (ζhat i s)
        distributedController (gInv i (q i s)) (Φ i κs (θhat i s)) k1 k2 k3
          ηs (ζhat i s) ηtildes (ρ i s)) t)
    (hρ : ∀ i,
      let ηs := fun j s ↦ relPosError G b C (q0 s) (fun l ↦ q l s) j
      let ηdots := fun j s ↦ relPosError G b C (q0dot s) (fun l ↦ qdot l s) j
      let ηtildes := fun j s ↦ ηs j s - ηhat j s
      let rtildes := fun j s ↦ (ηdots j s - ζhat j s) + k3 • ηtildes j s + ρ j s
      HasDerivAt (ρ i) (ηtildes i t - (k3 + k4) • rtildes i t - k5 • ρ i t) t)
    (hθhat : ∀ i,
      let ηs := relPosError G b C (q0 t) (fun j ↦ q j t) i
      let κs := pack6 ηs (ζhat i t)
      let τi := (DΦ i κs (θhat i t)).adjoint (ζhat i t + k1 • ηs) -
        k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
      HasDerivAt (θhat i) (krsticProj (Γ i) θbar eps τi (θhat i t)) t) :
    HasDerivAt
      (fun s ↦ lyapunovV Γ
        (closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat s))
      (lyapunovVDerivRHS G b C Γ f0 f ω DΦ θstar ε R1 θbar eps k1 k2 k3 k4 k5 k6
        q0 q0dot q qdot ηhat ζhat ρ θhat t)
      t := by
  have hraw := hasDerivAt_lyapunovV_of_fields Γ hΓ
    (z := closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat)
    (closedLoop_hasDerivAt_e k1 htarg.1 (fun i ↦ (hserv i).1))
    (closedLoop_hasDerivAt_r G b C f0 f g gInv hg_inv ω Φ DΦ θstar ε R1 happrox
      k1 k2 k3 htarg hserv)
    (closedLoop_hasDerivAt_ηtilde G b C k3 (ρ := ρ) htarg.1 (fun i ↦ (hserv i).1)
      (fun i ↦ (hobs i).1))
    (closedLoop_hasDerivAt_rtilde G b C f0 f g ω k3 k4 k5 htarg hserv hobs hρ)
    (closedLoop_hasDerivAt_ρ k3 k4 k5
      (ηtilde := fun j s ↦ relPosError G b C (q0 s) (fun l ↦ q l s) j - ηhat j s)
      (rtilde := fun j s ↦
        (relPosError G b C (q0dot s) (fun l ↦ qdot l s) j - ζhat j s) +
          k3 • (relPosError G b C (q0 s) (fun l ↦ q l s) j - ηhat j s) + ρ j s) hρ)
    (fun i ↦ closedLoop_hasDerivAt_θtilde (Γ i) θbar eps (θstar i)
      (τ := fun _ ↦
        (DΦ i (pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t)) (θhat i t)).adjoint
          (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i) -
          k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))) (hθhat i))
  refine hraw.congr_deriv ?_
  rw [lyapunovVDerivRHS]
  dsimp only
  rw [traj_e_eq, traj_r_eq]
  let z := closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat
  let κ := fun i ↦ pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t)
  let τ := fun i ↦
    (DΦ i (κ i) (θhat i t)).adjoint (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i) -
      k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
  let ftilde := stack3 fun i ↦
    f0 (pack6 (q0 t) (q0dot t)) - f0 (κ i) + f i (κ i) - f i (pack6 (q i t) (qdot i t))
  let Δ := stack3 fun i ↦ R1 i ((z t).θtilde i) (κ i) + ε i (κ i)
  have hDΦ_sum :
      ⟪(z t).r, stack3 fun i ↦ DΦ i (κ i) (θhat i t) ((z t).θtilde i)⟫_ℝ =
        ∑ i : Fin N, ⟪(z t).θtilde i, (DΦ i (κ i) (θhat i t)).adjoint (unstack3 (z t).r i)⟫_ℝ := by
    have h1 := inner_stack3 (unstack3 (z t).r) (fun i ↦ DΦ i (κ i) (θhat i t) ((z t).θtilde i))
    rw [stack3_unstack3] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right]
  have hθ_neg :
      (∑ i : Fin N, 2 * ⟪(z t).θtilde i, (Γ i)⁻¹.toEuclideanLin
        (-krsticProj (Γ i) θbar eps (τ i) (θhat i t))⟫_ℝ) =
      2 * (-∑ i : Fin N, ⟪(z t).θtilde i, (Γ i)⁻¹.toEuclideanLin
        (krsticProj (Γ i) θbar eps (τ i) (θhat i t))⟫_ℝ) := by
    rw [← Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_neg, inner_neg_right]
  have hrhs_reassoc :
      ((((((stack3 fun i ↦ DΦ i (κ i) (θhat i t) ((z t).θtilde i)) -
            k2 • (interactionMatrix G b C).toEuclideanLin (z t).r +
            k2 • (z t).rtilde) +
          k1 • (z t).r) -
        k1 ^ 2 • (z t).e) -
      stack3 (fun _ ↦ ω t)) + ftilde) + Δ =
      (stack3 fun i ↦ DΦ i (κ i) (θhat i t) ((z t).θtilde i)) -
        k2 • (interactionMatrix G b C).toEuclideanLin (z t).r +
        k2 • (z t).rtilde + k1 • (z t).r - k1 ^ 2 • (z t).e +
        (Δ - stack3 (fun _ ↦ ω t) + ftilde) := by
    abel
  have hterm :
      1 / 2 *
          (2 * ⟪(z t).e, (z t).r - k1 • (z t).e⟫_ℝ +
            2 * ⟪(z t).r,
              (stack3 fun i ↦ DΦ i (κ i) (θhat i t) ((z t).θtilde i)) -
                k2 • (interactionMatrix G b C).toEuclideanLin (z t).r +
                k2 • (z t).rtilde + k1 • (z t).r - k1 ^ 2 • (z t).e +
                (Δ - stack3 (fun _ ↦ ω t) + ftilde)⟫_ℝ +
            2 * ⟪(z t).ηtilde, (z t).rtilde - k3 • (z t).ηtilde - (z t).ρ⟫_ℝ +
            2 * ⟪(z t).rtilde,
              (interactionMatrix G b C).toEuclideanLin
                  ((stack3 fun i ↦ f0 (κ i) - f i (κ i)) - stack3 (fun _ ↦ ω t) + ftilde) +
                (k3 + k4) • (z t).ρ - (z t).ηtilde - k4 • (z t).rtilde⟫_ℝ +
            2 * ⟪(z t).ρ, (z t).ηtilde - (k3 + k4) • (z t).rtilde - k5 • (z t).ρ⟫_ℝ +
            2 * (-∑ i : Fin N, ⟪(z t).θtilde i, (Γ i)⁻¹.toEuclideanLin
              (krsticProj (Γ i) θbar eps (τ i) (θhat i t))⟫_ℝ)) =
        -k1 * ‖(z t).e‖ ^ 2 -
          k2 * ⟪(z t).r, (interactionMatrix G b C).toEuclideanLin (z t).r⟫_ℝ -
          k3 * ‖(z t).ηtilde‖ ^ 2 - k4 * ‖(z t).rtilde‖ ^ 2 - k5 * ‖(z t).ρ‖ ^ 2 +
          (1 - k1 ^ 2) * ⟪(z t).r, (z t).e⟫_ℝ + k2 * ⟪(z t).r, (z t).rtilde⟫_ℝ +
          k1 * ‖(z t).r‖ ^ 2 +
          (∑ i : Fin N, ⟪(z t).θtilde i, (DΦ i (κ i) (θhat i t)).adjoint (unstack3 (z t).r i)⟫_ℝ) +
          ⟪(z t).rtilde, (interactionMatrix G b C).toEuclideanLin
            ((stack3 fun i ↦ f0 (κ i) - f i (κ i)) - stack3 (fun _ ↦ ω t) + ftilde)⟫_ℝ +
          ⟪(z t).r, Δ - stack3 (fun _ ↦ ω t) + ftilde⟫_ℝ -
          ∑ i : Fin N, ⟪(z t).θtilde i, (Γ i)⁻¹.toEuclideanLin
            (krsticProj (Γ i) θbar eps (τ i) (θhat i t))⟫_ℝ := by
    have halg := lyapunovV_deriv_algebra k1 k2 k3 k4 k5
      (∑ i : Fin N, ⟪(z t).θtilde i, (DΦ i (κ i) (θhat i t)).adjoint (unstack3 (z t).r i)⟫_ℝ)
      (-∑ i : Fin N, ⟪(z t).θtilde i, (Γ i)⁻¹.toEuclideanLin
        (krsticProj (Γ i) θbar eps (τ i) (θhat i t))⟫_ℝ)
      (z t).e (z t).r (z t).ηtilde (z t).rtilde (z t).ρ
      (stack3 fun i ↦ DΦ i (κ i) (θhat i t) ((z t).θtilde i))
      ((interactionMatrix G b C).toEuclideanLin (z t).r)
      ((interactionMatrix G b C).toEuclideanLin
        ((stack3 fun i ↦ f0 (κ i) - f i (κ i)) - stack3 (fun _ ↦ ω t) + ftilde))
      (Δ - stack3 (fun _ ↦ ω t) + ftilde)
      hDΦ_sum
    rwa [← sub_eq_add_neg] at halg
  have hlhs_eq :
      1 / 2 *
          (2 * ⟪(z t).e, (z t).r - k1 • (z t).e⟫_ℝ +
            2 * ⟪(z t).r,
              ((((((stack3 fun i ↦ DΦ i (κ i) (θhat i t) ((z t).θtilde i)) -
                      k2 • (interactionMatrix G b C).toEuclideanLin (z t).r +
                      k2 • (z t).rtilde) +
                    k1 • (z t).r) -
                  k1 ^ 2 • (z t).e) -
                stack3 (fun _ ↦ ω t)) + ftilde) + Δ⟫_ℝ +
            2 * ⟪(z t).ηtilde, (z t).rtilde - k3 • (z t).ηtilde - (z t).ρ⟫_ℝ +
            2 * ⟪(z t).rtilde,
              (interactionMatrix G b C).toEuclideanLin
                  ((stack3 fun i ↦ f0 (κ i) - f i (κ i)) - stack3 (fun _ ↦ ω t) + ftilde) +
                (k3 + k4) • (z t).ρ - (z t).ηtilde - k4 • (z t).rtilde⟫_ℝ +
            2 * ⟪(z t).ρ, (z t).ηtilde - (k3 + k4) • (z t).rtilde - k5 • (z t).ρ⟫_ℝ +
            ∑ i : Fin N, 2 * ⟪(z t).θtilde i, (Γ i)⁻¹.toEuclideanLin
              (-krsticProj (Γ i) θbar eps (τ i) (θhat i t))⟫_ℝ) =
        1 / 2 *
          (2 * ⟪(z t).e, (z t).r - k1 • (z t).e⟫_ℝ +
            2 * ⟪(z t).r,
              (stack3 fun i ↦ DΦ i (κ i) (θhat i t) ((z t).θtilde i)) -
                k2 • (interactionMatrix G b C).toEuclideanLin (z t).r +
                k2 • (z t).rtilde + k1 • (z t).r - k1 ^ 2 • (z t).e +
                (Δ - stack3 (fun _ ↦ ω t) + ftilde)⟫_ℝ +
            2 * ⟪(z t).ηtilde, (z t).rtilde - k3 • (z t).ηtilde - (z t).ρ⟫_ℝ +
            2 * ⟪(z t).rtilde,
              (interactionMatrix G b C).toEuclideanLin
                  ((stack3 fun i ↦ f0 (κ i) - f i (κ i)) - stack3 (fun _ ↦ ω t) + ftilde) +
                (k3 + k4) • (z t).ρ - (z t).ηtilde - k4 • (z t).rtilde⟫_ℝ +
            2 * ⟪(z t).ρ, (z t).ηtilde - (k3 + k4) • (z t).rtilde - k5 • (z t).ρ⟫_ℝ +
            2 * (-∑ i : Fin N, ⟪(z t).θtilde i, (Γ i)⁻¹.toEuclideanLin
              (krsticProj (Γ i) θbar eps (τ i) (θhat i t))⟫_ℝ)) := by
    rw [hθ_neg, hrhs_reassoc]
  have hfinal := hlhs_eq.trans hterm
  dsimp only [z, κ, τ, ftilde, Δ] at hfinal
  rw [traj_e_eq, traj_r_eq] at hfinal
  exact hfinal

end LyapunovDerivative

end Papers.arxiv_2501_04160
