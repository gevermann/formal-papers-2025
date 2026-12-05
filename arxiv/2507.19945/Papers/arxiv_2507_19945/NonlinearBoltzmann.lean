module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Zhen Hao, Liu Liu, "A
   Bi-fidelity numerical method for velocity discretization of Boltzmann equations",
   arXiv:2507.19945, https://arxiv.org/abs/2507.19945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19945.KineticModels
public import Papers.arxiv_2507_19945.DiscreteVelocityMethod
public import Papers.arxiv_2507_19945.PivotedCholesky
public import Papers.arxiv_2507_19945.EmpiricalError

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bi-Fidelity BGK-Penalty Schemes, Weak AP Property, and Benchmarks for the Nonlinear Boltzmann
# Equation

Formalization under standard Lean axioms of the bi-fidelity method, asymptotic-preserving (AP)
analysis, and numerical benchmark initial conditions for the nonlinear Boltzmann equation
(`arXiv:2507.19945v1`, Section 3.4.2, Section 4.1 Theorem 4.3, and Sections 5.1.2–5.2).

## Main declarations

- BGK-penalty splitting, HF/LF updates, conservation, and Algorithm 3.4:
  `bgkPenaltySplitting`, `bgkPenaltySplitting_eq_nonlinearBoltzmannOp`, `nonlinearBgkHfStep`,
  `nonlinearBgkLfStep`, `nonlinearBgkHfStep_eq_iff`, `nonlinearBgkLfStep_eq_iff`,
  `nonlinearBgkHfStep_sub_nonlinearBgkLfStep`, `nonlinearBgkHfStep_nonneg`,
  `sum_dvm_nonlinearBgkHfStep_eq`, `nonlinearBifidNodes`, `nonlinearBifidStep`.
- Type A IMEX-RK 2-stage HF scheme (Remark 3.2):
  `typeAImexStage1`, `typeAImexStage2`, `typeAImexStage1_eq_iff`, `typeAImexStage2_eq_iff`,
  `typeAImexStage1_sub_eq`, `typeAImexStage2_sub_eq`.
- Weak AP property (Theorem 4.3):
  `abs_collision_sub_bgk_le`, `abs_nonlinearBgkHfStep_sub_maxwellian_le`,
  `abs_nonlinearBgkHfStep_sub_lfStep_le`, `nonlinearBifid_weak_ap`,
  `exists_const_nonlinearBifid_weak_ap`.
- Numerical benchmarks (Sections 5.1.2 and 5.2):
  `maxwellMoleculeKernel2D`, `testIbDensity0`, `testIbBulkVel0`, `testIbTemp0`, `testIbInitCond`,
  `testIIInitCond`, `testIIIInitCond`.

## Source correspondence

- `3_Bifidelity.tex` (lines 243–338): `\label{equation:NonlinearBoltzmann_BGK}`,
  `\label{scheme:fH_nonlinearBoltzmann_typeA}`.
- `4_Analysis.tex` (lines 112–195): `\label{theorem:AP}`, Eqs. (4.8)–(4.16).
- `5_Numerics.tex` (lines 90–288): Section 5.1.2 Test I(b), Section 5.2.1 Test II, Section 5.2.2
  Test III.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2507_19945

/-! ### Section 1: BGK-Penalty Splitting, First-Order HF/LF Schemes, and Algorithm 3.4 -/

/-- BGK-penalty decomposition of the scaled nonlinear Boltzmann collision operator:
$\varepsilon^{-1}(\mathcal{Q}_{\mathrm{NB}}(f, f)(v) - P(f)(v)) + \varepsilon^{-1} P(f)(v)$,
where $P(f)(v) = \lambda (M(f)(v) - f(v))$. -/
noncomputable def bgkPenaltySplitting (ε lam : ℝ) (B : ℝ → ℝ → ℝ)
    (f : VelSpace 2 → ℝ) (v : VelSpace 2) : ℝ :=
  (nonlinearBoltzmannOp B f f v - relaxationOp lam localMaxwellian2D f v) / ε +
    relaxationOp lam localMaxwellian2D f v / ε

@[simp, grind =]
theorem bgkPenaltySplitting_def (ε lam : ℝ) (B : ℝ → ℝ → ℝ) (f : VelSpace 2 → ℝ)
    (v : VelSpace 2) :
    bgkPenaltySplitting ε lam B f v =
      (nonlinearBoltzmannOp B f f v - relaxationOp lam localMaxwellian2D f v) / ε +
        relaxationOp lam localMaxwellian2D f v / ε := rfl

/-- Exact equivalence between `bgkPenaltySplitting` and $\varepsilon^{-1}
\mathcal{Q}_{\mathrm{NB}}(f, f)(v)$. -/
theorem bgkPenaltySplitting_eq_nonlinearBoltzmannOp (ε lam : ℝ) (B : ℝ → ℝ → ℝ)
    (f : VelSpace 2 → ℝ) (v : VelSpace 2) :
    bgkPenaltySplitting ε lam B f v = nonlinearBoltzmannOp B f f v / ε := by
  rw [bgkPenaltySplitting_def, ← add_div, sub_add_cancel]

/-- Closed-form first-order BGK-penalty high-fidelity update:
$f^{n+1}_H = \frac{\varepsilon}{\varepsilon + \lambda \Delta t}(f^n - \Delta t \, \mathrm{adv}^n)
+ \frac{\lambda \Delta t}{\varepsilon + \lambda \Delta t} M^{n+1}_H
+ \frac{\Delta t}{\varepsilon + \lambda \Delta t}(Q^n - \lambda(M^n - f^n))$. -/
noncomputable def nonlinearBgkHfStep (ε dt lam Q_n M_n M_np1 f_n adv_n : ℝ) : ℝ :=
  (ε / (ε + lam * dt)) * (f_n - dt * adv_n) +
    (lam * dt / (ε + lam * dt)) * M_np1 +
    (dt / (ε + lam * dt)) * (Q_n - lam * (M_n - f_n))

@[simp, grind =]
theorem nonlinearBgkHfStep_def (ε dt lam Q_n M_n M_np1 f_n adv_n : ℝ) :
    nonlinearBgkHfStep ε dt lam Q_n M_n M_np1 f_n adv_n =
      (ε / (ε + lam * dt)) * (f_n - dt * adv_n) +
        (lam * dt / (ε + lam * dt)) * M_np1 +
        (dt / (ε + lam * dt)) * (Q_n - lam * (M_n - f_n)) := rfl

/-- Closed-form first-order BGK low-fidelity update:
$f^{n+1}_L = \frac{\varepsilon}{\varepsilon + \lambda \Delta t}(f^n - \Delta t \, \mathrm{adv}^n)
+ \frac{\lambda \Delta t}{\varepsilon + \lambda \Delta t} M^{n+1}_L$. -/
noncomputable def nonlinearBgkLfStep (ε dt lam M_np1 f_n adv_n : ℝ) : ℝ :=
  (ε / (ε + lam * dt)) * (f_n - dt * adv_n) + (lam * dt / (ε + lam * dt)) * M_np1

@[simp, grind =]
theorem nonlinearBgkLfStep_def (ε dt lam M_np1 f_n adv_n : ℝ) :
    nonlinearBgkLfStep ε dt lam M_np1 f_n adv_n =
      (ε / (ε + lam * dt)) * (f_n - dt * adv_n) + (lam * dt / (ε + lam * dt)) * M_np1 := rfl

/-- Equivalence between the implicit first-order high-fidelity BGK-penalty scheme
$(f^{n+1}_H - f^n)/\Delta t + \mathrm{adv}^n = (Q^n - \lambda(M^n - f^n))/\varepsilon +
\lambda(M^{n+1}_H - f^{n+1}_H)/\varepsilon$ and its closed-form solution `nonlinearBgkHfStep`. -/
theorem nonlinearBgkHfStep_eq_iff {ε dt lam Q_n M_n M_np1 f_n adv_n f_np1 : ℝ}
    (hε : 0 < ε) (hdt : 0 < dt) (hlam : 0 ≤ lam) :
    (f_np1 - f_n) / dt + adv_n =
        (Q_n - lam * (M_n - f_n)) / ε + lam * (M_np1 - f_np1) / ε ↔
      f_np1 = nonlinearBgkHfStep ε dt lam Q_n M_n M_np1 f_n adv_n := by
  have hden : 0 < ε + lam * dt := by positivity
  rw [nonlinearBgkHfStep_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hε.ne', hdt.ne', hden.ne']; ring⟩
  have hmul := congrArg (fun x ↦ x * (ε * dt)) h
  field_simp [hε.ne', hdt.ne'] at hmul
  apply mul_left_cancel₀ hden.ne'
  have hlin : (ε + lam * dt) * f_np1 =
      ε * (f_n - dt * adv_n) + lam * dt * M_np1 + dt * (Q_n - lam * (M_n - f_n)) := by linarith
  rw [hlin]; field_simp [hden.ne']

/-- Equivalence between the implicit first-order low-fidelity BGK scheme
$(f^{n+1}_L - f^n)/\Delta t + \mathrm{adv}^n = \lambda(M^{n+1}_L - f^{n+1}_L)/\varepsilon$
and its closed-form solution `nonlinearBgkLfStep`. -/
theorem nonlinearBgkLfStep_eq_iff {ε dt lam M_np1 f_n adv_n f_np1 : ℝ}
    (hε : 0 < ε) (hdt : 0 < dt) (hlam : 0 ≤ lam) :
    (f_np1 - f_n) / dt + adv_n = lam * (M_np1 - f_np1) / ε ↔
      f_np1 = nonlinearBgkLfStep ε dt lam M_np1 f_n adv_n := by
  simpa [nonlinearBgkHfStep_def, nonlinearBgkLfStep_def] using
    nonlinearBgkHfStep_eq_iff (Q_n := 0) (M_n := f_n) (M_np1 := M_np1)
      (f_n := f_n) (adv_n := adv_n) (f_np1 := f_np1) hε hdt hlam

/-- Exact cancellation identity between the first-order HF and LF updates sharing the updated
Maxwellian $M^{n+1}$:
$f^{n+1}_H - f^{n+1}_L = \frac{\Delta t}{\varepsilon + \lambda \Delta t}
(Q^n - \lambda(M^n - f^n))$. -/
theorem nonlinearBgkHfStep_sub_nonlinearBgkLfStep (ε dt lam Q_n M_n M_np1 f_n adv_n : ℝ) :
    nonlinearBgkHfStep ε dt lam Q_n M_n M_np1 f_n adv_n -
      nonlinearBgkLfStep ε dt lam M_np1 f_n adv_n =
    (dt / (ε + lam * dt)) * (Q_n - lam * (M_n - f_n)) := by
  rw [nonlinearBgkHfStep_def, nonlinearBgkLfStep_def]; ring

/-- Positivity preservation of `nonlinearBgkHfStep`: when `0 ≤ f_n - dt * adv_n`, `M_n ≤ M_np1`,
`Q_n = Q_gain - Q_loss` with `0 ≤ Q_gain` and `Q_loss ≤ lam * f_n`, the updated state is
nonnegative. -/
theorem nonlinearBgkHfStep_nonneg {ε dt lam Q_gain Q_loss M_n M_np1 f_n adv_n : ℝ}
    (hε : 0 < ε) (hdt : 0 < dt) (hlam : 0 ≤ lam)
    (hadv : 0 ≤ f_n - dt * adv_n) (hM : M_n ≤ M_np1)
    (hgain : 0 ≤ Q_gain) (hloss : Q_loss ≤ lam * f_n) :
    0 ≤ nonlinearBgkHfStep ε dt lam (Q_gain - Q_loss) M_n M_np1 f_n adv_n := by
  have hden : 0 < ε + lam * dt := by positivity
  have hid : nonlinearBgkHfStep ε dt lam (Q_gain - Q_loss) M_n M_np1 f_n adv_n =
      (ε / (ε + lam * dt)) * (f_n - dt * adv_n) +
        (lam * dt / (ε + lam * dt)) * (M_np1 - M_n) +
        (dt / (ε + lam * dt)) * (Q_gain + (lam * f_n - Q_loss)) := by
    rw [nonlinearBgkHfStep_def]; ring
  rw [hid]
  have h1 : 0 ≤ (ε / (ε + lam * dt)) * (f_n - dt * adv_n) := mul_nonneg (by positivity) hadv
  have h2 : 0 ≤ (lam * dt / (ε + lam * dt)) * (M_np1 - M_n) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hM)
  have h3 : 0 ≤ (dt / (ε + lam * dt)) * (Q_gain + (lam * f_n - Q_loss)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- Positivity preservation of `nonlinearBgkLfStep` when `0 ≤ f_n - dt * adv_n` and `0 ≤ M_np1`. -/
theorem nonlinearBgkLfStep_nonneg {ε dt lam M_np1 f_n adv_n : ℝ}
    (hε : 0 < ε) (hdt : 0 < dt) (hlam : 0 ≤ lam)
    (hadv : 0 ≤ f_n - dt * adv_n) (hM : 0 ≤ M_np1) :
    0 ≤ nonlinearBgkLfStep ε dt lam M_np1 f_n adv_n := by
  have hden : 0 < ε + lam * dt := by positivity
  rw [nonlinearBgkLfStep_def]; positivity

/-- Discrete collision-invariant moment preservation for `nonlinearBgkHfStep`: for any grid weight
$\psi$ annihilated by $Q^n$ and preserved by $M^n$ and $M^{n+1}$, the $\psi$-moment of
`nonlinearBgkHfStep` equals that of $f^n - \Delta t \, \mathrm{adv}^n$. -/
theorem sum_nonlinearBgkHfStep_eq {ι : Type*} [Fintype ι] {ε dt lam : ℝ}
    (hden : ε + lam * dt ≠ 0) (ψ Q_n M_n M_np1 f_n adv_n : ι → ℝ)
    (hQ : (∑ k : ι, ψ k * Q_n k) = 0)
    (hMn : (∑ k : ι, ψ k * M_n k) = ∑ k : ι, ψ k * f_n k)
    (hMnp1 : (∑ k : ι, ψ k * M_np1 k) = ∑ k : ι, ψ k * (f_n k - dt * adv_n k)) :
    (∑ k : ι, ψ k * nonlinearBgkHfStep ε dt lam (Q_n k) (M_n k) (M_np1 k) (f_n k) (adv_n k)) =
      ∑ k : ι, ψ k * (f_n k - dt * adv_n k) := by
  have hterm : ∀ k : ι,
      ψ k * nonlinearBgkHfStep ε dt lam (Q_n k) (M_n k) (M_np1 k) (f_n k) (adv_n k) =
        (ε / (ε + lam * dt)) * (ψ k * (f_n k - dt * adv_n k)) +
          (lam * dt / (ε + lam * dt)) * (ψ k * M_np1 k) +
          (dt / (ε + lam * dt)) * (ψ k * Q_n k - lam * (ψ k * M_n k - ψ k * f_n k)) := fun k ↦ by
    rw [nonlinearBgkHfStep_def]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hQ, hMn, hMnp1]
  have hcoeff : ε / (ε + lam * dt) + lam * dt / (ε + lam * dt) = 1 := by field_simp [hden]
  linear_combination (∑ k : ι, ψ k * (f_n k - dt * adv_n k)) * hcoeff

/-- Discrete collision-invariant moment preservation for `nonlinearBgkLfStep`: for any grid weight
$\psi$ preserved by $M^{n+1}$, the $\psi$-moment of `nonlinearBgkLfStep` equals that of
$f^n - \Delta t \, \mathrm{adv}^n$. -/
theorem sum_nonlinearBgkLfStep_eq {ι : Type*} [Fintype ι] {ε dt lam : ℝ}
    (hden : ε + lam * dt ≠ 0) (ψ M_np1 f_n adv_n : ι → ℝ)
    (hMnp1 : (∑ k : ι, ψ k * M_np1 k) = ∑ k : ι, ψ k * (f_n k - dt * adv_n k)) :
    (∑ k : ι, ψ k * nonlinearBgkLfStep ε dt lam (M_np1 k) (f_n k) (adv_n k)) =
      ∑ k : ι, ψ k * (f_n k - dt * adv_n k) := by
  simpa [nonlinearBgkHfStep_def, nonlinearBgkLfStep_def] using
    sum_nonlinearBgkHfStep_eq hden ψ (fun _ ↦ 0) f_n M_np1 f_n adv_n (by simp) rfl hMnp1

/-- Discrete mass, momentum, and kinetic energy conservation for the Carleman DVM BGK-penalty
high-fidelity update: when $M^n$ and $M^{n+1}$ match the discrete mass, momentum, and kinetic
energy of $f^n$ and $f^n - \Delta t \, \mathrm{adv}^n$, `nonlinearBgkHfStep` with
`dvmCollisionOp` preserves all three discrete collision invariants (and matches `nonlinearBgkLfStep`
on each). -/
theorem sum_dvm_nonlinearBgkHfStep_eq (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ)
    {ε dt lam : ℝ} (hden : ε + lam * dt ≠ 0)
    (M_n M_np1 f_n adv_n : VelGridIdx N_v d_v → ℝ)
    (hMass_n : (∑ k, M_n k) = ∑ k, f_n k)
    (hMass_np1 : (∑ k, M_np1 k) = ∑ k, (f_n k - dt * adv_n k))
    (hMom_n : (∑ k, M_n k • velGridPoint L_v N_v k) = ∑ k, f_n k • velGridPoint L_v N_v k)
    (hMom_np1 : (∑ k, M_np1 k • velGridPoint L_v N_v k) =
      ∑ k, (f_n k - dt * adv_n k) • velGridPoint L_v N_v k)
    (hEne_n : (∑ k, ‖velGridPoint L_v N_v k‖ ^ 2 * M_n k) =
      ∑ k, ‖velGridPoint L_v N_v k‖ ^ 2 * f_n k)
    (hEne_np1 : (∑ k, ‖velGridPoint L_v N_v k‖ ^ 2 * M_np1 k) =
      ∑ k, ‖velGridPoint L_v N_v k‖ ^ 2 * (f_n k - dt * adv_n k)) :
    let fH := fun k ↦ nonlinearBgkHfStep ε dt lam (dvmCollisionOp L_v B f_n f_n k)
      (M_n k) (M_np1 k) (f_n k) (adv_n k)
    let fL := fun k ↦ nonlinearBgkLfStep ε dt lam (M_np1 k) (f_n k) (adv_n k)
    ((∑ k, fH k) = ∑ k, (f_n k - dt * adv_n k)) ∧
      ((∑ k, fL k) = ∑ k, (f_n k - dt * adv_n k)) ∧
      ((∑ k, fH k • velGridPoint L_v N_v k) =
        ∑ k, (f_n k - dt * adv_n k) • velGridPoint L_v N_v k) ∧
      ((∑ k, fL k • velGridPoint L_v N_v k) =
        ∑ k, (f_n k - dt * adv_n k) • velGridPoint L_v N_v k) ∧
      ((∑ k, ‖velGridPoint L_v N_v k‖ ^ 2 * fH k) =
        ∑ k, ‖velGridPoint L_v N_v k‖ ^ 2 * (f_n k - dt * adv_n k)) ∧
      ((∑ k, ‖velGridPoint L_v N_v k‖ ^ 2 * fL k) =
        ∑ k, ‖velGridPoint L_v N_v k‖ ^ 2 * (f_n k - dt * adv_n k)) := by
  dsimp only
  have hsum_coord : ∀ (g : VelGridIdx N_v d_v → ℝ) (c : Fin d_v),
      (∑ k : VelGridIdx N_v d_v, g k • velGridPoint L_v N_v k) c =
        ∑ k : VelGridIdx N_v d_v, velGridPoint L_v N_v k c * g k := fun g c ↦ by
    suffices ∀ s : Finset (VelGridIdx N_v d_v),
        (∑ k ∈ s, g k • velGridPoint L_v N_v k) c = ∑ k ∈ s, velGridPoint L_v N_v k c * g k from
      this Finset.univ
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      simp only [Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih, mul_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using sum_nonlinearBgkHfStep_eq hden (fun _ ↦ 1) (dvmCollisionOp L_v B f_n f_n)
      M_n M_np1 f_n adv_n (by simpa using sum_dvmCollisionOp_eq_zero L_v B f_n)
      (by simpa using hMass_n) (by simpa using hMass_np1)
  · simpa using sum_nonlinearBgkLfStep_eq hden (fun _ ↦ 1) M_np1 f_n adv_n
      (by simpa using hMass_np1)
  · ext c; rw [hsum_coord, hsum_coord]
    refine sum_nonlinearBgkHfStep_eq hden (fun k ↦ velGridPoint L_v N_v k c)
      (dvmCollisionOp L_v B f_n f_n) M_n M_np1 f_n adv_n ?_ ?_ ?_
    · have h0 := congrArg (fun v : VelSpace d_v ↦ v c)
        (sum_dvmCollisionOp_smul_velGridPoint_eq_zero L_v B f_n)
      rw [hsum_coord] at h0; simpa using h0
    · have h0 := congrArg (fun v : VelSpace d_v ↦ v c) hMom_n; rwa [hsum_coord, hsum_coord] at h0
    · have h0 := congrArg (fun v : VelSpace d_v ↦ v c) hMom_np1; rwa [hsum_coord, hsum_coord] at h0
  · ext c; rw [hsum_coord, hsum_coord]
    refine sum_nonlinearBgkLfStep_eq hden (fun k ↦ velGridPoint L_v N_v k c) M_np1 f_n adv_n ?_
    have h0 := congrArg (fun v : VelSpace d_v ↦ v c) hMom_np1; rwa [hsum_coord, hsum_coord] at h0
  · exact sum_nonlinearBgkHfStep_eq hden (fun k ↦ ‖velGridPoint L_v N_v k‖ ^ 2)
      (dvmCollisionOp L_v B f_n f_n) M_n M_np1 f_n adv_n
      (sum_norm_sq_mul_dvmCollisionOp_eq_zero L_v B f_n) hEne_n hEne_np1
  · exact sum_nonlinearBgkLfStep_eq hden (fun k ↦ ‖velGridPoint L_v N_v k‖ ^ 2)
      M_np1 f_n adv_n hEne_np1

/-- Flattened low-fidelity prediction vector across the $N_v^2$ 2D velocity grid. -/
noncomputable def bifidLfFlat {N_v N_x : ℕ} (ε dt lam : ℝ)
    (M_np1 fB_n adv_n : VelGridIdx N_v 2 → SpatialVec N_x) (idx : Fin (N_v ^ 2)) :
    SpatialVec N_x :=
  let k := (velGridEquiv N_v 2).symm idx
  WithLp.toLp 2 fun i : Fin N_x ↦ nonlinearBgkLfStep ε dt lam (M_np1 k i) (fB_n k i) (adv_n k i)

/-- Flattened high-fidelity BGK-penalty prediction vector across the $N_v^2$ 2D velocity grid. -/
noncomputable def bifidHfFlat (L_v : ℝ) {N_v N_x : ℕ} (B : ℝ → ℝ → ℝ) (ε dt lam : ℝ)
    (M_n M_np1 fB_n adv_n : VelGridIdx N_v 2 → SpatialVec N_x) (idx : Fin (N_v ^ 2)) :
    SpatialVec N_x :=
  let k := (velGridEquiv N_v 2).symm idx
  WithLp.toLp 2 fun i : Fin N_x ↦
    nonlinearBgkHfStep ε dt lam (dvmCollisionOp L_v B (fun m ↦ fB_n m i) (fun m ↦ fB_n m i) k)
      (M_n k i) (M_np1 k i) (fB_n k i) (adv_n k i)

/-- Selected important velocity nodes $\gamma^{n+1} \subseteq \mathcal{N}$ produced by pivoted
Cholesky greedy selection (Algorithm 3.2) on the low-fidelity prediction $f^{n+1}_L$. -/
noncomputable def nonlinearBifidNodes {N_v N_x : ℕ}
    (fL_np1 : VelGridIdx N_v 2 → SpatialVec N_x) (M_cap : ℕ) (δ : ℝ) :
    Finset (VelGridIdx N_v 2) :=
  (pivotedCholeskyNormNodes
    (fun idx : Fin (N_v ^ 2) ↦ fL_np1 ((velGridEquiv N_v 2).symm idx)) M_cap δ).map
    (velGridEquiv N_v 2).symm.toEmbedding

/-- One-step bi-fidelity update $f^{n+1}_B$ for the nonlinear Boltzmann equation (Algorithm 3.4,
`\label{alg:bifid_nonlinearBoltzmann}` and `\label{fB-eqn}`). -/
noncomputable def nonlinearBifidStep (L_v : ℝ) {N_v N_x : ℕ} (B : ℝ → ℝ → ℝ)
    (ε dt lam : ℝ) (M_cap : ℕ) (δ : ℝ)
    (M_n M_np1 fB_n adv_n : VelGridIdx N_v 2 → SpatialVec N_x)
    (ℓ : VelGridIdx N_v 2) : SpatialVec N_x :=
  let fL_flat := bifidLfFlat ε dt lam M_np1 fB_n adv_n
  let fH_flat := bifidHfFlat L_v B ε dt lam M_n M_np1 fB_n adv_n
  bfReconstruct fL_flat fH_flat (pivotedCholeskyNormNodes fL_flat M_cap δ) (velGridEquiv N_v 2 ℓ)

/-- Nodal exactness of Algorithm 3.4: at every selected velocity node $k \in \gamma^{n+1}$,
`nonlinearBifidStep` reproduces the exact high-fidelity BGK-penalty update. -/
theorem nonlinearBifidStep_eq_hf_of_mem (L_v : ℝ) {N_v N_x : ℕ} (B : ℝ → ℝ → ℝ)
    (ε dt lam : ℝ) (M_cap : ℕ) (δ : ℝ)
    (M_n M_np1 fB_n adv_n : VelGridIdx N_v 2 → SpatialVec N_x)
    {k : VelGridIdx N_v 2}
    (hk : k ∈ nonlinearBifidNodes
      (fun m ↦ WithLp.toLp 2 fun i ↦
        nonlinearBgkLfStep ε dt lam (M_np1 m i) (fB_n m i) (adv_n m i)) M_cap δ) :
    nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n k =
      WithLp.toLp 2 fun i ↦
        nonlinearBgkHfStep ε dt lam
          (dvmCollisionOp L_v B (fun m ↦ fB_n m i) (fun m ↦ fB_n m i) k)
          (M_n k i) (M_np1 k i) (fB_n k i) (adv_n k i) := by
  let e := velGridEquiv N_v 2
  let fL_flat := bifidLfFlat ε dt lam M_np1 fB_n adv_n
  let fH_flat := bifidHfFlat L_v B ε dt lam M_n M_np1 fB_n adv_n
  have hk_flat : e k ∈ pivotedCholeskyNormNodes fL_flat M_cap δ := by
    rw [nonlinearBifidNodes, Finset.mem_map] at hk
    rcases hk with ⟨idx, hidx, hkeq⟩
    have hidx_eq : idx = e k := by simpa [e] using congrArg e hkeq
    rwa [← hidx_eq]
  have hli := linearIndependent_pivotedCholeskyNodes fL_flat M_cap (δ ^ 2)
  rw [← pivotedCholeskyNormNodes_def] at hli
  unfold nonlinearBifidStep; dsimp only
  rw [bfReconstruct_eq_of_mem fL_flat fH_flat hk_flat hli]
  simp [fH_flat, bifidHfFlat, e]

/-! ### Section 2: Type A IMEX-RK Two-Stage High-Fidelity Scheme (Remark 3.2) -/

/-- First stage of the Type A IMEX-RK two-stage high-fidelity update
$f^{(1)}_H = \frac{\varepsilon}{\varepsilon + \lambda \Delta t} f^n_B +
\frac{\lambda \Delta t}{\varepsilon + \lambda \Delta t} M^{(1)}_H$. -/
noncomputable def typeAImexStage1 (ε dt lam M_1 fB_n : ℝ) : ℝ :=
  (ε / (ε + lam * dt)) * fB_n + (lam * dt / (ε + lam * dt)) * M_1

@[simp, grind =]
theorem typeAImexStage1_def (ε dt lam M_1 fB_n : ℝ) :
    typeAImexStage1 ε dt lam M_1 fB_n =
      (ε / (ε + lam * dt)) * fB_n + (lam * dt / (ε + lam * dt)) * M_1 := rfl

/-- Second stage of the Type A IMEX-RK two-stage high-fidelity update
$f^{(2)}_H = \frac{\varepsilon}{\varepsilon + \lambda \Delta t}
(f^n_B - \Delta t \, \mathrm{adv}^{(1)}) + \frac{\lambda \Delta t}{\varepsilon + \lambda \Delta t}
M^{(2)}_H + \frac{\Delta t}{\varepsilon + \lambda \Delta t}
(Q^{(1)} - \lambda(M^{(1)}_H - f^{(1)}_H))$. -/
noncomputable def typeAImexStage2 (ε dt lam Q_1 M_1 M_2 f_1 fB_n adv_1 : ℝ) : ℝ :=
  (ε / (ε + lam * dt)) * (fB_n - dt * adv_1) +
    (lam * dt / (ε + lam * dt)) * M_2 +
    (dt / (ε + lam * dt)) * (Q_1 - lam * (M_1 - f_1))

@[simp, grind =]
theorem typeAImexStage2_def (ε dt lam Q_1 M_1 M_2 f_1 fB_n adv_1 : ℝ) :
    typeAImexStage2 ε dt lam Q_1 M_1 M_2 f_1 fB_n adv_1 =
      (ε / (ε + lam * dt)) * (fB_n - dt * adv_1) +
        (lam * dt / (ε + lam * dt)) * M_2 +
        (dt / (ε + lam * dt)) * (Q_1 - lam * (M_1 - f_1)) := rfl

/-- Equivalence between the implicit Stage 1 equation of Remark 3.2
$f^{(1)}_H = f^n_B + \frac{\Delta t}{\varepsilon} \lambda (M^{(1)}_H - f^{(1)}_H)$
and `typeAImexStage1`. -/
theorem typeAImexStage1_eq_iff {ε dt lam M_1 fB_n f_1 : ℝ}
    (hε : 0 < ε) (hdt : 0 ≤ dt) (hlam : 0 ≤ lam) :
    f_1 = fB_n + (dt / ε) * (lam * (M_1 - f_1)) ↔
      f_1 = typeAImexStage1 ε dt lam M_1 fB_n := by
  have hden : 0 < ε + lam * dt := by positivity
  rw [typeAImexStage1_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hε.ne', hden.ne']; ring⟩
  have hmul := congrArg (fun x ↦ x * ε) h
  field_simp [hε.ne'] at hmul
  apply mul_left_cancel₀ hden.ne'
  have hlin : (ε + lam * dt) * f_1 = ε * fB_n + lam * dt * M_1 := by linarith
  rw [hlin]; field_simp [hden.ne']

/-- Equivalence between the implicit Stage 2 equation of Remark 3.2
$f^{(2)}_H = f^n_B - \Delta t \, \mathrm{adv}^{(1)} + \frac{\Delta t}{\varepsilon} \lambda
(M^{(2)}_H - f^{(2)}_H) + \frac{\Delta t}{\varepsilon}(Q^{(1)} - \lambda(M^{(1)}_H - f^{(1)}_H))$
and `typeAImexStage2`. -/
theorem typeAImexStage2_eq_iff {ε dt lam Q_1 M_1 M_2 f_1 fB_n adv_1 f_2 : ℝ}
    (hε : 0 < ε) (hdt : 0 < dt) (hlam : 0 ≤ lam) :
    f_2 = fB_n - dt * adv_1 + (dt / ε) * (lam * (M_2 - f_2)) +
        (dt / ε) * (Q_1 - lam * (M_1 - f_1)) ↔
      f_2 = typeAImexStage2 ε dt lam Q_1 M_1 M_2 f_1 fB_n adv_1 := by
  have hden : 0 < ε + lam * dt := by positivity
  rw [typeAImexStage2_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hε.ne', hden.ne']; ring⟩
  have hmul := congrArg (fun x ↦ x * ε) h
  field_simp [hε.ne'] at hmul
  apply mul_left_cancel₀ hden.ne'
  have hlin : (ε + lam * dt) * f_2 =
      ε * (fB_n - dt * adv_1) + lam * dt * M_2 + dt * (Q_1 - lam * (M_1 - f_1)) := by linarith
  rw [hlin]; field_simp [hden.ne']

/-- Exact relaxation identity for Stage 1 of the Type A IMEX-RK scheme:
$f^{(1)}_H - M^{(1)}_H = \frac{\varepsilon}{\varepsilon + \lambda \Delta t}(f^n_B - M^{(1)}_H)$. -/
theorem typeAImexStage1_sub_eq {ε dt lam : ℝ} (h : ε + lam * dt ≠ 0) (M_1 fB_n : ℝ) :
    typeAImexStage1 ε dt lam M_1 fB_n - M_1 = (ε / (ε + lam * dt)) * (fB_n - M_1) := by
  rw [typeAImexStage1_def]; field_simp [h]; ring

/-- Exact relaxation identity for Stage 2 of the Type A IMEX-RK scheme:
$f^{(2)}_H - M^{(2)}_H = \frac{\varepsilon}{\varepsilon + \lambda \Delta t}
(f^n_B - \Delta t \, \mathrm{adv}^{(1)} - M^{(2)}_H) +
\frac{\Delta t}{\varepsilon + \lambda \Delta t}(Q^{(1)} - \lambda(M^{(1)}_H - f^{(1)}_H))$. -/
theorem typeAImexStage2_sub_eq {ε dt lam : ℝ} (h : ε + lam * dt ≠ 0)
    (Q_1 M_1 M_2 f_1 fB_n adv_1 : ℝ) :
    typeAImexStage2 ε dt lam Q_1 M_1 M_2 f_1 fB_n adv_1 - M_2 =
      (ε / (ε + lam * dt)) * (fB_n - dt * adv_1 - M_2) +
        (dt / (ε + lam * dt)) * (Q_1 - lam * (M_1 - f_1)) := by
  rw [typeAImexStage2_def]; field_simp [h]; ring

/-! ### Section 3: Weak Asymptotic-Preserving Property (Section 4.1, Theorem 4.3) -/

/-- Collision-penalization residual estimate Eq. (4.10): if
$|Q^n| \le L_Q C_0 \varepsilon$ and $|f^n_B - M^n| \le C_0 \varepsilon$, then
$|Q^n - \lambda(M^n - f^n_B)| \le (L_Q + \lambda) C_0 \varepsilon$. -/
theorem abs_collision_sub_bgk_le {lam L_Q C_0 ε Q_n M_n fB_n : ℝ}
    (hlam : 0 ≤ lam) (hQ : |Q_n| ≤ L_Q * (C_0 * ε)) (hf : |fB_n - M_n| ≤ C_0 * ε) :
    |Q_n - lam * (M_n - fB_n)| ≤ (L_Q + lam) * C_0 * ε := by
  have hid : Q_n - lam * (M_n - fB_n) = Q_n + lam * (fB_n - M_n) := by ring
  rw [hid]
  calc |Q_n + lam * (fB_n - M_n)| ≤ |Q_n| + |lam * (fB_n - M_n)| := abs_add_le _ _
    _ = |Q_n| + lam * |fB_n - M_n| := by rw [abs_mul, abs_of_nonneg hlam]
    _ ≤ L_Q * (C_0 * ε) + lam * (C_0 * ε) := add_le_add hQ (mul_le_mul_of_nonneg_left hf hlam)
    _ = (L_Q + lam) * C_0 * ε := by ring

/-- Concrete Carleman DVM collision-penalization residual bound for Eq. (4.10): when $M^n$ is a
sampled 2D local Maxwellian with positive density and temperature and
$|f^n_B - M^n| \le C_0 \varepsilon$, the DVM operator satisfies
$|\mathcal{Q}^{\mathrm{DVM}}_{\mathrm{NB}}(f^n_B, f^n_B)_k - \lambda(M^n_k - f^n_{B, k})| \le
(L_Q + \lambda) C_0 \varepsilon$ with explicit Lipschitz constant $L_Q$. -/
theorem abs_dvmCollisionOp_sub_bgk_le (L_v : ℝ) {N_v : ℕ} (B : ℝ → ℝ → ℝ)
    {lam C_0 ε ρ T : ℝ} (hlam : 0 ≤ lam) (hC0 : 0 ≤ C_0) (hε : 0 ≤ ε)
    (hρ : 0 < ρ) (hT : 0 < T) (u : VelSpace 2) (fB_n : VelGridIdx N_v 2 → ℝ)
    (hf : ∀ k, |fB_n k - maxwellianProfile2D ρ u T (velGridPoint L_v N_v k)| ≤ C_0 * ε)
    (k : VelGridIdx N_v 2) :
    let M_n := fun m ↦ maxwellianProfile2D ρ u T (velGridPoint L_v N_v m)
    let L_Q := (2 * ∑ i ∈ dvmShiftBox N_v 2, ∑ j ∈ dvmShiftBox N_v 2,
      |dvmWeight L_v N_v B i j|) * (‖fB_n‖ + ‖M_n‖)
    |dvmCollisionOp L_v B fB_n fB_n k - lam * (M_n k - fB_n k)| ≤ (L_Q + lam) * C_0 * ε := by
  dsimp only
  set M_n := fun m : VelGridIdx N_v 2 ↦ maxwellianProfile2D ρ u T (velGridPoint L_v N_v m)
  set W := ∑ i ∈ dvmShiftBox N_v 2, ∑ j ∈ dvmShiftBox N_v 2, |dvmWeight L_v N_v B i j|
  set L_Q := (2 * W) * (‖fB_n‖ + ‖M_n‖)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hLQ : 0 ≤ L_Q := by positivity
  have hM0 : dvmCollisionOp L_v B M_n M_n k = 0 := by
    rw [dvmCollisionOp_maxwellianProfile2D L_v B hρ hT u, Pi.zero_apply]
  have hdiff : ‖fB_n - M_n‖ ≤ C_0 * ε :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hε)).mpr fun m ↦ by rw [Real.norm_eq_abs]; exact hf m
  have hQ : |dvmCollisionOp L_v B fB_n fB_n k| ≤ L_Q * (C_0 * ε) := by
    have h1 : |dvmCollisionOp L_v B fB_n fB_n k| ≤
        ‖fun m ↦ dvmCollisionOp L_v B fB_n fB_n m - dvmCollisionOp L_v B M_n M_n m‖ := by
      simpa [hM0, Real.norm_eq_abs] using norm_le_pi_norm
        (fun m ↦ dvmCollisionOp L_v B fB_n fB_n m - dvmCollisionOp L_v B M_n M_n m) k
    exact h1.trans ((norm_dvmCollisionOp_sub_le L_v N_v 2 B fB_n M_n).trans
      (mul_le_mul_of_nonneg_left hdiff hLQ))
  exact abs_collision_sub_bgk_le hlam hQ (hf k)

/-- Exact equilibrium defect identity for `nonlinearBgkHfStep`:
$f^{n+1}_H - M^{n+1}_H = \frac{\varepsilon}{\varepsilon + \lambda \Delta t}
(f^n_B - \Delta t \, \mathrm{adv}^n - M^{n+1}_H) +
\frac{\Delta t}{\varepsilon + \lambda \Delta t}(Q^n - \lambda(M^n - f^n_B))$. -/
theorem nonlinearBgkHfStep_sub_maxwellian_eq {ε dt lam : ℝ} (h : ε + lam * dt ≠ 0)
    (Q_n M_n M_np1 fB_n adv_n : ℝ) :
    nonlinearBgkHfStep ε dt lam Q_n M_n M_np1 fB_n adv_n - M_np1 =
      (ε / (ε + lam * dt)) * (fB_n - dt * adv_n - M_np1) +
        (dt / (ε + lam * dt)) * (Q_n - lam * (M_n - fB_n)) := by
  rw [nonlinearBgkHfStep_def]; field_simp [h]; ring

/-- High-fidelity equilibrium relaxation estimate Eq. (4.11):
$|f^{n+1}_H - M^{n+1}_H| \le \left(\frac{C_1}{\lambda \Delta t} +
\frac{(L_Q + \lambda) C_0}{\lambda}\right) \varepsilon$. -/
theorem abs_nonlinearBgkHfStep_sub_maxwellian_le
    {ε dt lam L_Q C_0 C_1 Q_n M_n M_np1 fB_n adv_n : ℝ}
    (hε : 0 < ε) (hdt : 0 < dt) (hlam : 0 < lam)
    (hadv : |fB_n - dt * adv_n - M_np1| ≤ C_1)
    (hQ : |Q_n| ≤ L_Q * (C_0 * ε)) (hf : |fB_n - M_n| ≤ C_0 * ε) :
    |nonlinearBgkHfStep ε dt lam Q_n M_n M_np1 fB_n adv_n - M_np1| ≤
      (C_1 / (lam * dt) + (L_Q + lam) * C_0 / lam) * ε := by
  have hden : 0 < ε + lam * dt := by positivity
  have hld : 0 < lam * dt := by positivity
  rw [nonlinearBgkHfStep_sub_maxwellian_eq hden.ne']
  have h1 : |(ε / (ε + lam * dt)) * (fB_n - dt * adv_n - M_np1)| ≤ (C_1 / (lam * dt)) * ε := by
    rw [abs_mul, abs_of_pos (div_pos hε hden)]
    exact (mul_le_mul (div_le_div_of_nonneg_left hε.le hld (by linarith)) hadv
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : |(dt / (ε + lam * dt)) * (Q_n - lam * (M_n - fB_n))| ≤
      ((L_Q + lam) * C_0 / lam) * ε := by
    rw [abs_mul, abs_of_pos (div_pos hdt hden)]
    have hfrac : dt / (ε + lam * dt) ≤ 1 / lam := by rw [div_le_div_iff₀ hden hlam]; nlinarith
    exact (mul_le_mul hfrac (abs_collision_sub_bgk_le hlam.le hQ hf)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- High-to-low fidelity discrepancy estimate Eq. (4.16):
$|f^{n+1}_H - f^{n+1}_L| \le \frac{(L_Q + \lambda) C_0}{\lambda} \varepsilon$. -/
theorem abs_nonlinearBgkHfStep_sub_lfStep_le
    {ε dt lam L_Q C_0 Q_n M_n M_np1 fB_n adv_n : ℝ}
    (hε : 0 < ε) (hdt : 0 < dt) (hlam : 0 < lam)
    (hQ : |Q_n| ≤ L_Q * (C_0 * ε)) (hf : |fB_n - M_n| ≤ C_0 * ε) :
    |nonlinearBgkHfStep ε dt lam Q_n M_n M_np1 fB_n adv_n -
        nonlinearBgkLfStep ε dt lam M_np1 fB_n adv_n| ≤
      ((L_Q + lam) * C_0 / lam) * ε := by
  have hden : 0 < ε + lam * dt := by positivity
  rw [nonlinearBgkHfStep_sub_nonlinearBgkLfStep, abs_mul, abs_of_pos (div_pos hdt hden)]
  have hfrac : dt / (ε + lam * dt) ≤ 1 / lam := by rw [div_le_div_iff₀ hden hlam]; nlinarith
  exact (mul_le_mul hfrac (abs_collision_sub_bgk_le hlam.le hQ hf)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Theorem 4.3 — Weak Asymptotic-Preserving (AP) property of the
bi-fidelity nonlinear Boltzmann algorithm: if $\delta < \varepsilon$ and
$|f^n_B - M(f^n_B)| \le C_0 \varepsilon$, then the one-step bi-fidelity update
$f^{n+1}_B = \mathrm{nonlinearBifidStep}$ satisfies $|f^{n+1}_B - M(f^{n+1}_B)| \le
C_{\mathrm{total}} \varepsilon$ with an explicit $\varepsilon$-independent constant
$C_{\mathrm{total}}$. -/
theorem nonlinearBifid_weak_ap (L_v : ℝ) {N_v N_x : ℕ} [NeZero N_v] (B : ℝ → ℝ → ℝ)
    {ε dt lam δ L_Q L_M C_0 C_1 : ℝ} {M_cap : ℕ}
    (hε : 0 < ε) (hdt : 0 < dt) (hlam : 0 < lam)
    (hδ_nonneg : 0 ≤ δ) (hδ_lt : δ < ε) (hCap : N_v ^ 2 ≤ M_cap)
    (hLQ : 0 ≤ L_Q) (hLM : 0 ≤ L_M) (hC0 : 0 ≤ C_0)
    (M_n M_np1 MB_np1 fB_n adv_n : VelGridIdx N_v 2 → SpatialVec N_x)
    (hprep : ∀ ℓ i, |fB_n ℓ i - M_n ℓ i| ≤ C_0 * ε)
    (hQ : ∀ ℓ i, |dvmCollisionOp L_v B (fun m ↦ fB_n m i) (fun m ↦ fB_n m i) ℓ| ≤
      L_Q * (C_0 * ε))
    (hadv : ∀ ℓ i, |fB_n ℓ i - dt * adv_n ℓ i - M_np1 ℓ i| ≤ C_1)
    (hM_lip : ∀ ℓ i,
      |M_np1 ℓ i - MB_np1 ℓ i| ≤
        L_M * (Finset.univ.sup' Finset.univ_nonempty fun m : VelGridIdx N_v 2 ↦
          |(WithLp.toLp 2 fun j : Fin N_x ↦
              nonlinearBgkHfStep ε dt lam
                (dvmCollisionOp L_v B (fun q ↦ fB_n q j) (fun q ↦ fB_n q j) m)
                (M_n m j) (M_np1 m j) (fB_n m j) (adv_n m j)) i -
            nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n m i|)) :
    let C_hl := (L_Q + lam) * C_0 / lam
    let C_bf := (2 : ℝ) ^ (N_v ^ 2) * C_hl + 1
    let C_total := (1 + L_M) * C_bf + (C_1 / (lam * dt) + C_hl)
    ∀ ℓ i,
      |nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n ℓ i - MB_np1 ℓ i| ≤
        C_total * ε := by
  dsimp only
  let e := velGridEquiv N_v 2
  let fL_flat := bifidLfFlat ε dt lam M_np1 fB_n adv_n
  let fH_flat := bifidHfFlat L_v B ε dt lam M_n M_np1 fB_n adv_n
  let γ_flat := pivotedCholeskyNormNodes fL_flat M_cap δ
  let C_hl := (L_Q + lam) * C_0 / lam
  let C_bf := (2 : ℝ) ^ (N_v ^ 2) * C_hl + 1
  have hChl_nonneg : 0 ≤ C_hl := by positivity
  have hBF_err : ∀ (m : VelGridIdx N_v 2) (i : Fin N_x),
      |fH_flat (e m) i -
          nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n m i| ≤ C_bf * ε := by
    intro m i
    have h41 := bfPointwise_error_le_cholesky fL_flat fH_flat hCap hδ_nonneg (e m) i
    dsimp only at h41
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun idx : Fin (N_v ^ 2) ↦
        |fH_flat idx i - fL_flat idx i|) ≤ C_hl * ε := by
      rw [Finset.sup'_le_iff]; intro idx _
      exact abs_nonlinearBgkHfStep_sub_lfStep_le hε hdt hlam
        (hQ (e.symm idx) i) (hprep (e.symm idx) i)
    have hpow : (2 : ℝ) ^ γ_flat.card ≤ (2 : ℝ) ^ (N_v ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (card_pivotedCholeskyNodes_le fL_flat M_cap (δ ^ 2))
    have hstep1 :
        |fH_flat (e m) i -
            nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n m i| ≤
          (2 : ℝ) ^ (N_v ^ 2) * (C_hl * ε) + δ :=
      h41.trans (add_le_add (mul_le_mul hpow hsup
        (Finset.le_sup'_of_le _ (Finset.mem_univ (e m)) (abs_nonneg _)) (by positivity)) le_rfl)
    linarith
  intro ℓ i
  have h1 : |nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n ℓ i -
      fH_flat (e ℓ) i| ≤ C_bf * ε := by rw [abs_sub_comm]; exact hBF_err ℓ i
  have h2 : |fH_flat (e ℓ) i - M_np1 ℓ i| ≤ (C_1 / (lam * dt) + C_hl) * ε := by
    have heq : fH_flat (e ℓ) i = nonlinearBgkHfStep ε dt lam
        (dvmCollisionOp L_v B (fun m ↦ fB_n m i) (fun m ↦ fB_n m i) ℓ)
        (M_n ℓ i) (M_np1 ℓ i) (fB_n ℓ i) (adv_n ℓ i) := by simp [fH_flat, bifidHfFlat, e]
    rw [heq]
    exact abs_nonlinearBgkHfStep_sub_maxwellian_le hε hdt hlam (hadv ℓ i) (hQ ℓ i) (hprep ℓ i)
  have h3 : |M_np1 ℓ i - MB_np1 ℓ i| ≤ L_M * (C_bf * ε) := by
    refine (hM_lip ℓ i).trans (mul_le_mul_of_nonneg_left ?_ hLM)
    rw [Finset.sup'_le_iff]; intro m _
    have hm : (WithLp.toLp 2 fun j : Fin N_x ↦ nonlinearBgkHfStep ε dt lam
        (dvmCollisionOp L_v B (fun q ↦ fB_n q j) (fun q ↦ fB_n q j) m)
        (M_n m j) (M_np1 m j) (fB_n m j) (adv_n m j)) i = fH_flat (e m) i := by
      simp [fH_flat, bifidHfFlat, e]
    rw [hm]; exact hBF_err m i
  have htri : |nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n ℓ i - MB_np1 ℓ i| ≤
      |nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n ℓ i - fH_flat (e ℓ) i| +
        |fH_flat (e ℓ) i - M_np1 ℓ i| + |M_np1 ℓ i - MB_np1 ℓ i| := by
    calc |nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n ℓ i - MB_np1 ℓ i|
        = |(nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n ℓ i - fH_flat (e ℓ) i) +
            (fH_flat (e ℓ) i - M_np1 ℓ i) + (M_np1 ℓ i - MB_np1 ℓ i)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Existential uniform-constant form of Theorem 4.3: there exists an
$\varepsilon$-independent constant $C_{\mathrm{total}} \ge 0$ such that
$|f^{n+1}_B - M(f^{n+1}_B)| \le C_{\mathrm{total}} \varepsilon$. -/
theorem exists_const_nonlinearBifid_weak_ap (L_v : ℝ) {N_v N_x : ℕ} [NeZero N_v] (B : ℝ → ℝ → ℝ)
    {ε dt lam δ L_Q L_M C_0 C_1 : ℝ} {M_cap : ℕ}
    (hε : 0 < ε) (hdt : 0 < dt) (hlam : 0 < lam)
    (hδ_nonneg : 0 ≤ δ) (hδ_lt : δ < ε) (hCap : N_v ^ 2 ≤ M_cap)
    (hLQ : 0 ≤ L_Q) (hLM : 0 ≤ L_M) (hC0 : 0 ≤ C_0) (hC1 : 0 ≤ C_1)
    (M_n M_np1 MB_np1 fB_n adv_n : VelGridIdx N_v 2 → SpatialVec N_x)
    (hprep : ∀ ℓ i, |fB_n ℓ i - M_n ℓ i| ≤ C_0 * ε)
    (hQ : ∀ ℓ i, |dvmCollisionOp L_v B (fun m ↦ fB_n m i) (fun m ↦ fB_n m i) ℓ| ≤
      L_Q * (C_0 * ε))
    (hadv : ∀ ℓ i, |fB_n ℓ i - dt * adv_n ℓ i - M_np1 ℓ i| ≤ C_1)
    (hM_lip : ∀ ℓ i,
      |M_np1 ℓ i - MB_np1 ℓ i| ≤
        L_M * (Finset.univ.sup' Finset.univ_nonempty fun m : VelGridIdx N_v 2 ↦
          |(WithLp.toLp 2 fun j : Fin N_x ↦
              nonlinearBgkHfStep ε dt lam
                (dvmCollisionOp L_v B (fun q ↦ fB_n q j) (fun q ↦ fB_n q j) m)
                (M_n m j) (M_np1 m j) (fB_n m j) (adv_n m j)) i -
            nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n m i|)) :
    ∃ C_total : ℝ, 0 ≤ C_total ∧ ∀ ℓ i,
      |nonlinearBifidStep L_v B ε dt lam M_cap δ M_n M_np1 fB_n adv_n ℓ i - MB_np1 ℓ i| ≤
        C_total * ε :=
  ⟨_, by positivity, nonlinearBifid_weak_ap L_v B hε hdt hlam hδ_nonneg hδ_lt hCap hLQ hLM hC0
    M_n M_np1 MB_np1 fB_n adv_n hprep hQ hadv hM_lip⟩

/-! ### Section 4: Numerical Benchmark Initial Conditions (Sections 5.1.2 and 5.2) -/

/-- Two-dimensional Maxwell molecule collision kernel
$B(\lVert v - v_* \rVert, \cos \theta) = (2\pi)^{-1}$ (Section 5.1.2). -/
noncomputable def maxwellMoleculeKernel2D : ℝ := (2 * Real.pi)⁻¹

@[simp, grind =]
theorem maxwellMoleculeKernel2D_def : maxwellMoleculeKernel2D = (2 * Real.pi)⁻¹ := rfl

lemma maxwellMoleculeKernel2D_pos : 0 < maxwellMoleculeKernel2D := by
  rw [maxwellMoleculeKernel2D_def]; positivity

/-- Initial density profile $\rho^0(x) = \frac{2 + \sin(2\pi x)}{3}$ for Test I(b)
(Section 5.1.2). -/
noncomputable def testIbDensity0 (x : ℝ) : ℝ := (2 + Real.sin (2 * Real.pi * x)) / 3

@[simp, grind =]
theorem testIbDensity0_def (x : ℝ) : testIbDensity0 x = (2 + Real.sin (2 * Real.pi * x)) / 3 := rfl

/-- Initial bulk velocity profile $u^0(x) = (\cos(2\pi x), 0)$ for Test I(b) (Section 5.1.2). -/
noncomputable def testIbBulkVel0 (x : ℝ) : VelSpace 2 := !₂[Real.cos (2 * Real.pi * x), 0]

@[simp, grind =]
theorem testIbBulkVel0_def (x : ℝ) : testIbBulkVel0 x = !₂[Real.cos (2 * Real.pi * x), 0] := rfl

/-- Initial temperature profile $T^0(x) = \frac{3 + \cos(2\pi x)}{4}$ for Test I(b)
(Section 5.1.2). -/
noncomputable def testIbTemp0 (x : ℝ) : ℝ := (3 + Real.cos (2 * Real.pi * x)) / 4

@[simp, grind =]
theorem testIbTemp0_def (x : ℝ) : testIbTemp0 x = (3 + Real.cos (2 * Real.pi * x)) / 4 := rfl

/-- Smooth non-equilibrium double-Maxwellian initial distribution for Test I(b)
(Section 5.1.2):
$f^{\mathrm{in}}(x, v) = \frac{\rho^0(x)}{4\pi T^0(x)}
\exp(-\lVert v - u^0(x) \rVert^2 / (2 T^0(x))) +
\frac{\rho^0(x)}{4\pi T^0(x)} \exp(-\lVert v + u^0(x) \rVert^2 / (2 T^0(x)))$. -/
noncomputable def testIbInitCond (x : ℝ) (v : VelSpace 2) : ℝ :=
  (testIbDensity0 x / (4 * Real.pi * testIbTemp0 x)) *
      Real.exp (-‖v - testIbBulkVel0 x‖ ^ 2 / (2 * testIbTemp0 x)) +
    (testIbDensity0 x / (4 * Real.pi * testIbTemp0 x)) *
      Real.exp (-‖v + testIbBulkVel0 x‖ ^ 2 / (2 * testIbTemp0 x))

@[simp, grind =]
theorem testIbInitCond_def (x : ℝ) (v : VelSpace 2) :
    testIbInitCond x v =
      (testIbDensity0 x / (4 * Real.pi * testIbTemp0 x)) *
          Real.exp (-‖v - testIbBulkVel0 x‖ ^ 2 / (2 * testIbTemp0 x)) +
        (testIbDensity0 x / (4 * Real.pi * testIbTemp0 x)) *
          Real.exp (-‖v + testIbBulkVel0 x‖ ^ 2 / (2 * testIbTemp0 x)) := rfl

/-- Uniform positive lower bound $1/3 \le \rho^0(x)$ on the Test I(b) initial density. -/
theorem one_third_le_testIbDensity0 (x : ℝ) : 1 / 3 ≤ testIbDensity0 x := by
  rw [testIbDensity0_def]; linarith [Real.neg_one_le_sin (2 * Real.pi * x)]

/-- Uniform positive lower bound $1/2 \le T^0(x)$ on the Test I(b) initial temperature. -/
theorem one_half_le_testIbTemp0 (x : ℝ) : 1 / 2 ≤ testIbTemp0 x := by
  rw [testIbTemp0_def]; linarith [Real.neg_one_le_cos (2 * Real.pi * x)]

/-- Decomposition of `testIbInitCond` as the equal-weight average of two counter-streaming 2D
Maxwellians with bulk velocities $\pm u^0(x)$. -/
theorem testIbInitCond_eq_half_sum (x : ℝ) (v : VelSpace 2) :
    testIbInitCond x v =
      (1 / 2 : ℝ) *
          maxwellianProfile2D (testIbDensity0 x) (testIbBulkVel0 x) (testIbTemp0 x) v +
        (1 / 2 : ℝ) *
          maxwellianProfile2D (testIbDensity0 x) (-testIbBulkVel0 x) (testIbTemp0 x) v := by
  rw [testIbInitCond_def, maxwellianProfile2D_apply, maxwellianProfile2D_apply, sub_neg_eq_add]
  ring

/-- Strict pointwise positivity $0 < f^{\mathrm{in}}(x, v)$ of the Test I(b) initial condition. -/
theorem testIbInitCond_pos (x : ℝ) (v : VelSpace 2) : 0 < testIbInitCond x v := by
  have hρ : 0 < testIbDensity0 x := by linarith [one_third_le_testIbDensity0 x]
  have hT : 0 < testIbTemp0 x := by linarith [one_half_le_testIbTemp0 x]
  rw [testIbInitCond_eq_half_sum]
  exact add_pos (mul_pos (by positivity) (maxwellianProfile2D_pos hρ hT _ v))
    (mul_pos (by positivity) (maxwellianProfile2D_pos hρ hT _ v))

/-- Exact initial density $\rho(f^{\mathrm{in}}(x, \cdot)) = \rho^0(x)$ for Test I(b). -/
theorem velDensity_testIbInitCond (x : ℝ) : velDensity (testIbInitCond x) = testIbDensity0 x := by
  have hT : 0 < testIbTemp0 x := by linarith [one_half_le_testIbTemp0 x]
  have hfun : testIbInitCond x = fun v ↦
      (1 / 2 : ℝ) * maxwellianProfile2D (testIbDensity0 x) (testIbBulkVel0 x) (testIbTemp0 x) v +
        (1 / 2 : ℝ) *
          maxwellianProfile2D (testIbDensity0 x) (-testIbBulkVel0 x) (testIbTemp0 x) v :=
    funext (testIbInitCond_eq_half_sum x)
  rw [velDensity_def, hfun, integral_add
      ((integrable_maxwellianProfile2D _ _ hT).const_mul _)
      ((integrable_maxwellianProfile2D _ _ hT).const_mul _),
    integral_const_mul, integral_const_mul, ← velDensity_def, ← velDensity_def,
    velDensity_maxwellianProfile2D hT, velDensity_maxwellianProfile2D hT]
  ring

private lemma integrable_maxwellianProfile2D_smul {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (u : VelSpace 2) :
    Integrable (fun v : VelSpace 2 ↦ maxwellianProfile2D ρ u T v • v) := by
  have hb : 0 < 1 / (2 * T) := by positivity
  have hr : Integrable (fun v : VelSpace 2 ↦ ‖v‖ * Real.exp (-‖v‖ ^ 2 / (2 * T))) := by
    rw [MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (VelSpace 2))
      (f := fun r : ℝ ↦ r * Real.exp (-r ^ 2 / (2 * T))), finrank_euclideanSpace_fin]
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).congr_fun
      (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_two, show (2 - 1 : ℕ) = 1 from rfl, pow_one, smul_eq_mul, ← mul_assoc, ← sq]
    congr 2; ring
  have h1 : Integrable (fun v : VelSpace 2 ↦ maxwellianProfile2D ρ u T v * ‖v - u‖) := by
    refine ((hr.const_mul (ρ / (2 * Real.pi * T))).comp_add_right (-u)).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [maxwellianProfile2D_apply, sub_eq_add_neg]; ring
  have h2 : Integrable (fun v : VelSpace 2 ↦ maxwellianProfile2D ρ u T v * ‖u‖) :=
    (integrable_maxwellianProfile2D ρ u hT).mul_const ‖u‖
  have hmeas : AEStronglyMeasurable
      (fun v : VelSpace 2 ↦ maxwellianProfile2D ρ u T v • v) volume :=
    (show Continuous (fun v : VelSpace 2 ↦ maxwellianProfile2D ρ u T v • v) by
      simp only [maxwellianProfile2D_apply]; fun_prop).aestronglyMeasurable
  refine (h1.add h2).mono' hmeas (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (maxwellianProfile2D_pos hρ hT u v), Pi.add_apply,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_add_le (v - u) u)
    (maxwellianProfile2D_pos hρ hT u v).le

private lemma integral_maxwellianProfile2D_smul {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (u : VelSpace 2) :
    (∫ v : VelSpace 2, maxwellianProfile2D ρ u T v • v) = ρ • u := by
  have hbu := bulkVelocity_maxwellianProfile2D hρ hT u
  rw [bulkVelocity_def, velDensity_maxwellianProfile2D hT u] at hbu
  calc (∫ v : VelSpace 2, maxwellianProfile2D ρ u T v • v)
      = ρ • (ρ⁻¹ • ∫ v : VelSpace 2, maxwellianProfile2D ρ u T v • v) := by
        rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    _ = ρ • u := by rw [hbu]

/-- Exact vanishing of the initial net bulk velocity $u(f^{\mathrm{in}}(x, \cdot)) = 0$ for
Test I(b). -/
theorem bulkVelocity_testIbInitCond (x : ℝ) : bulkVelocity (testIbInitCond x) = 0 := by
  have hρ : 0 < testIbDensity0 x := by linarith [one_third_le_testIbDensity0 x]
  have hT : 0 < testIbTemp0 x := by linarith [one_half_le_testIbTemp0 x]
  have h1 : Integrable (fun v : VelSpace 2 ↦ (1 / 2 : ℝ) •
      (maxwellianProfile2D (testIbDensity0 x) (testIbBulkVel0 x) (testIbTemp0 x) v • v)) :=
    (integrable_maxwellianProfile2D_smul hρ hT (testIbBulkVel0 x)).smul (1 / 2 : ℝ)
  have h2 : Integrable (fun v : VelSpace 2 ↦ (1 / 2 : ℝ) •
      (maxwellianProfile2D (testIbDensity0 x) (-testIbBulkVel0 x) (testIbTemp0 x) v • v)) :=
    (integrable_maxwellianProfile2D_smul hρ hT (-testIbBulkVel0 x)).smul (1 / 2 : ℝ)
  rw [bulkVelocity_def]
  have hrew : (fun v : VelSpace 2 ↦ testIbInitCond x v • v) = fun v : VelSpace 2 ↦
      (1 / 2 : ℝ) •
          (maxwellianProfile2D (testIbDensity0 x) (testIbBulkVel0 x) (testIbTemp0 x) v • v) +
        (1 / 2 : ℝ) •
          (maxwellianProfile2D (testIbDensity0 x) (-testIbBulkVel0 x) (testIbTemp0 x) v • v) := by
    ext v c
    simp only [testIbInitCond_eq_half_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hrew, integral_add h1 h2, integral_smul, integral_smul,
    integral_maxwellianProfile2D_smul hρ hT (testIbBulkVel0 x),
    integral_maxwellianProfile2D_smul hρ hT (-testIbBulkVel0 x)]
  simp

/-- Discontinuous Riemann shock initial distribution for Test II (Section 5.2.1):
$f^{\mathrm{in}}(x, v) = M_{1, \mathbf{0}, 1}(v)$ for $x \in [0, 0.5]$ and
$M_{1/8, \mathbf{0}, 1/4}(v)$ for $x \in (0.5, 1]$. -/
noncomputable def testIIInitCond (x : ℝ) (v : VelSpace 2) : ℝ :=
  if x ≤ 1 / 2 then maxwellianProfile2D 1 0 1 v else maxwellianProfile2D (1 / 8) 0 (1 / 4) v

@[simp, grind =]
theorem testIIInitCond_def (x : ℝ) (v : VelSpace 2) :
    testIIInitCond x v =
      if x ≤ 1 / 2 then maxwellianProfile2D 1 0 1 v
      else maxwellianProfile2D (1 / 8) 0 (1 / 4) v := rfl

theorem testIIInitCond_eq_left {x : ℝ} (hx : x ≤ 1 / 2) :
    testIIInitCond x = maxwellianProfile2D 1 0 1 := by
  ext v; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem testIIInitCond_eq_right {x : ℝ} (hx : 1 / 2 < x) :
    testIIInitCond x = maxwellianProfile2D (1 / 8) 0 (1 / 4) := by
  ext v; exact ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)

/-- Strict pointwise positivity $0 < f^{\mathrm{in}}(x, v)$ of the Test II Riemann initial
condition. -/
theorem testIIInitCond_pos (x : ℝ) (v : VelSpace 2) : 0 < testIIInitCond x v := by
  rw [testIIInitCond_def]; split_ifs
  · exact maxwellianProfile2D_pos zero_lt_one zero_lt_one 0 v
  · exact maxwellianProfile2D_pos (by positivity) (by positivity) 0 v

/-- Exact piecewise macroscopic moments $(\rho, u, T)$ of `testIIInitCond` on $[0, 0.5]$ and
$(0.5, 1]$. -/
theorem testIIInitCond_moments (x : ℝ) :
    (x ≤ 1 / 2 → velDensity (testIIInitCond x) = 1 ∧ bulkVelocity (testIIInitCond x) = 0 ∧
      kineticTemp2D (testIIInitCond x) = 1) ∧
    (1 / 2 < x → velDensity (testIIInitCond x) = 1 / 8 ∧ bulkVelocity (testIIInitCond x) = 0 ∧
      kineticTemp2D (testIIInitCond x) = 1 / 4) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [testIIInitCond_eq_left hx]
    exact ⟨velDensity_maxwellianProfile2D zero_lt_one 0,
      bulkVelocity_maxwellianProfile2D zero_lt_one zero_lt_one 0,
      kineticTemp2D_maxwellianProfile2D zero_lt_one zero_lt_one 0⟩
  · rw [testIIInitCond_eq_right hx]
    exact ⟨velDensity_maxwellianProfile2D (by positivity) 0,
      bulkVelocity_maxwellianProfile2D (by positivity) (by positivity) 0,
      kineticTemp2D_maxwellianProfile2D (by positivity) (by positivity) 0⟩

/-- Discontinuous blast wave initial distribution for Test III (Section 5.2.2) on the symmetric
unit-length domain $[-0.5, 0.5] = [-0.5, -0.3] \cup (-0.3, 0.3] \cup (0.3, 0.5]$:
$M_{1, (1, 0), 2}(v)$ on $[-0.5, -0.3]$, $M_{1, (0, 0), 1/4}(v)$ on $(-0.3, 0.3]$, and
$M_{1, (-1, 0), 2}(v)$ on $(0.3, 0.5]$. -/
noncomputable def testIIIInitCond (x : ℝ) (v : VelSpace 2) : ℝ :=
  if x ≤ -(3 / 10 : ℝ) then maxwellianProfile2D 1 !₂[1, 0] 2 v
  else if x ≤ (3 / 10 : ℝ) then maxwellianProfile2D 1 !₂[0, 0] (1 / 4) v
  else maxwellianProfile2D 1 !₂[-1, 0] 2 v

@[simp, grind =]
theorem testIIIInitCond_def (x : ℝ) (v : VelSpace 2) :
    testIIIInitCond x v =
      if x ≤ -(3 / 10 : ℝ) then maxwellianProfile2D 1 !₂[1, 0] 2 v
      else if x ≤ (3 / 10 : ℝ) then maxwellianProfile2D 1 !₂[0, 0] (1 / 4) v
      else maxwellianProfile2D 1 !₂[-1, 0] 2 v := rfl

theorem testIIIInitCond_eq_left {x : ℝ} (hx : x ≤ -(3 / 10 : ℝ)) :
    testIIIInitCond x = maxwellianProfile2D 1 !₂[1, 0] 2 := by
  ext v; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem testIIIInitCond_eq_mid {x : ℝ} (hx1 : -(3 / 10 : ℝ) < x) (hx2 : x ≤ (3 / 10 : ℝ)) :
    testIIIInitCond x = maxwellianProfile2D 1 !₂[0, 0] (1 / 4) := by
  ext v; rw [testIIIInitCond_def, ite_eq_right_iff.mpr (fun h ↦ absurd hx1 (not_lt.mpr h)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx2 h)]

theorem testIIIInitCond_eq_right {x : ℝ} (hx : (3 / 10 : ℝ) < x) :
    testIIIInitCond x = maxwellianProfile2D 1 !₂[-1, 0] 2 := by
  ext v; have hx1 : ¬ x ≤ -(3 / 10 : ℝ) := by linarith
  have hx2 : ¬ x ≤ (3 / 10 : ℝ) := not_le.mpr hx
  rw [testIIIInitCond_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hx2)]

/-- Strict pointwise positivity $0 < f^{\mathrm{in}}(x, v)$ of the Test III blast wave initial
condition. -/
theorem testIIIInitCond_pos (x : ℝ) (v : VelSpace 2) : 0 < testIIIInitCond x v := by
  rw [testIIIInitCond_def]
  split_ifs <;> exact maxwellianProfile2D_pos zero_lt_one (by positivity) _ v

/-- Exact piecewise macroscopic moments $(\rho, u, T)$ of `testIIIInitCond` across the three
blast-wave regions $[-0.5, -0.3]$, $(-0.3, 0.3]$, and $(0.3, 0.5]$. -/
theorem testIIIInitCond_moments (x : ℝ) :
    (x ≤ -(3 / 10 : ℝ) → velDensity (testIIIInitCond x) = 1 ∧
      bulkVelocity (testIIIInitCond x) = !₂[1, 0] ∧ kineticTemp2D (testIIIInitCond x) = 2) ∧
    (-(3 / 10 : ℝ) < x ∧ x ≤ (3 / 10 : ℝ) → velDensity (testIIIInitCond x) = 1 ∧
      bulkVelocity (testIIIInitCond x) = !₂[0, 0] ∧ kineticTemp2D (testIIIInitCond x) = 1 / 4) ∧
    ((3 / 10 : ℝ) < x → velDensity (testIIIInitCond x) = 1 ∧
      bulkVelocity (testIIIInitCond x) = !₂[-1, 0] ∧ kineticTemp2D (testIIIInitCond x) = 2) := by
  have hmom : ∀ (u : VelSpace 2) {T : ℝ}, 0 < T →
      velDensity (maxwellianProfile2D 1 u T) = 1 ∧ bulkVelocity (maxwellianProfile2D 1 u T) = u ∧
        kineticTemp2D (maxwellianProfile2D 1 u T) = T := fun u _ hT ↦
    ⟨velDensity_maxwellianProfile2D hT u, bulkVelocity_maxwellianProfile2D zero_lt_one hT u,
      kineticTemp2D_maxwellianProfile2D zero_lt_one hT u⟩
  exact ⟨fun hx ↦ testIIIInitCond_eq_left hx ▸ hmom _ (by positivity),
    fun ⟨hx1, hx2⟩ ↦ testIIIInitCond_eq_mid hx1 hx2 ▸ hmom _ (by positivity),
    fun hx ↦ testIIIInitCond_eq_right hx ▸ hmom _ (by positivity)⟩

end Papers.arxiv_2507_19945
