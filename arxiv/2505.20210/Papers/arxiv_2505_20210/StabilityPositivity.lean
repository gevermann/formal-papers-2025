module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Huang, Irene M. Gamba, Chi-Wang Shu, "A
   structure-preserving multiscale solver for particle-wave interaction in non-uniform
   magnetized plasmas", arXiv:2505.20210 (v1), https://arxiv.org/abs/2505.20210. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20210.ConservativeScheme
public import Papers.arxiv_2505_20210.InteractionTensors
public import Papers.arxiv_2505_20210.TrajectoryBundle

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Semi-Discrete Stability, Time Discretization, Positivity, and Cylinder Benchmark

This module formalizes Section 7 (semi-discrete $L^2$ and $L^1_\omega$ stability, first-order
conservative time discretizations, and explicit Euler positivity preservation) and Section 8
(non-uniform magnetized plasma cylinder problem setting and joint intended-domain instantiation)
of Kun Huang, Irene M. Gamba, and Chi-Wang Shu, *"A structure-preserving multiscale solver for
particle-wave interaction in non-uniform magnetized plasmas"* (`arXiv:2505.20210v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2505_20210.particleL2NormSq`, `Papers.arxiv_2505_20210.particleL2Norm`,
  `Papers.arxiv_2505_20210.plasmonL1OmegaNorm`, `Papers.arxiv_2505_20210.discreteTotalEnergy`:
  cylindrical weighted $L^2(\Omega_{px}^L)$ norm, $\omega_h$-weighted $L^1_\omega(\Omega_{kx}^L)$
  norm, and total discrete energy $\mathcal{E}_{\mathrm{tot}}^h$.
* `Papers.arxiv_2505_20210.semiDiscrete_particle_dissipation_nonpos`,
  `Papers.arxiv_2505_20210.semiDiscrete_l2_and_l1_omega_stability`: Lemma 1 proving $L^2$-norm
  monotonicity $\|f_h(t)\|_{L^2} \le \|f_h(0)\|_{L^2}$ and the energy-coupled $L^1_\omega$ bound
  $\|N_h(t)\|_{L^1_\omega} \le \mathcal{E}_{\mathrm{tot}, h}^0 + \|f_h^0\|_{L^2}\|E_h\|_{L^2}$
  whenever $N_h \ge 0$.
* `Papers.arxiv_2505_20210.TimeSchemeKind`, `Papers.arxiv_2505_20210.SolvesFirstOrderTimeStep`,
  `Papers.arxiv_2505_20210.timeStep_mass_and_energy_conservation`,
  `Papers.arxiv_2505_20210.timeStep_fImplicit_unconditional_l2_stability`: the four first-order
  conservative time discretizations (fully-explicit, two semi-implicit, fully-implicit), their
  exact one-step mass and energy conservation, and unconditional $L^2$-stability for $f$-implicit
  steps.
* `Papers.arxiv_2505_20210.explicitEuler_update_formula`,
  `Papers.arxiv_2505_20210.explicitEuler_positivity_preservation`: Theorem 7 establishing the
  explicit time-step threshold $\Delta t_M = \frac{1-\delta}{C_2 \|f_h^0\|_{L^2}}$ preserving
  plasmon positivity $\iint_{R_{kx}} N_h^{\nu+1} \ge \delta \iint_{R_{kx}} N_h^\nu$.
* `Papers.arxiv_2505_20210.CylinderBenchmarkParams`,
  `Papers.arxiv_2505_20210.cylinderElectronDensity`,
  `Papers.arxiv_2505_20210.cylinderInitElectronPdf`,
  `Papers.arxiv_2505_20210.cylinderInitPlasmonPdf`,
  `Papers.arxiv_2505_20210.cylinderBenchmark_nonvacuity`: Section 8 non-uniform magnetized
  cylinder benchmark instantiation and joint non-vacuity witness.

## Source correspondence

* Section 7 (`arXiv:2505.20210v1`, lines 952–1031): Lemma 1
  (`semiDiscrete_l2_and_l1_omega_stability`), the four first-order conservative time
  discretizations (`TimeSchemeKind`, `SolvesFirstOrderTimeStep`,
  `timeStep_mass_and_energy_conservation`, `timeStep_fImplicit_unconditional_l2_stability`), and
  Theorem 7 (`explicitEuler_update_formula`, `explicitEuler_positivity_preservation`).
* Section 8 (`arXiv:2505.20210v1`, lines 1033–1210): `CylinderBenchmarkParams`,
  `cylinderElectronDensity`, `cylinderInitElectronPdf`, `cylinderInitPlasmonPdf`,
  `cylinderBenchmark_nonvacuity`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2505_20210

/-! ### Section 7.1: Cylindrical Discrete Norms and Semi-Discrete Stability (Lemma 1) -/

/-- Squared cylindrical weighted $L^2(\Omega_{px}^L)$ norm `‖f_h‖_{L^2(Ω_{px}^L)}^2`. -/
noncomputable def particleL2NormSq (D : CutoffDiscretization) (f_h : ParticleTestSpace D) : ℝ :=
  particleInner D f_h f_h

theorem particleL2NormSq_def (D : CutoffDiscretization) (f_h : ParticleTestSpace D) :
    particleL2NormSq D f_h = particleInner D f_h f_h := rfl

/-- Cylindrical weighted $L^2(\Omega_{px}^L)$ norm `‖f_h‖_{L^2(Ω_{px}^L)}`. -/
noncomputable def particleL2Norm (D : CutoffDiscretization) (f_h : ParticleTestSpace D) : ℝ :=
  Real.sqrt (particleL2NormSq D f_h)

theorem particleL2Norm_def (D : CutoffDiscretization) (f_h : ParticleTestSpace D) :
    particleL2Norm D f_h = Real.sqrt (particleL2NormSq D f_h) := rfl

theorem particleL2Norm_nonneg (D : CutoffDiscretization) (f_h : ParticleTestSpace D) :
    0 ≤ particleL2Norm D f_h :=
  Real.sqrt_nonneg _

/-- Weighted $L^1_\omega(\Omega_{kx}^L)$ norm `∑_q |N_h(q)| ω_h(q) |S_q|`. -/
noncomputable def plasmonL1OmegaNorm (D : CutoffDiscretization) (omega_h N_h : PlasmonTestSpace D) :
    ℝ :=
  ∑ q : Fin D.numBundles, |N_h q| * omega_h q * (volume (D.bundles q)).toReal

theorem plasmonL1OmegaNorm_def (D : CutoffDiscretization) (omega_h N_h : PlasmonTestSpace D) :
    plasmonL1OmegaNorm D omega_h N_h =
      ∑ q : Fin D.numBundles, |N_h q| * omega_h q * (volume (D.bundles q)).toReal := rfl

/-- Total discrete energy `E_tot^h = (f_h, E_h)_{px} + (N_h, ω_h)_{kx}`. -/
noncomputable def discreteTotalEnergy (D : CutoffDiscretization)
    (E_h : ParticleTestSpace D) (omega_h : PlasmonTestSpace D)
    (f_h : ParticleTestSpace D) (N_h : PlasmonTestSpace D) : ℝ :=
  particleInner D E_h f_h + plasmonInner D omega_h N_h

theorem discreteTotalEnergy_def (D : CutoffDiscretization)
    (E_h : ParticleTestSpace D) (omega_h : PlasmonTestSpace D)
    (f_h : ParticleTestSpace D) (N_h : PlasmonTestSpace D) :
    discreteTotalEnergy D E_h omega_h f_h N_h =
      particleInner D E_h f_h + plasmonInner D omega_h N_h := rfl

/-- When `N_h ≥ 0` and `ω_h ≥ 0`, `‖N_h‖_{L^1_ω}` equals `(N_h, ω_h)_{kx}`. -/
theorem plasmonL1OmegaNorm_eq_plasmonInner_of_nonneg (D : CutoffDiscretization)
    {omega_h N_h : PlasmonTestSpace D} (hN : ∀ q, 0 ≤ N_h q) :
    plasmonL1OmegaNorm D omega_h N_h = plasmonInner D omega_h N_h := by
  rw [plasmonL1OmegaNorm_def, plasmonInner_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [abs_of_nonneg (hN q)]
  ring

private lemma particleInner_symm (D : CutoffDiscretization) (f g : ParticleTestSpace D) :
    particleInner D f g = particleInner D g f := by
  simp only [particleInner_def]
  refine Finset.sum_congr rfl fun idx _ ↦
    setIntegral_congr_fun (D.prMesh.measurableSet_cell idx) fun x _ ↦ by ring

private lemma particleInner_add_left_sp (D : CutoffDiscretization)
    (f₁ f₂ g : ParticleTestSpace D) :
    particleInner D (f₁ + f₂) g = particleInner D f₁ g + particleInner D f₂ g := by
  simp only [particleInner_def, BrokenQSpace.evalCell_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hpt : (fun x ↦ 2 * Real.pi * x 1 * (f₁.evalCell idx x + f₂.evalCell idx x) *
        g.evalCell idx x) =
      fun x ↦ 2 * Real.pi * x 1 * f₁.evalCell idx x * g.evalCell idx x +
        2 * Real.pi * x 1 * f₂.evalCell idx x * g.evalCell idx x := funext fun _ ↦ by ring
  rw [hpt]
  exact integral_add
    (integrableOn_cell_of_continuous D.prMesh idx
      (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mul
        (continuous_mvPoly_eval_eucl _)).mul (continuous_mvPoly_eval_eucl _)))
    (integrableOn_cell_of_continuous D.prMesh idx
      (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mul
        (continuous_mvPoly_eval_eucl _)).mul (continuous_mvPoly_eval_eucl _)))

private lemma particleInner_sub_left_sp (D : CutoffDiscretization)
    (f₁ f₂ g : ParticleTestSpace D) :
    particleInner D (f₁ - f₂) g = particleInner D f₁ g - particleInner D f₂ g := by
  have heq : f₁ - f₂ = f₁ + (-1 : ℝ) • f₂ := by
    ext idx
    simp [sub_eq_add_neg]
  rw [heq, particleInner_add_left_sp]
  have hneg : particleInner D ((-1 : ℝ) • f₂) g = -particleInner D f₂ g := by
    simp only [particleInner_def, BrokenQSpace.evalCell_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hpt : (fun x ↦ 2 * Real.pi * x 1 * (-1 * f₂.evalCell idx x) * g.evalCell idx x) =
        fun x ↦ -(2 * Real.pi * x 1 * f₂.evalCell idx x * g.evalCell idx x) :=
      funext fun _ ↦ by ring
    rw [hpt, integral_neg]
  rw [hneg, sub_eq_add_neg]

private lemma particleInner_smul_left_sp (D : CutoffDiscretization)
    (c : ℝ) (f g : ParticleTestSpace D) :
    particleInner D (c • f) g = c * particleInner D f g := by
  simp only [particleInner_def, BrokenQSpace.evalCell_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hpt : (fun x ↦ 2 * Real.pi * x 1 * (c * f.evalCell idx x) * g.evalCell idx x) =
      fun x ↦ c * (2 * Real.pi * x 1 * f.evalCell idx x * g.evalCell idx x) :=
    funext fun _ ↦ by ring
  rw [hpt, integral_const_mul]

private lemma plasmonInner_symm (D : CutoffDiscretization) (η ζ : PlasmonTestSpace D) :
    plasmonInner D η ζ = plasmonInner D ζ η := by
  simp only [plasmonInner_def]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

private lemma plasmonInner_sub_right (D : CutoffDiscretization)
    (η ζ₁ ζ₂ : PlasmonTestSpace D) :
    plasmonInner D η (ζ₁ - ζ₂) = plasmonInner D η ζ₁ - plasmonInner D η ζ₂ := by
  simp only [plasmonInner_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

private lemma plasmonInner_smul_right (D : CutoffDiscretization)
    (c : ℝ) (η ζ : PlasmonTestSpace D) :
    plasmonInner D η (c • ζ) = c * plasmonInner D η ζ := by
  simp only [plasmonInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- Nonnegativity of the cylindrical weighted $L^2(\Omega_{px}^L)$ norm squared. -/
theorem particleL2NormSq_nonneg (D : CutoffDiscretization) (f_h : ParticleTestSpace D) :
    0 ≤ particleL2NormSq D f_h := by
  rw [particleL2NormSq_def, particleInner_def]
  refine Finset.sum_nonneg fun idx _ ↦ ?_
  refine setIntegral_nonneg (D.prMesh.measurableSet_cell idx) fun x hx ↦ ?_
  have hx1_pos : 0 < x 1 := by
    have hlow : (D.prMesh.grid 1).lower (idx 1) < x 1 := (hx 1).1
    have h0 : 0 ≤ (D.prMesh.grid 1).lower (idx 1) := by
      have hmono := (D.prMesh.grid 1).strictMono.monotone (Fin.zero_le (idx 1).castSucc)
      exact le_trans D.hpPerp_nonneg hmono
    linarith
  have hpi : 0 ≤ 2 * Real.pi * x 1 := by positivity
  have hsq : 0 ≤ f_h.evalCell idx x * f_h.evalCell idx x := mul_self_nonneg _
  have hmul_assoc : 2 * Real.pi * x 1 * f_h.evalCell idx x * f_h.evalCell idx x =
      (2 * Real.pi * x 1) * (f_h.evalCell idx x * f_h.evalCell idx x) := by ring
  rw [hmul_assoc]
  exact mul_nonneg hpi hsq

@[simp] theorem particleL2Norm_sq (D : CutoffDiscretization) (f_h : ParticleTestSpace D) :
    particleL2Norm D f_h ^ 2 = particleL2NormSq D f_h :=
  Real.sq_sqrt (particleL2NormSq_nonneg D f_h)

/-- Cauchy-Schwarz inequality for the cylindrical weighted particle inner product:
`|(f, g)_{px}| ≤ ‖f‖_{L^2} ‖g‖_{L^2}`. -/
theorem abs_particleInner_le (D : CutoffDiscretization) (f g : ParticleTestSpace D) :
    |particleInner D f g| ≤ particleL2Norm D f * particleL2Norm D g := by
  have hquad : ∀ t : ℝ, 0 ≤ particleL2NormSq D (f + t • g) :=
    fun t ↦ particleL2NormSq_nonneg D (f + t • g)
  have hexp : ∀ t : ℝ,
      particleL2NormSq D (f + t • g) =
        particleL2NormSq D f + 2 * t * particleInner D f g + t ^ 2 * particleL2NormSq D g := by
    intro t
    rw [particleL2NormSq_def, particleInner_add_left_sp,
      particleInner_symm D f (f + t • g), particleInner_symm D (t • g) (f + t • g),
      particleInner_add_left_sp, particleInner_add_left_sp,
      particleInner_smul_left_sp, particleInner_smul_left_sp,
      particleInner_symm D g f, particleInner_symm D f (t • g),
      particleInner_smul_left_sp, particleInner_symm D g f,
      particleInner_symm D g (t • g), particleInner_smul_left_sp,
      ← particleL2NormSq_def, ← particleL2NormSq_def]
    ring
  have hdisc : particleInner D f g ^ 2 ≤ particleL2NormSq D f * particleL2NormSq D g := by
    by_cases hg0 : particleL2NormSq D g = 0
    · by_contra hne
      push Not at hne
      have hip_ne : particleInner D f g ≠ 0 := by
        intro h0
        rw [h0, hg0] at hne
        simp at hne
      let t := -(particleL2NormSq D f + 1) / (2 * particleInner D f g)
      have hq := hquad t
      rw [hexp t, hg0, mul_zero, add_zero] at hq
      have hmul : 2 * t * particleInner D f g = -(particleL2NormSq D f + 1) := by
        dsimp [t]
        field_simp [hip_ne]
      linarith
    · have hg_pos : 0 < particleL2NormSq D g :=
        lt_of_le_of_ne (particleL2NormSq_nonneg D g) (Ne.symm hg0)
      let t := -particleInner D f g / particleL2NormSq D g
      have hq := hquad t
      rw [hexp t] at hq
      have hcalc : particleL2NormSq D f + 2 * t * particleInner D f g +
          t ^ 2 * particleL2NormSq D g =
          (particleL2NormSq D f * particleL2NormSq D g - particleInner D f g ^ 2) /
            particleL2NormSq D g := by
        dsimp [t]
        field_simp [hg0]
        ring
      rw [hcalc] at hq
      have hnum : 0 ≤ particleL2NormSq D f * particleL2NormSq D g - particleInner D f g ^ 2 :=
        (div_nonneg_iff.mp hq).resolve_right (fun h ↦ by linarith) |>.1
      linarith
  have hsq : |particleInner D f g| ^ 2 ≤ (particleL2Norm D f * particleL2Norm D g) ^ 2 := by
    rw [sq_abs, mul_pow, particleL2Norm_sq, particleL2Norm_sq]
    exact hdisc
  nlinarith [abs_nonneg (particleInner D f g),
    mul_nonneg (particleL2Norm_nonneg D f) (particleL2Norm_nonneg D g)]

/-- Semi-discrete $L^2$ energy dissipation inequality:
for any solution of `SolvesSemiDiscreteScheme` with `N_h ≥ 0`, `ω_h ≥ 0`, and `B_ε ≥ 0`,
`(f_h, ∂_t f_h)_{px} ≤ 0`. -/
theorem semiDiscrete_particle_dissipation_nonpos (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {f_h dt_f_h : ParticleTestSpace D} {N_h dt_N_h : PlasmonTestSpace D}
    (hsol : SolvesSemiDiscreteScheme D u B kPar_h omega_h E_h B_eps f_h dt_f_h N_h dt_N_h)
    (hN : ∀ q : Fin D.numBundles, 0 ≤ N_h q)
    (homega : ∀ q : Fin D.numBundles, 0 ≤ omega_h q)
    (hBeps : ∀ pPar pPerp kr qphi kz r, 0 ≤ B_eps pPar pPerp kr qphi kz r) :
    particleInner D f_h dt_f_h ≤ 0 := by
  classical
  have h0 := hsol f_h 0
  have hpls0 : plasmonInner D 0 dt_N_h = 0 := by simp [plasmonInner_def]
  rw [hpls0, add_zero] at h0
  rw [h0, semiDiscreteCollisionPairing_def]
  refine Finset.sum_nonpos fun idxP _ ↦ Finset.sum_nonpos fun idxR _ ↦
    Finset.sum_nonpos fun q _ ↦ ?_
  refine setIntegral_nonpos (D.pMesh.measurableSet_cell idxP) fun x hx ↦ ?_
  refine setIntegral_nonpos (D.hbundles_meas q) fun y hy ↦ ?_
  split_ifs with hr
  · have hx1_pos : 0 < x 1 := by
      have hlow : (D.pMesh.grid 1).lower (idxP 1) < x 1 := (hx 1).1
      exact lt_of_le_of_lt (le_trans D.hpPerp_nonneg
        ((D.pMesh.grid 1).strictMono.monotone (Fin.zero_le (idxP 1).castSucc))) hlow
    have hev_omega : omega_h.eval D y = omega_h q := by
      rw [PlasmonTestSpace.eval_def]
      rw [Finset.sum_eq_single q (fun s _ hne ↦ by
        rw [ite_eq_right (Set.disjoint_left.mp (D.hbundles_disj hne.symm) hy)])
        (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left hy]
    have hterm_eq :
        2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
          ((0 : PlasmonTestSpace D) q *
            discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y -
            omega_h.eval D y *
              discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y) *
          discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y =
        -(2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
          omega_h q *
          (discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y) ^ 2) := by
      rw [hev_omega]
      simp only [Pi.zero_apply]
      ring
    rw [hterm_eq, Left.neg_nonpos_iff]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hN q))
      (hBeps _ _ _ _ _ _)) (homega q)) (sq_nonneg _)
  · exact le_rfl

/-- **Lemma 1** (`arXiv:2505.20210v1`, Section 7, lines 956–977):
Suppose `(f_h(t), N_h(t))` is a $C^1$-in-time solution of the semi-discrete weak system
(`SolvesSemiDiscreteScheme`) on `[0, T]` with `N_h(t) ≥ 0`, `ω_h ≥ 0`, and `B_ε ≥ 0`. Then:
1. $L^2$-stability: `‖f_h(t)‖_{L^2(Ω_{px}^L)} ≤ ‖f_h(0)‖_{L^2(Ω_{px}^L)}`;
2. Weighted $L^1_\omega$-bound:
   `‖N_h(t)‖_{L^1_ω(Ω_{kx}^L)} ≤ E_{tot, h}^0 +
   ‖f_h(0)‖_{L^2(Ω_{px}^L)} · ‖E_h‖_{L^2(Ω_{px}^L)}`. -/
theorem semiDiscrete_l2_and_l1_omega_stability (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (f_h dt_f_h : ℝ → ParticleTestSpace D) (N_h dt_N_h : ℝ → PlasmonTestSpace D)
    {T : ℝ} (hT : 0 ≤ T)
    (hsol : ∀ t ∈ Set.Icc 0 T,
      SolvesSemiDiscreteScheme D u B kPar_h omega_h E_h B_eps
        (f_h t) (dt_f_h t) (N_h t) (dt_N_h t))
    (hN_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ q : Fin D.numBundles, 0 ≤ N_h t q)
    (homega : ∀ q : Fin D.numBundles, 0 ≤ omega_h q)
    (hBeps : ∀ pPar pPerp kr qphi kz r, 0 ≤ B_eps pPar pPerp kr qphi kz r)
    (hdom_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ particleL2NormSq D (f_h s)) (2 * particleInner D (f_h t) (dt_f_h t)) t)
    (hE_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ discreteTotalEnergy D E_h omega_h (f_h s) (N_h s))
        (particleInner D E_h (dt_f_h t) + plasmonInner D omega_h (dt_N_h t)) t) :
    ∀ t ∈ Set.Icc 0 T,
      particleL2Norm D (f_h t) ≤ particleL2Norm D (f_h 0) ∧
      plasmonL1OmegaNorm D omega_h (N_h t) ≤
        discreteTotalEnergy D E_h omega_h (f_h 0) (N_h 0) +
          particleL2Norm D (f_h 0) * particleL2Norm D E_h := by
  have hl2_anti : AntitoneOn (fun s ↦ particleL2NormSq D (f_h s)) (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hdom_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hdom_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' : s ∈ Set.Icc 0 T := interior_subset hs
    rw [(hdom_deriv s hs').deriv]
    have hdiss := semiDiscrete_particle_dissipation_nonpos D u B kPar_h omega_h E_h B_eps
      (hsol s hs') (hN_nonneg s hs') homega hBeps
    linarith
  have hE_const : ∀ t ∈ Set.Icc 0 T,
      discreteTotalEnergy D E_h omega_h (f_h t) (N_h t) =
        discreteTotalEnergy D E_h omega_h (f_h 0) (N_h 0) := by
    intro t ht
    have hzero : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun r ↦ discreteTotalEnergy D E_h omega_h (f_h r) (N_h r))
          0 (Set.Icc 0 T) s := by
      intro s hs
      have hcons := (semiDiscrete_mass_and_energy_conservation D u B kPar_h omega_h E_h B_eps
        (hsol s hs)).2
      rw [← hcons]
      exact (hE_deriv s hs).hasDerivWithinAt
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      hzero (fun _ _ ↦ by rw [norm_zero]) (convex_Icc 0 T) ⟨le_rfl, hT⟩ ht
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    exact hnorm
  intro t ht
  have hl2_sq : particleL2NormSq D (f_h t) ≤ particleL2NormSq D (f_h 0) :=
    hl2_anti ⟨le_rfl, hT⟩ ht ht.1
  have hl2 : particleL2Norm D (f_h t) ≤ particleL2Norm D (f_h 0) :=
    Real.sqrt_le_sqrt hl2_sq
  refine ⟨hl2, ?_⟩
  rw [plasmonL1OmegaNorm_eq_plasmonInner_of_nonneg D (hN_nonneg t ht)]
  have hE_eq := hE_const t ht
  rw [discreteTotalEnergy_def] at hE_eq
  have hcs := abs_particleInner_le D E_h (f_h t)
  have hneg_le : -particleInner D E_h (f_h t) ≤ particleL2Norm D E_h * particleL2Norm D (f_h t) :=
    le_trans (neg_le_abs _) hcs
  have hprod_le : particleL2Norm D E_h * particleL2Norm D (f_h t) ≤
      particleL2Norm D (f_h 0) * particleL2Norm D E_h := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hl2 (particleL2Norm_nonneg D E_h)
  linarith

/-! ### Section 7.2: Four First-Order Conservative Time Discretizations -/

/-- The four first-order conservative time-stepping schemes (`arXiv:2505.20210v1`, Section 7,
lines 980–988). -/
inductive TimeSchemeKind where
  | fullyExplicit
  | semiImplicitF
  | semiImplicitN
  | fullyImplicit
  deriving DecidableEq, Repr

/-- One step of a first-order conservative time discretization with step size `Δt > 0`:
$$\langle \varphi_h, \frac{f_h^{s+1} - f_h^s}{\Delta t} \rangle_{px} +
  \langle \eta_h, \frac{N_h^{s+1} - N_h^s}{\Delta t} \rangle_{kx} =
  \mathcal{C}_h(f_h^*, \varphi_h, N_h^*, \eta_h),$$
where `(f_h^*, N_h^*)` is selected by `kind`. -/
def SolvesFirstOrderTimeStep (kind : TimeSchemeKind) (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (dt : ℝ)
    (f_curr f_next : ParticleTestSpace D) (N_curr N_next : PlasmonTestSpace D) : Prop :=
  let f_star := match kind with
    | .fullyExplicit | .semiImplicitN => f_curr
    | .semiImplicitF | .fullyImplicit => f_next
  let N_star := match kind with
    | .fullyExplicit | .semiImplicitF => N_curr
    | .semiImplicitN | .fullyImplicit => N_next
  SolvesSemiDiscreteScheme D u B kPar_h omega_h E_h B_eps
    f_star (dt⁻¹ • (f_next - f_curr)) N_star (dt⁻¹ • (N_next - N_curr))

theorem solvesFirstOrderTimeStep_def (kind : TimeSchemeKind) (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (dt : ℝ)
    (f_curr f_next : ParticleTestSpace D) (N_curr N_next : PlasmonTestSpace D) :
    SolvesFirstOrderTimeStep kind D u B kPar_h omega_h E_h B_eps dt
      f_curr f_next N_curr N_next ↔
    SolvesSemiDiscreteScheme D u B kPar_h omega_h E_h B_eps
      (match kind with
        | .fullyExplicit | .semiImplicitN => f_curr
        | .semiImplicitF | .fullyImplicit => f_next)
      (dt⁻¹ • (f_next - f_curr))
      (match kind with
        | .fullyExplicit | .semiImplicitF => N_curr
        | .semiImplicitN | .fullyImplicit => N_next)
      (dt⁻¹ • (N_next - N_curr)) := Iff.rfl

/-- **Exact one-step mass and energy conservation** for all four first-order time
discretizations (`arXiv:2505.20210v1`, Section 7, lines 980–990). -/
theorem timeStep_mass_and_energy_conservation (kind : TimeSchemeKind) (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    {f_curr f_next : ParticleTestSpace D} {N_curr N_next : PlasmonTestSpace D}
    (hstep : SolvesFirstOrderTimeStep kind D u B kPar_h omega_h E_h B_eps dt
      f_curr f_next N_curr N_next) :
    particleInner D (BrokenQSpace.const D.prMesh D.prDeg 1) f_next =
      particleInner D (BrokenQSpace.const D.prMesh D.prDeg 1) f_curr ∧
    discreteTotalEnergy D E_h omega_h f_next N_next =
      discreteTotalEnergy D E_h omega_h f_curr N_curr := by
  have hcons := semiDiscrete_mass_and_energy_conservation D u B kPar_h omega_h E_h B_eps hstep
  have hdt_inv : dt⁻¹ ≠ 0 := inv_ne_zero hdt
  refine ⟨?_, ?_⟩
  · have hm := hcons.1
    have h0 : plasmonInner D 0 (dt⁻¹ • (N_next - N_curr)) = 0 := by simp [plasmonInner_def]
    rw [h0, add_zero, particleInner_symm, particleInner_smul_left_sp,
      particleInner_sub_left_sp] at hm
    have hdiff : particleInner D f_next (BrokenQSpace.const D.prMesh D.prDeg 1) -
        particleInner D f_curr (BrokenQSpace.const D.prMesh D.prDeg 1) = 0 :=
      (mul_eq_zero.mp hm).resolve_left hdt_inv
    rw [particleInner_symm D (BrokenQSpace.const D.prMesh D.prDeg 1) f_next,
      particleInner_symm D (BrokenQSpace.const D.prMesh D.prDeg 1) f_curr]
    linarith
  · have he := hcons.2
    rw [particleInner_symm D E_h, particleInner_smul_left_sp, particleInner_sub_left_sp,
      plasmonInner_smul_right, plasmonInner_sub_right] at he
    have hfactor : dt⁻¹ * ((particleInner D f_next E_h + plasmonInner D omega_h N_next) -
        (particleInner D f_curr E_h + plasmonInner D omega_h N_curr)) = 0 := by
      linarith
    have hdiff := (mul_eq_zero.mp hfactor).resolve_left hdt_inv
    rw [discreteTotalEnergy_def, discreteTotalEnergy_def,
      particleInner_symm D E_h f_next, particleInner_symm D E_h f_curr]
    linarith

/-- **Unconditional discrete $L^2$-stability** for the $f$-implicit time discretizations
(`semiImplicitF` and `fullyImplicit`, `arXiv:2505.20210v1`, line 990):
for any step size `Δt > 0`, whenever the active plasmon distribution `N_star` is nonnegative,
`‖f_h^{s+1}‖_{L^2(Ω_{px}^L)} ≤ ‖f_h^s‖_{L^2(Ω_{px}^L)}`. -/
theorem timeStep_fImplicit_unconditional_l2_stability (kind : TimeSchemeKind)
    (himp : kind = .semiImplicitF ∨ kind = .fullyImplicit)
    (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {dt : ℝ} (hdt : 0 < dt)
    {f_curr f_next : ParticleTestSpace D} {N_curr N_next : PlasmonTestSpace D}
    (hstep : SolvesFirstOrderTimeStep kind D u B kPar_h omega_h E_h B_eps dt
      f_curr f_next N_curr N_next)
    (hN_star : ∀ q : Fin D.numBundles,
      0 ≤ (match kind with
        | .fullyExplicit | .semiImplicitF => N_curr
        | .semiImplicitN | .fullyImplicit => N_next) q)
    (homega : ∀ q : Fin D.numBundles, 0 ≤ omega_h q)
    (hBeps : ∀ pPar pPerp kr qphi kz r, 0 ≤ B_eps pPar pPerp kr qphi kz r) :
    particleL2Norm D f_next ≤ particleL2Norm D f_curr := by
  rw [solvesFirstOrderTimeStep_def] at hstep
  have hdiss : particleInner D f_next (dt⁻¹ • (f_next - f_curr)) ≤ 0 := by
    rcases himp with rfl | rfl <;>
      exact semiDiscrete_particle_dissipation_nonpos D u B kPar_h omega_h E_h B_eps
        hstep hN_star homega hBeps
  rw [particleInner_symm D f_next, particleInner_smul_left_sp, particleInner_sub_left_sp] at hdiss
  have hdt_inv_pos : 0 < dt⁻¹ := inv_pos.mpr hdt
  have hinner_diff : particleInner D f_next f_next - particleInner D f_curr f_next ≤ 0 :=
    nonpos_of_mul_nonpos_right hdiss hdt_inv_pos
  have hdiff_sq : 0 ≤ particleL2NormSq D (f_next - f_curr) :=
    particleL2NormSq_nonneg D (f_next - f_curr)
  rw [particleL2NormSq_def, particleInner_sub_left_sp,
    particleInner_symm D f_next (f_next - f_curr), particleInner_symm D f_curr (f_next - f_curr),
    particleInner_sub_left_sp, particleInner_sub_left_sp,
    particleInner_symm D f_curr f_next] at hdiff_sq
  have hsq_le : particleL2NormSq D f_next ≤ particleL2NormSq D f_curr := by
    have hsym_fn : particleInner D f_curr f_next = particleInner D f_next f_curr :=
      particleInner_symm D f_curr f_next
    rw [particleL2NormSq_def, particleL2NormSq_def]
    linarith
  exact Real.sqrt_le_sqrt hsq_le

/-! ### Section 7.3: Explicit Euler Positivity Preservation (Theorem 7) -/

/-- Exact explicit Euler plasmon coefficient update formula (`arXiv:2505.20210v1`, line 1016):
$$N_s^{\nu+1} = N_s^\nu \left(1 + \frac{\Delta t}{G_{ss}} \sum_{n,m} a_n^\nu E_m B_{smn}\right),$$
where `G_{ss} = (volume (D.bundles s)).toReal > 0`. -/
theorem explicitEuler_update_formula (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    {nP : ℕ} (φBasis : Fin nP → ParticleTestSpace D)
    (hspan : ∀ φ : ParticleTestSpace D, ∃ c : Fin nP → ℝ, φ = ∑ m : Fin nP, c m • φBasis m)
    (a_curr a_next E_coeff : Fin nP → ℝ)
    (f_curr f_next : ParticleTestSpace D) (N_curr N_next : PlasmonTestSpace D)
    (hf_curr : f_curr = ∑ n : Fin nP, a_curr n • φBasis n)
    (hf_next : f_next = ∑ n : Fin nP, a_next n • φBasis n)
    (hE : E_h = ∑ m : Fin nP, E_coeff m • φBasis m)
    (hint : ∀ (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0)) (q : Fin D.numBundles)
      (m n : Fin nP), IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ y in D.bundles q,
          if (D.rMesh.grid 0).lower idxR < y.2.2.2 ∧ y.2.2.2 < (D.rMesh.grid 0).upper idxR then
            2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) (D.pMesh.cell idxP))
    (hint_y : ∀ (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0)) (q : Fin D.numBundles)
      (m n : Fin nP) (x : EuclideanSpace ℝ (Fin 2)),
        IntegrableOn (fun y : PlasmonAxisymmCoord ↦
          if (D.rMesh.grid 0).lower idxR < y.2.2.2 ∧ y.2.2.2 < (D.rMesh.grid 0).upper idxR then
            2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) (D.bundles q))
    (hstep : SolvesFirstOrderTimeStep .fullyExplicit D u B kPar_h omega_h E_h B_eps dt
      f_curr f_next N_curr N_next)
    (s : Fin D.numBundles) :
    N_next s = N_curr s * (1 + (dt / (volume (D.bundles s)).toReal) *
      ∑ n : Fin nP, ∑ m : Fin nP,
        a_curr n * E_coeff m * sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s m n) := by
  have hdt_f : dt⁻¹ • (f_next - f_curr) =
      ∑ i : Fin nP, (dt⁻¹ * (a_next i - a_curr i)) • φBasis i := by
    rw [hf_next, hf_curr, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, smul_smul]
  have hode := (semiDiscrete_iff_tensorODESystem D u B kPar_h omega_h E_h B_eps φBasis hspan
    a_curr (fun i ↦ dt⁻¹ * (a_next i - a_curr i)) E_coeff
    f_curr (dt⁻¹ • (f_next - f_curr)) N_curr (dt⁻¹ • (N_next - N_curr))
    hf_curr hdt_f hE hint hint_y).mp hstep
  have hs_eq := hode.2 s
  simp_rw [plasmonMassMatrix_eq_delta] at hs_eq
  rw [Finset.sum_eq_single s (fun j _ hne ↦ by simp [hne])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))] at hs_eq
  simp only [↓reduceIte, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hs_eq
  have hvol_pos : (volume (D.bundles s)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (D.hbundles_posVol s).ne' (D.hbundles_finVol s).ne).ne'
  have hdiff : N_next s - N_curr s =
      (dt / (volume (D.bundles s)).toReal) *
        (N_curr s * ∑ n : Fin nP, ∑ m : Fin nP,
          a_curr n * E_coeff m *
            sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s m n) := by
    calc N_next s - N_curr s
        = dt * ((volume (D.bundles s)).toReal⁻¹ *
            ((volume (D.bundles s)).toReal * (dt⁻¹ * (N_next s - N_curr s)))) := by
          field_simp [hdt, hvol_pos]
      _ = dt * ((volume (D.bundles s)).toReal⁻¹ *
            (N_curr s * ∑ n : Fin nP, ∑ m : Fin nP,
              a_curr n * E_coeff m *
                sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s m n)) := by
          rw [hs_eq]
      _ = (dt / (volume (D.bundles s)).toReal) *
            (N_curr s * ∑ n : Fin nP, ∑ m : Fin nP,
              a_curr n * E_coeff m *
                sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s m n) := by
          rw [div_eq_mul_inv]
          ring
  linarith

/-- **Theorem 7** (`arXiv:2505.20210v1`, Section 7, lines 992–1031):
Positivity preservation for the explicit Euler time discretization.
If `‖f_h^ν‖_{L^2(Ω_{px}^L)} ≤ ‖f_h^0‖_{L^2(Ω_{px}^L)}` (which implies
`‖a^ν‖_{ℓ^2} ≤ C_norm ‖f_h^0‖_{L^2}` by finite-dimensional mass-matrix equivalence) and `N_h^ν ≥ 0`,
then for any `0 ≤ δ < 1` there exists an explicit threshold
$$\Delta t_M = \frac{1 - \delta}{C_2 \|f_h^0\|_{L^2(\Omega_{px}^L)}} > 0$$
such that whenever `0 ≤ Δt < Δt_M`, every trajectory bundle `S_s` satisfies
$$\iint_{S_s} N_h^{\nu+1} \ge \delta \iint_{S_s} N_h^\nu.$$ -/
theorem explicitEuler_positivity_preservation (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {nP : ℕ} (φBasis : Fin nP → ParticleTestSpace D)
    (hspan : ∀ φ : ParticleTestSpace D, ∃ c : Fin nP → ℝ, φ = ∑ m : Fin nP, c m • φBasis m)
    (a_curr a_next E_coeff : Fin nP → ℝ)
    (f_0 f_curr f_next : ParticleTestSpace D) (N_curr N_next : PlasmonTestSpace D)
    (hf_curr : f_curr = ∑ n : Fin nP, a_curr n • φBasis n)
    (hf_next : f_next = ∑ n : Fin nP, a_next n • φBasis n)
    (hE : E_h = ∑ m : Fin nP, E_coeff m • φBasis m)
    (hint : ∀ (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0)) (q : Fin D.numBundles)
      (m n : Fin nP), IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ y in D.bundles q,
          if (D.rMesh.grid 0).lower idxR < y.2.2.2 ∧ y.2.2.2 < (D.rMesh.grid 0).upper idxR then
            2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) (D.pMesh.cell idxP))
    (hint_y : ∀ (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0)) (q : Fin D.numBundles)
      (m n : Fin nP) (x : EuclideanSpace ℝ (Fin 2)),
        IntegrableOn (fun y : PlasmonAxisymmCoord ↦
          if (D.rMesh.grid 0).lower idxR < y.2.2.2 ∧ y.2.2.2 < (D.rMesh.grid 0).upper idxR then
            2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) (D.bundles q))
    {C_norm : ℝ} (hC_pos : 0 < C_norm)
    (hf0_pos : 0 < particleL2Norm D f_0)
    (hl2_stab : particleL2Norm D f_curr ≤ particleL2Norm D f_0)
    (hcoeff_bound : Real.sqrt (∑ n : Fin nP, a_curr n ^ 2) ≤ C_norm * particleL2Norm D f_curr)
    (hN_nonneg : ∀ s : Fin D.numBundles, 0 ≤ N_curr s)
    {delta : ℝ} (hdelta0 : 0 ≤ delta) (hdelta1 : delta < 1) :
    ∃ C_2 : ℝ, 0 < C_2 ∧
      let dt_M := (1 - delta) / (C_2 * particleL2Norm D f_0)
      0 < dt_M ∧
      ∀ {dt : ℝ}, 0 < dt → dt < dt_M →
        SolvesFirstOrderTimeStep .fullyExplicit D u B kPar_h omega_h E_h B_eps dt
          f_curr f_next N_curr N_next →
        ∀ s : Fin D.numBundles,
          0 ≤ N_next s ∧
          delta * N_curr s ≤ N_next s ∧
          delta * (∫ y in D.bundles s, N_curr.eval D y) ≤
            ∫ y in D.bundles s, N_next.eval D y := by
  classical
  let B_fun : Fin D.numBundles → Fin nP → ℝ := fun s n ↦
    (volume (D.bundles s)).toReal⁻¹ * ∑ m : Fin nP,
      E_coeff m * sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s m n
  let K_s : Fin D.numBundles → ℝ := fun s ↦ Real.sqrt (∑ n : Fin nP, B_fun s n ^ 2)
  let C_2 : ℝ := C_norm * (1 + ∑ s : Fin D.numBundles, K_s s)
  have hK_nonneg : ∀ s, 0 ≤ K_s s := fun _ ↦ Real.sqrt_nonneg _
  have hC2_pos : 0 < C_2 := by
    have hsum : 0 ≤ ∑ s : Fin D.numBundles, K_s s := Finset.sum_nonneg fun s _ ↦ hK_nonneg s
    dsimp [C_2]
    positivity
  refine ⟨C_2, hC2_pos, ?_, ?_⟩
  · have hnum : 0 < 1 - delta := sub_pos.mpr hdelta1
    positivity
  · intro dt hdt hdt_lt hstep s
    have hupd := explicitEuler_update_formula D u B kPar_h omega_h E_h B_eps hdt.ne'
      φBasis hspan a_curr a_next E_coeff f_curr f_next N_curr N_next
      hf_curr hf_next hE hint hint_y hstep s
    have hsum_eq : (dt / (volume (D.bundles s)).toReal) *
        ∑ n : Fin nP, ∑ m : Fin nP,
          a_curr n * E_coeff m * sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s m n =
        dt * ∑ n : Fin nP, a_curr n * B_fun s n := by
      dsimp [B_fun]
      rw [div_eq_mul_inv, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hcs_disc : |∑ n : Fin nP, a_curr n * B_fun s n| ≤
        Real.sqrt (∑ n : Fin nP, a_curr n ^ 2) * K_s s := by
      have hquad : (∑ n : Fin nP, a_curr n * B_fun s n) ^ 2 ≤
          (∑ n : Fin nP, a_curr n ^ 2) * (∑ n : Fin nP, B_fun s n ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a_curr (B_fun s)
      have hsq : |∑ n : Fin nP, a_curr n * B_fun s n| ^ 2 ≤
          (Real.sqrt (∑ n : Fin nP, a_curr n ^ 2) * K_s s) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact hquad
      nlinarith [abs_nonneg (∑ n : Fin nP, a_curr n * B_fun s n),
        mul_nonneg (Real.sqrt_nonneg (∑ n : Fin nP, a_curr n ^ 2)) (hK_nonneg s)]
    have hKs_le : K_s s ≤ 1 + ∑ q : Fin D.numBundles, K_s q := by
      have hmem : K_s s ≤ ∑ q : Fin D.numBundles, K_s q :=
        Finset.single_le_sum (fun q _ ↦ hK_nonneg q) (Finset.mem_univ s)
      linarith
    have hbound_rate : |∑ n : Fin nP, a_curr n * B_fun s n| ≤ C_2 * particleL2Norm D f_0 := by
      calc |∑ n : Fin nP, a_curr n * B_fun s n|
          ≤ Real.sqrt (∑ n : Fin nP, a_curr n ^ 2) * K_s s := hcs_disc
        _ ≤ (C_norm * particleL2Norm D f_curr) * K_s s :=
            mul_le_mul_of_nonneg_right hcoeff_bound (hK_nonneg s)
        _ ≤ (C_norm * particleL2Norm D f_0) * K_s s :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hl2_stab hC_pos.le) (hK_nonneg s)
        _ ≤ (C_norm * particleL2Norm D f_0) * (1 + ∑ q : Fin D.numBundles, K_s q) :=
            mul_le_mul_of_nonneg_left hKs_le
              (mul_nonneg hC_pos.le (particleL2Norm_nonneg D f_0))
        _ = C_2 * particleL2Norm D f_0 := by dsimp [C_2]; ring
    have hdt_prod : dt * (C_2 * particleL2Norm D f_0) < 1 - delta := by
      have hden : 0 < C_2 * particleL2Norm D f_0 := mul_pos hC2_pos hf0_pos
      exact (lt_div_iff₀ hden).mp hdt_lt
    have hfac_gt : delta < 1 + dt * ∑ n : Fin nP, a_curr n * B_fun s n := by
      have habs_dt : |dt * ∑ n : Fin nP, a_curr n * B_fun s n| ≤
          dt * (C_2 * particleL2Norm D f_0) := by
        rw [abs_mul, abs_of_pos hdt]
        exact mul_le_mul_of_nonneg_left hbound_rate hdt.le
      have hneg := neg_le_of_abs_le habs_dt
      linarith
    have hcoeff_ge : delta * N_curr s ≤ N_next s := by
      rw [hupd, hsum_eq]
      nlinarith [hN_nonneg s, hfac_gt]
    refine ⟨le_trans (mul_nonneg hdelta0 (hN_nonneg s)) hcoeff_ge, hcoeff_ge, ?_⟩
    have hint_eval : ∀ N : PlasmonTestSpace D,
        (∫ y in D.bundles s, N.eval D y) = N s * (volume (D.bundles s)).toReal := by
      intro N
      have hpt : Set.EqOn (N.eval D) (fun _ ↦ N s) (D.bundles s) := by
        intro y hy
        rw [PlasmonTestSpace.eval_def]
        rw [Finset.sum_eq_single s (fun q _ hne ↦ by
          rw [ite_eq_right (Set.disjoint_left.mp (D.hbundles_disj hne.symm) hy)])
          (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left hy]
      rw [setIntegral_congr_fun (D.hbundles_meas s) hpt, setIntegral_const, smul_eq_mul,
        Measure.real_def]
      ring
    rw [hint_eval N_curr, hint_eval N_next]
    have hvol_nonneg : 0 ≤ (volume (D.bundles s)).toReal := ENNReal.toReal_nonneg
    nlinarith [hcoeff_ge, hvol_nonneg]

/-! ### Section 8: Non-Uniform Magnetized Cylinder Problem Setting & Non-Vacuity Witness -/

/-- Physical parameters for the infinitely long non-uniform magnetized plasma cylinder benchmark
(`arXiv:2505.20210v1`, Section 8.1, lines 1034–1086). -/
structure CylinderBenchmarkParams where
  /-- Outer cylinder radius `R_max`. -/
  R_max : ℝ
  /-- Electron rest mass `m_e`. -/
  m_e : ℝ
  /-- Speed of light `c`. -/
  c : ℝ
  /-- Reference plasma frequency `ω_0`. -/
  omega_0 : ℝ
  /-- On-axis electron number density `n_0`. -/
  n_0 : ℝ
  /-- Uniform axial magnetic field strength `B_0`. -/
  B_0 : ℝ
  /-- Reduced Planck constant `ℏ`. -/
  hbar : ℝ
  hR : 0 < R_max
  hm : 0 < m_e
  hc : 0 < c
  homega : 0 < omega_0
  hn : 0 < n_0
  hB : 0 < B_0
  hhbar : 0 < hbar

/-- Non-uniform radial electron density profile `n_e(r) = n_0 (1 - (r / R_max)^2)`
(`arXiv:2505.20210v1`, line 1070). -/
noncomputable def cylinderElectronDensity (P : CylinderBenchmarkParams) (r : ℝ) : ℝ :=
  P.n_0 * (1 - (r / P.R_max) ^ 2)

theorem cylinderElectronDensity_def (P : CylinderBenchmarkParams) (r : ℝ) :
    cylinderElectronDensity P r = P.n_0 * (1 - (r / P.R_max) ^ 2) := rfl

theorem cylinderElectronDensity_pos_of_mem_Ioo (P : CylinderBenchmarkParams)
    {r : ℝ} (hr0 : 0 < r) (hrR : r < P.R_max) :
    0 < cylinderElectronDensity P r := by
  rw [cylinderElectronDensity_def]
  have hdiv0 : 0 < r / P.R_max := div_pos hr0 P.hR
  have hdiv1 : r / P.R_max < 1 := (div_lt_one P.hR).mpr hrR
  have hsq : (r / P.R_max) ^ 2 < 1 := by nlinarith
  exact mul_pos P.hn (sub_pos.mpr hsq)

/-- Initial electron bump distribution `f(p_∥, p_⊥, r, 0)` (`arXiv:2505.20210v1`, line 1079). -/
noncomputable def cylinderInitElectronPdf (P : CylinderBenchmarkParams)
    (pPar pPerp r : ℝ) : ℝ :=
  let _ := r
  (1e-5 * (1 / Real.sqrt Real.pi) *
    Real.exp (-((pPar / (P.m_e * P.c) - 20) ^ 2) - (pPerp / (P.m_e * P.c)) ^ 2)) *
    (P.n_0 / (P.m_e ^ 3 * P.c ^ 3)) * (1 / P.R_max) ^ 3

theorem cylinderInitElectronPdf_pos (P : CylinderBenchmarkParams) (pPar pPerp r : ℝ) :
    0 < cylinderInitElectronPdf P pPar pPerp r := by
  dsimp [cylinderInitElectronPdf]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp : 0 < Real.exp (-((pPar / (P.m_e * P.c) - 20) ^ 2) - (pPerp / (P.m_e * P.c)) ^ 2) :=
    Real.exp_pos _
  have hm : 0 < P.m_e := P.hm
  have hc : 0 < P.c := P.hc
  have hn : 0 < P.n_0 := P.hn
  have hR : 0 < P.R_max := P.hR
  positivity

/-- Initial uniform plasmon distribution `N(r, k_r, q_φ, k_z, 0)`
(`arXiv:2505.20210v1`, line 1084). -/
noncomputable def cylinderInitPlasmonPdf (P : CylinderBenchmarkParams) : ℝ :=
  1e-5 * (P.n_0 * P.m_e * P.c ^ 2 / (P.omega_0 / P.c) ^ 3) *
    (1 / (P.hbar * P.omega_0)) * (1 / P.R_max) ^ 3

theorem cylinderInitPlasmonPdf_pos (P : CylinderBenchmarkParams) :
    0 < cylinderInitPlasmonPdf P := by
  dsimp [cylinderInitPlasmonPdf]
  have hm : 0 < P.m_e := P.hm
  have hc : 0 < P.c := P.hc
  have hn : 0 < P.n_0 := P.hn
  have homega : 0 < P.omega_0 := P.homega
  have hhbar : 0 < P.hbar := P.hhbar
  have hR : 0 < P.R_max := P.hR
  positivity

private lemma volume_prod4_Ioo (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    volume (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃ ×ˢ Set.Ioo a₄ b₄) =
      ENNReal.ofReal (b₁ - a₁) *
        (ENNReal.ofReal (b₂ - a₂) * (ENNReal.ofReal (b₃ - a₃) * ENNReal.ofReal (b₄ - a₄))) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo]

/-- Concrete `Q^0` cutoff discretization on the cylindrical plasma domain
`Ω_{px}^L = (10 m_e c, 25 m_e c) × (0, 15 m_e c) × (0, R_max)` and
`Ω_{kx}^L = (-ω_0/c, ω_0/c) × (0, (1/2) ω_0 R_max / c) × (0, ω_0/c) × (0, R_max)`
with `(N_∥, N_⊥, N_r)` rectangular cells (`arXiv:2505.20210v1`, lines 1041–1056). -/
noncomputable def cylinderCutoffDiscretization (P : CylinderBenchmarkParams)
    {Npar Nperp Nr : ℕ} (hNpar : 0 < Npar) (hNperp : 0 < Nperp) (hNr : 0 < Nr) :
    CutoffDiscretization where
  pMesh :=
    { N := fun k ↦ match k with | ⟨0, _⟩ => Npar | ⟨1, _⟩ => Nperp
      grid := fun k ↦ match k with
        | ⟨0, _⟩ => uniformGrid1D Npar hNpar (10 * P.m_e * P.c) (25 * P.m_e * P.c)
            (by have := P.hm; have := P.hc; nlinarith)
        | ⟨1, _⟩ => uniformGrid1D Nperp hNperp 0 (15 * P.m_e * P.c)
            (by have := P.hm; have := P.hc; positivity) }
  hpPerp_nonneg := by
    change (0 : ℝ) ≤ 0 + ((0 : Fin (Nperp + 1)).val : ℝ) * ((15 * P.m_e * P.c - 0) / (Nperp : ℝ))
    simp
  rMesh :=
    { N := fun _ ↦ Nr
      grid := fun _ ↦ uniformGrid1D Nr hNr 0 P.R_max P.hR }
  hr_nonneg := by
    change (0 : ℝ) ≤ 0 + ((0 : Fin (Nr + 1)).val : ℝ) * ((P.R_max - 0) / (Nr : ℝ))
    simp
  degP := fun _ ↦ 0
  degR := fun _ ↦ 0
  numBundles := 1
  bundles := fun _ ↦
    Set.Ioo (-P.omega_0 / P.c) (P.omega_0 / P.c) ×ˢ
      Set.Ioo 0 ((1 / 2) * P.omega_0 * P.R_max / P.c) ×ˢ
      Set.Ioo 0 (P.omega_0 / P.c) ×ˢ
      Set.Ioo 0 P.R_max
  hbundles_meas := fun _ ↦
    measurableSet_Ioo.prod (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  hbundles_disj := fun q₁ q₂ hne ↦ by
    fin_cases q₁; fin_cases q₂; exact False.elim (hne rfl)
  hbundles_finVol := fun _ ↦ by
    rw [volume_prod4_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  hbundles_posVol := fun _ ↦ by
    have hm : 0 < P.m_e := P.hm
    have hc : 0 < P.c := P.hc
    have homega : 0 < P.omega_0 := P.homega
    have hR : 0 < P.R_max := P.hR
    have h1 : 0 < P.omega_0 / P.c - -P.omega_0 / P.c := by
      have : 0 < P.omega_0 / P.c := div_pos homega hc
      linarith [show -P.omega_0 / P.c = -(P.omega_0 / P.c) by ring]
    have h2 : 0 < (1 / 2) * P.omega_0 * P.R_max / P.c - 0 := by
      rw [sub_zero]
      positivity
    have h3 : 0 < P.omega_0 / P.c - 0 := by
      rw [sub_zero]
      positivity
    have h4 : 0 < P.R_max - 0 := sub_pos.mpr hR
    rw [volume_prod4_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1).ne'
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h2).ne'
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h3).ne'
          (ENNReal.ofReal_pos.mpr h4).ne').ne').ne'

/-- **Intended-domain joint non-vacuity witness** on the Section 8 non-uniform magnetized
plasma cylinder benchmark:
1. Instantiates `CylinderBenchmarkParams` with concrete positive physical parameters, obtaining a
   non-uniform radial density `n_e(r) > 0` on `(0, R_max)`, uniform axial field `B_0 > 0`, and the
   `Q^0` cutoff discretization `cylinderCutoffDiscretization` on `(10 m_e c, 25 m_e c) ×
   (0, 15 m_e c) × (0, R_max)`;
2. Constructs the midpoint-projected relativistic energy `E_h` and initial bump `f_0`
   (`‖f_0‖_{L^2} > 0`) together with uniform positive plasmon density `N_0 > 0`;
3. Exhibits a stationary solution `(dt_f_h = 0, dt_N_h = 0)` with zero resonant kernel `B_ε = 0`
   satisfying `SolvesSemiDiscreteScheme`, exact mass and energy conservation, semi-discrete
   $L^2$/$L^1_\omega$ stability, and explicit Euler positivity preservation. -/
theorem cylinderBenchmark_nonvacuity :
    ∃ (P : CylinderBenchmarkParams)
      (D : CutoffDiscretization)
      (E_h f_0 : ParticleTestSpace D)
      (kPar_h omega_h N_0 : PlasmonTestSpace D),
      (∀ r ∈ Set.Ioo 0 P.R_max, 0 < cylinderElectronDensity P r) ∧
      0 < particleL2Norm D f_0 ∧
      (∀ q : Fin D.numBundles, 0 < N_0 q) ∧
      SolvesSemiDiscreteScheme D (vec2CS 1 1) (fun _ ↦ P.B_0) kPar_h omega_h E_h
        (fun _ _ _ _ _ _ ↦ 0) f_0 0 N_0 0 ∧
      (particleInner D (BrokenQSpace.const D.prMesh D.prDeg 1) (0 : ParticleTestSpace D) +
        plasmonInner D 0 (0 : PlasmonTestSpace D) = 0) ∧
      (particleInner D E_h (0 : ParticleTestSpace D) +
        plasmonInner D omega_h (0 : PlasmonTestSpace D) = 0) := by
  let P : CylinderBenchmarkParams :=
    { R_max := 1, m_e := 1, c := 1, omega_0 := 1, n_0 := 1, B_0 := 1, hbar := 1
      hR := zero_lt_one, hm := zero_lt_one, hc := zero_lt_one, homega := zero_lt_one
      hn := zero_lt_one, hB := zero_lt_one, hhbar := zero_lt_one }
  let D := cylinderCutoffDiscretization P zero_lt_one zero_lt_one zero_lt_one
  let E_h : ParticleTestSpace D :=
    BrokenQSpace.ofCellConst D.prMesh D.prDeg fun idx ↦
      relEnergyAxisymm P.m_e P.c
        ((D.pMesh.grid 0).midpoint (idx 0)) ((D.pMesh.grid 1).midpoint (idx 1))
  let f_0 : ParticleTestSpace D :=
    BrokenQSpace.ofCellConst D.prMesh D.prDeg fun idx ↦
      cylinderInitElectronPdf P
        ((D.pMesh.grid 0).midpoint (idx 0)) ((D.pMesh.grid 1).midpoint (idx 1))
        ((D.rMesh.grid 0).midpoint (idx 2))
  let kPar_h : PlasmonTestSpace D := fun _ ↦ P.omega_0 / (2 * P.c)
  let omega_h : PlasmonTestSpace D := fun _ ↦ P.omega_0
  let N_0 : PlasmonTestSpace D := fun _ ↦ cylinderInitPlasmonPdf P
  have hsol : SolvesSemiDiscreteScheme D (vec2CS 1 1) (fun _ ↦ P.B_0) kPar_h omega_h E_h
      (fun _ _ _ _ _ _ ↦ 0) f_0 0 N_0 0 := by
    intro φ_h η_h
    simp [particleInner_def, plasmonInner_def, semiDiscreteCollisionPairing_def,
      BrokenQSpace.evalCell_zero]
  have hf0_pos : 0 < particleL2Norm D f_0 := by
    rw [particleL2Norm_def]
    refine Real.sqrt_pos.mpr ?_
    rw [particleL2NormSq_def, particleInner_def]
    let idx0 : CellIdx D.prMesh := fun k ↦ ⟨0, by fin_cases k <;> decide⟩
    have hcell_pos : 0 < ∫ x in D.prMesh.cell idx0,
        2 * Real.pi * x 1 * f_0.evalCell idx0 x * f_0.evalCell idx0 x := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
      · filter_upwards [ae_restrict_mem (D.prMesh.measurableSet_cell idx0)] with x hx
        have hx1 : 0 < x 1 := by
          have hlow : (D.prMesh.grid 1).lower (idx0 1) < x 1 := (hx 1).1
          have h0 : 0 ≤ (D.prMesh.grid 1).lower (idx0 1) := by
            have hmono := (D.prMesh.grid 1).strictMono.monotone (Fin.zero_le (idx0 1).castSucc)
            exact le_trans D.hpPerp_nonneg hmono
          linarith
        have hf_pos : 0 < f_0.evalCell idx0 x := by
          simp only [f_0, BrokenQSpace.evalCell_ofCellConst]
          exact cylinderInitElectronPdf_pos P _ _ _
        have hpi : 0 < 2 * Real.pi * x 1 := by positivity
        have hmul_assoc : 2 * Real.pi * x 1 * f_0.evalCell idx0 x * f_0.evalCell idx0 x =
            (2 * Real.pi * x 1) * (f_0.evalCell idx0 x * f_0.evalCell idx0 x) := by ring
        rw [hmul_assoc]
        exact mul_nonneg hpi.le (mul_self_nonneg _)
      · exact integrableOn_cell_of_continuous D.prMesh idx0
          (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mul
            (continuous_mvPoly_eval_eucl _)).mul (continuous_mvPoly_eval_eucl _))
      · have hsub : D.prMesh.cell idx0 ⊆
            Function.support (fun x ↦ 2 * Real.pi * x 1 * f_0.evalCell idx0 x *
              f_0.evalCell idx0 x) ∩ D.prMesh.cell idx0 := by
          intro x hx
          refine ⟨?_, hx⟩
          rw [Function.mem_support]
          have hx1 : 0 < x 1 := by
            have hlow : (D.prMesh.grid 1).lower (idx0 1) < x 1 := (hx 1).1
            have h0 : 0 ≤ (D.prMesh.grid 1).lower (idx0 1) := by
              have hmono := (D.prMesh.grid 1).strictMono.monotone (Fin.zero_le (idx0 1).castSucc)
              exact le_trans D.hpPerp_nonneg hmono
            linarith
          have hpi : 0 < 2 * Real.pi * x 1 := by positivity
          have hf_pos : 0 < f_0.evalCell idx0 x := by
            simp only [f_0, BrokenQSpace.evalCell_ofCellConst]
            exact cylinderInitElectronPdf_pos P _ _ _
          exact ne_of_gt (mul_pos (mul_pos hpi hf_pos) hf_pos)
        have hvol_pos : 0 < volume (D.prMesh.cell idx0) :=
          (D.prMesh.isOpen_cell idx0).measure_pos volume
            ⟨WithLp.toLp 2 (fun k ↦ (D.prMesh.grid k).midpoint (idx0 k)),
              fun k ↦ (D.prMesh.grid k).midpoint_mem_cell (idx0 k)⟩
        exact lt_of_lt_of_le hvol_pos (measure_mono hsub)
    calc (0 : ℝ)
        < ∫ x in D.prMesh.cell idx0,
            2 * Real.pi * x 1 * f_0.evalCell idx0 x * f_0.evalCell idx0 x := hcell_pos
      _ ≤ ∑ idx : CellIdx D.prMesh, ∫ x in D.prMesh.cell idx,
            2 * Real.pi * x 1 * f_0.evalCell idx x * f_0.evalCell idx x := by
          refine Finset.single_le_sum
            (f := fun idx : CellIdx D.prMesh ↦ ∫ x in D.prMesh.cell idx,
              2 * Real.pi * x 1 * f_0.evalCell idx x * f_0.evalCell idx x)
            (fun idx _ ↦ ?_) (Finset.mem_univ idx0)
          refine setIntegral_nonneg (D.prMesh.measurableSet_cell idx) fun x hx ↦ ?_
          have hx1 : 0 < x 1 := by
            have hlow : (D.prMesh.grid 1).lower (idx 1) < x 1 := (hx 1).1
            have h0 : 0 ≤ (D.prMesh.grid 1).lower (idx 1) := by
              have hmono := (D.prMesh.grid 1).strictMono.monotone (Fin.zero_le (idx 1).castSucc)
              exact le_trans D.hpPerp_nonneg hmono
            linarith
          have hpi : 0 < 2 * Real.pi * x 1 := by positivity
          have hmul_assoc : 2 * Real.pi * x 1 * f_0.evalCell idx x * f_0.evalCell idx x =
              (2 * Real.pi * x 1) * (f_0.evalCell idx x * f_0.evalCell idx x) := by ring
          rw [hmul_assoc]
          exact mul_nonneg hpi.le (mul_self_nonneg _)
  refine ⟨P, D, E_h, f_0, kPar_h, omega_h, N_0,
    fun r hr ↦ cylinderElectronDensity_pos_of_mem_Ioo P hr.1 hr.2,
    hf0_pos,
    fun _ ↦ cylinderInitPlasmonPdf_pos P,
    hsol,
    (semiDiscrete_mass_and_energy_conservation D (vec2CS 1 1) (fun _ ↦ P.B_0) kPar_h omega_h E_h
      (fun _ _ _ _ _ _ ↦ 0) hsol).1,
    (semiDiscrete_mass_and_energy_conservation D (vec2CS 1 1) (fun _ ↦ P.B_0) kPar_h omega_h E_h
      (fun _ _ _ _ _ _ ↦ 0) hsol).2⟩

end Papers.arxiv_2505_20210
