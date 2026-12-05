module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namu Kroupa, Gábor Csányi, Will Handley,
   "Resonances in reflective Hamiltonian Monte Carlo", arXiv:2504.12374 (v1),
   https://arxiv.org/abs/2504.12374v1, DOI: https://doi.org/10.1103/PhysRevE.111.045308. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.SinkhornDivergence

/-!
# Core Definitions for Galilean Monte Carlo and Resonances

This module defines the core phase-space states, reflection operators, Galilean Monte Carlo
(GMC) transition step, $L$-step trajectory and involutive flow map, kinetic energies,
unit-ball and unit-cube geometries with exterior normal vector fields, trajectory-wise
acceptance rates, the coordinate-wise $\ell_1$ optimal transport ground cost, and spherical
oscillation frequencies.

## Main declarations

* `PhaseState`: Phase space $\mathbb{R}^n \times \mathbb{R}^n$ of position-momentum pairs.
* `momentumFlip`: Momentum reversal map
  $(\mathbf{q}, \mathbf{p}) \mapsto (\mathbf{q}, -\mathbf{p})$.
* `reflectMomentum`: Specular reflection
  $\mathbf{p} - 2 \langle \mathbf{p}, \hat{\mathbf{n}} \rangle \hat{\mathbf{n}}$.
* `gmcStep`, `gmcTrajectory`, `gmcFlow`: Single GMC step, $L$-step trajectory, and involutive
  flow.
* `effectiveMomentum`: Effective step displacement $\mathbf{q}(t+1) - \mathbf{q}(t)$.
* `kineticEnergy`, `generalizedKineticEnergy`, `generalizedReflection`: Euclidean and
  position-dependent kinetic energies and reflections.
* `unitBallDomain`, `sphereNormalField`, `unitCubeDomain`, `cubeNormalField`: Unit ball and
  unit cube domains with inward unit normal fields.
* `stepAcceptanceFrac`, `trajectoryAcceptanceRate`: Trajectory-wise acceptance metric.
* `l1Cost`: Coordinate-wise $\ell_1$ ground cost $c(\mathbf{x}, \mathbf{y}) =
  \sum_{i=1}^n |x_i - y_i|$ used with `TauCeti.sinkhornDivergence`.
* `diagFrequency`, `supersonicFrequency`: Diagonal and supersonic oscillation frequencies in
  the sphere.

## Source correspondence

* `arXiv:2504.12374v1` (`gmc_problems.tex`): Sections `sec:gmc`,
  `sec:sinkhorn-divergences`, `sec:dynamics-in-unit-sphere`,
  `sec:dynamics-sphere-frequency-spectrum`, `sec:dynamics-in-cube`, `sec:discussion`, and
  Supplemental Material (`si/si.pdf`, Eqs. (1)–(18)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_12374

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- Phase space $\mathbb{R}^n \times \mathbb{R}^n$ consisting of position and momentum vectors. -/
abbrev PhaseState (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- Momentum reversal operator $R(\mathbf{q}, \mathbf{p}) = (\mathbf{q}, -\mathbf{p})$. -/
def momentumFlip {n : ℕ} (z : PhaseState n) : PhaseState n :=
  (z.1, -z.2)

@[simp]
theorem momentumFlip_apply {n : ℕ} (q p : EuclideanSpace ℝ (Fin n)) :
    momentumFlip (q, p) = (q, -p) :=
  rfl

/-- Specular reflection of a momentum vector $\mathbf{p}$ across the hyperplane orthogonal to
$\hat{\mathbf{n}}$:
$\mathbf{p} - 2\langle \mathbf{p}, \hat{\mathbf{n}}\rangle \hat{\mathbf{n}}$. -/
def reflectMomentum {n : ℕ} (nHat p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  p - ((2 : ℝ) * inner ℝ p nHat) • nHat

theorem reflectMomentum_def {n : ℕ} (nHat p : EuclideanSpace ℝ (Fin n)) :
    reflectMomentum nHat p = p - ((2 : ℝ) * inner ℝ p nHat) • nHat :=
  rfl

/-- Single step of the Galilean Monte Carlo (GMC) Markov chain in a domain $\mathcal{U}$ with
normal vector field $\hat{\mathbf{n}}$, step size $\tau$, and mass $m$:
1. Forward branch if $\mathbf{q}_1 = \mathbf{q} + \frac{\tau}{m}\mathbf{p} \in \mathcal{U}$;
2. Reflection branch if $\mathbf{q}_2 = \mathbf{q}_1 + \frac{\tau}{m}\mathbf{p}_1 \in \mathcal{U}$
   where $\mathbf{p}_1$ reflects $\mathbf{p}$ across $\hat{\mathbf{n}}(\mathbf{q}_1)^\perp$;
3. Rejection branch returning $(\mathbf{q}, -\mathbf{p})$ otherwise. -/
def gmcStep {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (z : PhaseState n) : PhaseState n := by
  classical
  let q₁ := z.1 + (τ / m) • z.2
  exact if q₁ ∈ U then (q₁, z.2)
  else
    let p₁ := reflectMomentum (nHat q₁) z.2
    let q₂ := q₁ + (τ / m) • p₁
    if q₂ ∈ U then (q₂, p₁) else (z.1, -z.2)

theorem gmcStep_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (q p : EuclideanSpace ℝ (Fin n)) :
    gmcStep U nHat τ m (q, p) = by
      classical
      let q₁ := q + (τ / m) • p
      exact if q₁ ∈ U then (q₁, p)
      else
        let p₁ := reflectMomentum (nHat q₁) p
        let q₂ := q₁ + (τ / m) • p₁
        if q₂ ∈ U then (q₂, p₁) else (q, -p) := by
  simp [gmcStep]

/-- Deterministic GMC trajectory of $L$ steps, $\varphi^{\circ L}$. -/
def gmcTrajectory {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (L : ℕ) (z : PhaseState n) : PhaseState n :=
  (gmcStep U nHat τ m)^[L] z

@[simp]
theorem gmcTrajectory_zero {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (z : PhaseState n) :
    gmcTrajectory U nHat τ m 0 z = z :=
  rfl

@[simp]
theorem gmcTrajectory_succ {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (L : ℕ) (z : PhaseState n) :
    gmcTrajectory U nHat τ m (L + 1) z =
      gmcStep U nHat τ m (gmcTrajectory U nHat τ m L z) :=
  Function.iterate_succ_apply' (gmcStep U nHat τ m) L z

/-- Involutive GMC flow map $\Phi_L = R \circ \varphi^{\circ L}$ composed of $L$ GMC steps
followed by momentum reversal. -/
def gmcFlow {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (L : ℕ) (z : PhaseState n) : PhaseState n :=
  momentumFlip (gmcTrajectory U nHat τ m L z)

theorem gmcFlow_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (L : ℕ) (z : PhaseState n) :
    gmcFlow U nHat τ m L z = momentumFlip (gmcTrajectory U nHat τ m L z) :=
  rfl

/-- Effective single-step displacement
$\mathbf{p}_{\mathrm{eff}} = \mathbf{q}(t+1) - \mathbf{q}(t)$. -/
def effectiveMomentum {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (z : PhaseState n) : EuclideanSpace ℝ (Fin n) :=
  (gmcStep U nHat τ m z).1 - z.1

theorem effectiveMomentum_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (z : PhaseState n) :
    effectiveMomentum U nHat τ m z = (gmcStep U nHat τ m z).1 - z.1 :=
  rfl

/-- Standard Euclidean kinetic energy $K(\mathbf{p}) = \frac{1}{2}\|\mathbf{p}\|^2$. -/
def kineticEnergy {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖p‖ ^ 2

theorem kineticEnergy_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    kineticEnergy p = (1 / 2 : ℝ) * ‖p‖ ^ 2 :=
  rfl

/-- Generalised kinetic energy
$K(\mathbf{q}, \mathbf{p}) = \kappa_1(\mathbf{p}^\top M(\mathbf{q})^{-1}\mathbf{p})
+ \kappa_2(\mathbf{q})$ from Supplemental Material Eq. (14). -/
def generalizedKineticEnergy {n : ℕ} (κ₁ κ₂ : ℝ → ℝ)
    (MInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (q p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  κ₁ (inner ℝ p (MInv q p)) + κ₂ (V q)

/-- Generalised momentum reflection with respect to a metric inverse $M(\mathbf{q})^{-1}$:
$\mathbf{p} - 2 \frac{\mathbf{p}^\top M(\mathbf{q})^{-1}\mathbf{n}}
{\mathbf{n}^\top M(\mathbf{q})^{-1}\mathbf{n}} \mathbf{n}$
from Supplemental Material Eq. (14). -/
def generalizedReflection {n : ℕ}
    (MInv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (nVec p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  p - ((2 : ℝ) * inner ℝ p (MInv nVec) / inner ℝ nVec (MInv nVec)) • nVec

/-- Closed unit ball $\overline{B}(\mathbf{0}, 1) =
\{\mathbf{q} \in \mathbb{R}^n \mid \|\mathbf{q}\| \le 1\}$. -/
def unitBallDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 1

@[simp]
theorem mem_unitBallDomain_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n)} :
    q ∈ unitBallDomain n ↔ ‖q‖ ≤ 1 := by
  simp [unitBallDomain, dist_zero_right]

/-- Inward radial unit vector field $\hat{\mathbf{n}}(\mathbf{q}) = -\mathbf{q}/\|\mathbf{q}\|$
for $\mathbf{q} \ne \mathbf{0}$ (and $-\mathbf{e}_0$ at $\mathbf{0}$ when $n > 0$). -/
def sphereNormalField {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hq : q = 0 then
    if hn : 0 < n then -EuclideanSpace.single ⟨0, hn⟩ 1 else 0
  else
    -(‖q‖⁻¹) • q

theorem sphereNormalField_of_ne_zero {n : ℕ} {q : EuclideanSpace ℝ (Fin n)} (hq : q ≠ 0) :
    sphereNormalField q = -(‖q‖⁻¹) • q := by
  simp [sphereNormalField, hq]

/-- Closed unit hypercube
$[-1, 1]^n = \{\mathbf{q} \in \mathbb{R}^n \mid \forall i, |q_i| \le 1\}$. -/
def unitCubeDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {q | ∀ i, |q i| ≤ 1}

@[simp]
theorem mem_unitCubeDomain_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n)} :
    q ∈ unitCubeDomain n ↔ ∀ i, |q i| ≤ 1 :=
  Iff.rfl

/-- Inward unit normal field for the unit cube $[-1, 1]^n$, selecting a coordinate $j$ maximising
$|q_i|$ and pointing along $-\mathrm{sgn}(q_j)\mathbf{e}_j$. -/
def cubeNormalField {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hn : 0 < n then
    let j := (Finset.univ.exists_max_image (fun i : Fin n ↦ |q i|)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩).choose
    let s : ℝ := if 0 ≤ q j then -1 else 1
    EuclideanSpace.single j s
  else 0

/-- Per-step acceptance fraction for the trajectory-wise acceptance rate: $1$ on a forward step,
$1/2$ on a reflection step, and $1/3$ on a rejection step. -/
def stepAcceptanceFrac {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (z : PhaseState n) : ℝ := by
  classical
  let q₁ := z.1 + (τ / m) • z.2
  exact if q₁ ∈ U then 1
  else
    let p₁ := reflectMomentum (nHat q₁) z.2
    let q₂ := q₁ + (τ / m) • p₁
    if q₂ ∈ U then (1 / 2 : ℝ) else (1 / 3 : ℝ)

/-- Trajectory-wise acceptance rate averaged over $L$ steps of a GMC trajectory. -/
def trajectoryAcceptanceRate {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (L : ℕ) (z : PhaseState n) : ℝ :=
  (∑ t ∈ Finset.range L, stepAcceptanceFrac U nHat τ m (gmcTrajectory U nHat τ m t z)) / (L : ℝ)

/-- Coordinate-wise $\ell_1$ ground cost
$c(\mathbf{x}, \mathbf{y}) = \sum_{i=1}^n |x_i - y_i|$ used with `TauCeti.sinkhornDivergence`
(`gmc_problems.tex` Section II.B). -/
def l1Cost (n : ℕ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ i : Fin n, |z.1 i - z.2 i|)

theorem l1Cost_def (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    l1Cost n (x, y) = ENNReal.ofReal (∑ i : Fin n, |x i - y i|) :=
  rfl

/-- Diagonal oscillation frequency $f_{\mathrm{diag}}(\sigma_p, n, R) = \frac{\sigma_p\sqrt{n}}{2R}$
of a wavefront reflecting radially through a sphere of radius $R$. -/
def diagFrequency (σp : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  σp * Real.sqrt n / ((2 : ℝ) * R)

theorem diagFrequency_def (σp : ℝ) (n : ℕ) (R : ℝ) :
    diagFrequency σp n R = σp * Real.sqrt n / ((2 : ℝ) * R) :=
  rfl

/-- Supersonic oscillation frequency
$f_{\mathrm{super}}(\sigma_p, n, R) = \frac{1}{\pi}\left(\tan^{-1}\frac{\sigma_p\sqrt{n}}{R}
+ \cos^{-1}\frac{1}{\sqrt{1 + \sigma_p^2 n / R^2}}\right)$ along boundary-hugging trajectories. -/
def supersonicFrequency (σp : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  (1 / Real.pi) *
    (Real.arctan (σp * Real.sqrt n / R) +
      Real.arccos (1 / Real.sqrt (1 + σp ^ 2 * (n : ℝ) / R ^ 2)))

theorem supersonicFrequency_def (σp : ℝ) (n : ℕ) (R : ℝ) :
    supersonicFrequency σp n R =
      (1 / Real.pi) *
        (Real.arctan (σp * Real.sqrt n / R) +
          Real.arccos (1 / Real.sqrt (1 + σp ^ 2 * (n : ℝ) / R ^ 2))) :=
  rfl

end

end Papers.arxiv_2504_12374
