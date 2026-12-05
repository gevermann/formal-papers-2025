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

public import Papers.arxiv_2504_12374.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Stationarity, Reversibility, and Acceptance Bounds for Galilean Monte Carlo

This module establishes the fundamental dynamical and measure-theoretic invariants of Galilean
Monte Carlo (GMC), including reflection involutivity and norm preservation, generalised kinetic
energy invariance, step-size and mass scaling to unit parameters $(\tau, m) = (1, 1)$, domain and
kinetic energy invariance along $L$-step trajectories, effective momentum norms on each branch,
time-reversibility (involutivity) of the flow map $\Phi_L = R \circ \varphi^{\circ L}$, volume
preservation on $\mathcal{U} \times \mathbb{R}^n$, detailed balance and stationarity of the
target distribution $\pi(\mathbf{q}, \mathbf{p}) = N^{-1}\mathbf{1}_{\mathcal{U}}(\mathbf{q})
\exp(-K(\mathbf{p}))$, and the $[1/3, 1]$ trajectory-wise acceptance rate bounds, all proved
under standard Lean axioms.

## Main declarations

* `reflectMomentum_neg`, `reflectMomentum_involutive`, `reflectMomentum_norm`,
  `reflectMomentum_inner`: Algebraic and isometric properties of specular momentum reflection.
* `generalizedReflection_invariance`: Invariance of position-dependent kinetic energy under
  metric-adapted reflection.
* `gmcStep_scale`, `gmcStep_mem_domain`, `gmcTrajectory_mem_domain`, `gmcStep_kineticEnergy`,
  `gmcTrajectory_kineticEnergy`: Parameter scaling, domain confinement, and kinetic energy
  conservation.
* `effectiveMomentum_norm_forward`, `effectiveMomentum_norm_reflect`, `effectiveMomentum_reject`:
  Effective step displacement formulas across the forward, reflection, and rejection branches.
* `momentumFlip_involutive`, `gmcFlow_one_involutive`, `gmcFlow_involutive`: Time-reversibility
  of single-step and $L$-step GMC flows.
* `targetDensity`, `reflectiveKernel`, `reflectiveKernel_reversible`,
  `reflectiveKernel_stationary`: Detailed balance and stationarity of reflective Markov kernels.
* `gmcStep_measurePreserving`, `gmcFlow_measurePreserving`, `gmcFlow_stationary`: Phase-space
  volume preservation and stationarity of GMC under the uniform target distribution.
* `stepAcceptanceFrac_bounds`, `trajectoryAcceptanceRate_bounds`: Universal $[1/3, 1]$ bounds on
  the trajectory-wise acceptance metric.

## Source correspondence

* `arXiv:2504.12374v1` (`gmc_problems.tex`): Sections `sec:gmc`,
  `sec:sinkhorn-divergences`, `sec:discussion`, and Supplemental Material (`si/si.pdf`,
  Eqs. (1)–(18)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12374

open MeasureTheory

noncomputable section

/-! ### Reflection and kinetic energy properties -/

/-- Sign invariance of specular momentum reflection: reflecting across $-\hat{\mathbf{n}}$ equals
reflecting across $\hat{\mathbf{n}}$. -/
theorem reflectMomentum_neg {n : ℕ} (nHat p : EuclideanSpace ℝ (Fin n)) :
    reflectMomentum (-nHat) p = reflectMomentum nHat p := by
  simp [reflectMomentum_def, inner_neg_right, smul_neg, neg_smul]

private theorem reflectMomentum_smul {n : ℕ} (nHat : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    reflectMomentum nHat (c • p) = c • reflectMomentum nHat p := by
  simp only [reflectMomentum_def, inner_smul_left, RCLike.conj_to_real, smul_sub, smul_smul]
  ring_nf

private theorem reflectMomentum_add {n : ℕ} (nHat p₁ p₂ : EuclideanSpace ℝ (Fin n)) :
    reflectMomentum nHat (p₁ + p₂) = reflectMomentum nHat p₁ + reflectMomentum nHat p₂ := by
  simp only [reflectMomentum_def, inner_add_left]
  module

/-- Involutivity of specular momentum reflection across a unit normal vector $\hat{\mathbf{n}}$. -/
theorem reflectMomentum_involutive {n : ℕ} {nHat : EuclideanSpace ℝ (Fin n)}
    (hn : ‖nHat‖ = 1) (p : EuclideanSpace ℝ (Fin n)) :
    reflectMomentum nHat (reflectMomentum nHat p) = p := by
  have hinner : inner ℝ nHat nHat = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  simp only [reflectMomentum_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hinner,
    mul_one]
  rw [show (2 : ℝ) * (inner ℝ p nHat - 2 * inner ℝ p nHat) = -((2 : ℝ) * inner ℝ p nHat) by ring,
    neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Specular momentum reflection across a unit normal preserves Euclidean norm. -/
theorem reflectMomentum_norm {n : ℕ} {nHat : EuclideanSpace ℝ (Fin n)}
    (hn : ‖nHat‖ = 1) (p : EuclideanSpace ℝ (Fin n)) :
    ‖reflectMomentum nHat p‖ = ‖p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [reflectMomentum_def, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hn]
  simp only [mul_one, sq_abs]
  ring

/-- Specular momentum reflection reverses the normal component $\langle \mathbf{p},
\hat{\mathbf{n}}\rangle$. -/
theorem reflectMomentum_inner {n : ℕ} {nHat : EuclideanSpace ℝ (Fin n)}
    (hn : ‖nHat‖ = 1) (p : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (reflectMomentum nHat p) nHat = -inner ℝ p nHat := by
  have hinner : inner ℝ nHat nHat = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  simp only [reflectMomentum_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hinner,
    mul_one]
  ring

/-- Invariance of the generalised position-dependent kinetic energy
$K(\mathbf{q}, \mathbf{p}) = \kappa_1(\mathbf{p}^\top M(\mathbf{q})^{-1}\mathbf{p}) +
\kappa_2(V(\mathbf{q}))$ under the metric-adapted reflection. -/
theorem generalizedReflection_invariance {n : ℕ} (κ₁ κ₂ : ℝ → ℝ)
    (MInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (q nVec p : EuclideanSpace ℝ (Fin n))
    (hSymm : ∀ x y, inner ℝ x (MInv q y) = inner ℝ y (MInv q x))
    (hNondeg : inner ℝ nVec (MInv q nVec) ≠ 0) :
    generalizedKineticEnergy κ₁ κ₂ MInv V q (generalizedReflection (MInv q) nVec p) =
      generalizedKineticEnergy κ₁ κ₂ MInv V q p := by
  set c : ℝ := (2 : ℝ) * inner ℝ p (MInv q nVec) / inner ℝ nVec (MInv q nVec)
  change κ₁ (inner ℝ (p - c • nVec) (MInv q (p - c • nVec))) + κ₂ (V q) =
    κ₁ (inner ℝ p (MInv q p)) + κ₂ (V q)
  congr 2
  have hlin : MInv q (p - c • nVec) = MInv q p - c • MInv q nVec := by
    rw [map_sub, map_smul]
  rw [hlin, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, hSymm nVec p]
  have hcancel : c * inner ℝ p (MInv q nVec) +
      (c * inner ℝ p (MInv q nVec) - c * (c * inner ℝ nVec (MInv q nVec))) = 0 := by
    simp only [c]
    field_simp [hNondeg]
    ring
  linarith

/-! ### Single-step and trajectory invariants -/

/-- Parameter scaling of a single GMC step: for $\tau \ne 0$ and $m \ne 0$, scaling momentum by
$\tau / m$ reduces the step to unit parameters $(\tau, m) = (1, 1)$. -/
theorem gmcStep_scale {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {τ m : ℝ} (hτ : τ ≠ 0) (hm : m ≠ 0) (q p : EuclideanSpace ℝ (Fin n)) :
    (gmcStep U nHat τ m (q, p)).1 = (gmcStep U nHat 1 1 (q, (τ / m) • p)).1 ∧
      (gmcStep U nHat τ m (q, p)).2 = (m / τ) • (gmcStep U nHat 1 1 (q, (τ / m) • p)).2 := by
  classical
  have hinv : (m / τ) * (τ / m) = 1 := by
    field_simp [hτ, hm]
  have hsmul_inv : ∀ v : EuclideanSpace ℝ (Fin n), (m / τ) • ((τ / m) • v) = v := fun v ↦ by
    rw [smul_smul, hinv, one_smul]
  have hq₁ : q + (1 / 1 : ℝ) • ((τ / m) • p) = q + (τ / m) • p := by
    simp
  simp only [gmcStep_def]
  rw [hq₁]
  by_cases h1 : q + (τ / m) • p ∈ U
  · simp [h1, hsmul_inv]
  · simp only [h1, ↓reduceIte]
    have hp₁ : reflectMomentum (nHat (q + (τ / m) • p)) ((τ / m) • p) =
        (τ / m) • reflectMomentum (nHat (q + (τ / m) • p)) p :=
      reflectMomentum_smul _ _ _
    have hq₂ : (q + (τ / m) • p) + (1 / 1 : ℝ) •
        reflectMomentum (nHat (q + (τ / m) • p)) ((τ / m) • p) =
        (q + (τ / m) • p) + (τ / m) • reflectMomentum (nHat (q + (τ / m) • p)) p := by
      rw [hp₁, div_one, one_smul]
    rw [hq₂]
    by_cases h2 : (q + (τ / m) • p) +
        (τ / m) • reflectMomentum (nHat (q + (τ / m) • p)) p ∈ U
    · simp [h2, hp₁, hsmul_inv]
    · simp [h2, smul_neg, hsmul_inv]

/-- A single GMC step preserves membership of the position coordinate in $\mathcal{U}$. -/
theorem gmcStep_mem_domain {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ m : ℝ} {z : PhaseState n} (hz : z.1 ∈ U) :
    (gmcStep U nHat τ m z).1 ∈ U := by
  rcases z with ⟨q, p⟩
  simp only [gmcStep_def]
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · exact hz

/-- An $L$-step GMC trajectory preserves membership of the position coordinate in $\mathcal{U}$. -/
theorem gmcTrajectory_mem_domain {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ m : ℝ} (L : ℕ) {z : PhaseState n} (hz : z.1 ∈ U) :
    (gmcTrajectory U nHat τ m L z).1 ∈ U := by
  induction L with
  | zero => exact hz
  | succ L ih =>
    rw [gmcTrajectory_succ]
    exact gmcStep_mem_domain ih

/-- A single GMC step conserves Euclidean kinetic energy whenever $\hat{\mathbf{n}}(\mathbf{x})$
is unit-norm outside $\mathcal{U}$. -/
theorem gmcStep_kineticEnergy {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (q p : EuclideanSpace ℝ (Fin n))
    (hn : ∀ x, x ∉ U → ‖nHat x‖ = 1) :
    kineticEnergy (gmcStep U nHat τ m (q, p)).2 = kineticEnergy p := by
  simp only [gmcStep_def, kineticEnergy_def]
  split_ifs with h1 h2
  · rfl
  · rw [reflectMomentum_norm (hn _ h1)]
  · rw [norm_neg]

/-- An $L$-step GMC trajectory conserves Euclidean kinetic energy whenever
$\hat{\mathbf{n}}(\mathbf{x})$ is unit-norm outside $\mathcal{U}$. -/
theorem gmcTrajectory_kineticEnergy {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (L : ℕ) (q p : EuclideanSpace ℝ (Fin n))
    (hn : ∀ x, x ∉ U → ‖nHat x‖ = 1) :
    kineticEnergy (gmcTrajectory U nHat τ m L (q, p)).2 = kineticEnergy p := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [gmcTrajectory_succ, ← ih]
    exact gmcStep_kineticEnergy U nHat τ m _ _ hn

/-- Effective momentum and its Euclidean norm on the forward branch. -/
theorem effectiveMomentum_norm_forward {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (q p : EuclideanSpace ℝ (Fin n))
    (hq₁ : q + (τ / m) • p ∈ U) :
    effectiveMomentum U nHat τ m (q, p) = (τ / m) • p ∧
      ‖effectiveMomentum U nHat τ m (q, p)‖ = |τ / m| * ‖p‖ := by
  have heff : effectiveMomentum U nHat τ m (q, p) = (τ / m) • p := by
    simp [effectiveMomentum_def, gmcStep_def, hq₁]
  refine ⟨heff, ?_⟩
  rw [heff, norm_smul, Real.norm_eq_abs]

/-- Effective momentum and its squared Euclidean norm on the reflection branch, exhibiting the
factor of $2$ speed amplification near grazing incidence $\langle \mathbf{p}, \hat{\mathbf{n}}
\rangle \approx 0$. -/
theorem effectiveMomentum_norm_reflect {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (q p : EuclideanSpace ℝ (Fin n))
    (hq₁ : q + (τ / m) • p ∉ U)
    (hq₂ : (q + (τ / m) • p) + (τ / m) • reflectMomentum (nHat (q + (τ / m) • p)) p ∈ U)
    (hn : ‖nHat (q + (τ / m) • p)‖ = 1) :
    effectiveMomentum U nHat τ m (q, p) =
        ((2 : ℝ) * (τ / m)) •
          (p - inner ℝ p (nHat (q + (τ / m) • p)) • nHat (q + (τ / m) • p)) ∧
      ‖effectiveMomentum U nHat τ m (q, p)‖ ^ 2 =
        4 * (τ / m) ^ 2 * (‖p‖ ^ 2 - inner ℝ p (nHat (q + (τ / m) • p)) ^ 2) := by
  have heff : effectiveMomentum U nHat τ m (q, p) =
      ((2 : ℝ) * (τ / m)) •
        (p - inner ℝ p (nHat (q + (τ / m) • p)) • nHat (q + (τ / m) • p)) := by
    simp only [effectiveMomentum_def, gmcStep_def, hq₁, ↓reduceIte]
    split_ifs
    · simp only [reflectMomentum_def]
      module
  refine ⟨heff, ?_⟩
  set n₁ := nHat (q + (τ / m) • p)
  rw [heff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real, inner_smul_right,
    norm_smul, Real.norm_eq_abs, hn]
  simp only [mul_one, sq_abs]
  ring

/-- Effective momentum vanishes identically on the rejection branch. -/
theorem effectiveMomentum_reject {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (q p : EuclideanSpace ℝ (Fin n))
    (hq₁ : q + (τ / m) • p ∉ U)
    (hq₂ : (q + (τ / m) • p) + (τ / m) • reflectMomentum (nHat (q + (τ / m) • p)) p ∉ U) :
    effectiveMomentum U nHat τ m (q, p) = 0 := by
  simp [effectiveMomentum_def, gmcStep_def, hq₁, hq₂]

/-! ### Time-reversibility (involutivity) of the GMC flow -/

/-- Momentum reversal $R(\mathbf{q}, \mathbf{p}) = (\mathbf{q}, -\mathbf{p})$ is an
involution. -/
theorem momentumFlip_involutive {n : ℕ} (z : PhaseState n) :
    momentumFlip (momentumFlip z) = z := by
  rcases z with ⟨q, p⟩
  simp

private theorem reflectMomentum_neg_vec {n : ℕ} (nHat p : EuclideanSpace ℝ (Fin n)) :
    reflectMomentum nHat (-p) = -reflectMomentum nHat p := by
  simpa using reflectMomentum_smul nHat (-1 : ℝ) p

private theorem gmcStep_unit_eq {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q p : EuclideanSpace ℝ (Fin n)) :
    gmcStep U nHat 1 1 (q, p) = by
      classical
      exact if q + p ∈ U then (q + p, p)
      else if q + p + reflectMomentum (nHat (q + p)) p ∈ U then
        (q + p + reflectMomentum (nHat (q + p)) p, reflectMomentum (nHat (q + p)) p)
      else (q, -p) := by
  rw [gmcStep_def]
  dsimp only
  have h1 : q + (1 / 1 : ℝ) • p = q + p := by norm_num
  have h2 : q + p + (1 / 1 : ℝ) • reflectMomentum (nHat (q + p)) p =
      q + p + reflectMomentum (nHat (q + p)) p := by norm_num
  rw [h1, h2]

/-- A single-step GMC flow $\Phi_1 = R \circ \varphi$ with unit parameters $(\tau, m) = (1, 1)$ is
self-inverse on $\mathcal{U} \times \mathbb{R}^n$ whenever $\hat{\mathbf{n}}$ is unit-norm
outside $\mathcal{U}$. -/
theorem gmcFlow_one_involutive {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hn : ∀ x, x ∉ U → ‖nHat x‖ = 1) {z : PhaseState n} (hz : z.1 ∈ U) :
    gmcFlow U nHat 1 1 1 (gmcFlow U nHat 1 1 1 z) = z := by
  rcases z with ⟨q, p⟩
  dsimp at hz
  rw [gmcFlow_def, gmcTrajectory_succ, gmcTrajectory_zero,
    gmcFlow_def, gmcTrajectory_succ, gmcTrajectory_zero, gmcStep_unit_eq (q := q) (p := p)]
  split_ifs with h1 h2
  · simp only [momentumFlip_apply, gmcStep_unit_eq]
    have hback : q + p + -p ∈ U := by simpa [add_neg_cancel_right] using hz
    split_ifs
    simp [add_neg_cancel_right]
  · simp only [momentumFlip_apply, gmcStep_unit_eq]
    set q₁ := q + p
    set p₁ := reflectMomentum (nHat q₁) p
    set q₂ := q₁ + p₁
    have hq₂_back : q₂ + -p₁ = q₁ := add_neg_cancel_right q₁ p₁
    have hp₁_back : reflectMomentum (nHat q₁) (-p₁) = -p := by
      rw [reflectMomentum_neg_vec, reflectMomentum_involutive (hn q₁ h1)]
    have hq_back : q₁ + -p = q := add_neg_cancel_right q p
    split_ifs with h1' h2'
    · rw [hq₂_back] at h1'
      exact absurd h1' h1
    · simp [hq₂_back, hp₁_back, hq_back]
    · rw [hq₂_back, hp₁_back, hq_back] at h2'
      exact absurd hz h2'
  · simp only [momentumFlip_apply, neg_neg, gmcStep_unit_eq]
    split_ifs
    simp

/-- For every $L \in \mathbb{N}$, the $L$-step GMC flow $\Phi_L = R \circ \varphi^{\circ L}$ with
$(\tau, m) = (1, 1)$ is self-inverse on $\mathcal{U} \times \mathbb{R}^n$ (Supplemental Material
Eqs. (15)–(18)). -/
theorem gmcFlow_involutive {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hn : ∀ x, x ∉ U → ‖nHat x‖ = 1) (L : ℕ) {z : PhaseState n} (hz : z.1 ∈ U) :
    gmcFlow U nHat 1 1 L (gmcFlow U nHat 1 1 L z) = z := by
  induction L generalizing z with
  | zero =>
    simp [gmcFlow_def, momentumFlip_involutive]
  | succ L ih =>
    have hstep_mem : (gmcStep U nHat 1 1 z).1 ∈ U := gmcStep_mem_domain hz
    have htraj_succ : gmcTrajectory U nHat 1 1 (L + 1) z =
        gmcTrajectory U nHat 1 1 L (gmcStep U nHat 1 1 z) :=
      Function.iterate_succ_apply (gmcStep U nHat 1 1) L z
    have h1 : gmcFlow U nHat 1 1 (L + 1) z =
        gmcFlow U nHat 1 1 L (gmcStep U nHat 1 1 z) := by
      simp only [gmcFlow_def, htraj_succ]
    rw [h1]
    set w := gmcFlow U nHat 1 1 L (gmcStep U nHat 1 1 z)
    have h2 : gmcFlow U nHat 1 1 (L + 1) w =
        momentumFlip (gmcStep U nHat 1 1 (gmcTrajectory U nHat 1 1 L w)) := by
      simp only [gmcFlow_def, gmcTrajectory_succ]
    have htraj_w : gmcTrajectory U nHat 1 1 L w =
        momentumFlip (gmcFlow U nHat 1 1 L w) := by
      rw [gmcFlow_def, momentumFlip_involutive]
    have hflow_w : gmcFlow U nHat 1 1 L w = gmcStep U nHat 1 1 z := ih hstep_mem
    rw [h2, htraj_w, hflow_w]
    exact gmcFlow_one_involutive hn hz

/-! ### Volume preservation and stationary distribution -/

/-- Target phase-space density
$\pi(\mathbf{q}, \mathbf{p}) = N^{-1}\mathbf{1}_{\mathcal{U}}(\mathbf{q})\exp(-K(\mathbf{p}))$
with normalisation constant $N$ and kinetic energy $K$ (Supplemental Material Eq. (1)). -/
@[expose] def targetDensity {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ) (z : PhaseState n) : ℝ :=
  N⁻¹ * U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z.1 * Real.exp (-K z.2)

/-- Unapplied definition of `targetDensity`. -/
theorem targetDensity_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ) :
    targetDensity U K N = fun z ↦
      N⁻¹ * U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z.1 * Real.exp (-K z.2) :=
  rfl

/-- Pointwise evaluation of `targetDensity`. -/
@[simp]
theorem targetDensity_apply {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ) (z : PhaseState n) :
    targetDensity U K N z =
      N⁻¹ * U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z.1 * Real.exp (-K z.2) :=
  rfl

/-- Markov transition kernel
$T(\mathbf{z}, B) = \mathbf{1}[\Phi(\mathbf{z}) \in \mathcal{V}]\mathbf{1}[\Phi(\mathbf{z}) \in B]
+ \mathbf{1}[\Phi(\mathbf{z}) \notin \mathcal{V}]\mathbf{1}[\mathbf{z} \in B]$
for a reflective flow map $\Phi$ and $\mathcal{V} = \mathcal{U} \times \mathbb{R}^n$
(Supplemental Material Eq. (2)). -/
@[expose] def reflectiveKernel {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (Φ : PhaseState n → PhaseState n) (z : PhaseState n) (B : Set (PhaseState n)) : ℝ :=
  let V : Set (PhaseState n) := U ×ˢ Set.univ
  V.indicator (1 : PhaseState n → ℝ) (Φ z) * B.indicator (1 : PhaseState n → ℝ) (Φ z) +
    Vᶜ.indicator (1 : PhaseState n → ℝ) (Φ z) * B.indicator (1 : PhaseState n → ℝ) z

/-- Unapplied definition of `reflectiveKernel`. -/
theorem reflectiveKernel_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (Φ : PhaseState n → PhaseState n) :
    reflectiveKernel U Φ = fun z B ↦
      let V : Set (PhaseState n) := U ×ˢ Set.univ
      V.indicator (1 : PhaseState n → ℝ) (Φ z) * B.indicator (1 : PhaseState n → ℝ) (Φ z) +
        Vᶜ.indicator (1 : PhaseState n → ℝ) (Φ z) * B.indicator (1 : PhaseState n → ℝ) z :=
  rfl

/-- Pointwise evaluation of `reflectiveKernel`. -/
@[simp]
theorem reflectiveKernel_apply {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (Φ : PhaseState n → PhaseState n) (z : PhaseState n) (B : Set (PhaseState n)) :
    reflectiveKernel U Φ z B =
      (U ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))).indicator (1 : PhaseState n → ℝ) (Φ z) *
        B.indicator (1 : PhaseState n → ℝ) (Φ z) +
      (U ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))))ᶜ.indicator
        (1 : PhaseState n → ℝ) (Φ z) * B.indicator (1 : PhaseState n → ℝ) z :=
  rfl

private theorem indicator_prod_univ_eq {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (z : PhaseState n) :
    U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z.1 =
      (U ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))).indicator (1 : PhaseState n → ℝ) z := by
  by_cases hz : z.1 ∈ U <;> simp [hz]

private def involutiveMeasurableEquiv {α : Type*} [MeasurableSpace α] (Φ : α → α)
    (hmeas : Measurable Φ) (hinv : ∀ x, Φ (Φ x) = x) : α ≃ᵐ α where
  toFun := Φ
  invFun := Φ
  left_inv := hinv
  right_inv := hinv
  measurable_toFun := hmeas
  measurable_invFun := hmeas

/-- Detailed balance (reversibility) of `reflectiveKernel` with respect to `targetDensity` for any
measurable, self-inverse, volume-preserving, kinetic-energy-conserving flow map $\Phi$
(Supplemental Material Eq. (12)). -/
theorem reflectiveKernel_reversible {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {N : ℝ} {Φ : PhaseState n → PhaseState n}
    (hU : MeasurableSet U) (hΦ_meas : Measurable Φ)
    (hΦ_inv : ∀ z, Φ (Φ z) = z) (hΦ_mp : MeasurePreserving Φ volume volume)
    (hΦ_kin : ∀ z, K (Φ z).2 = K z.2)
    (hInt : Integrable (fun z ↦ targetDensity U K N z) volume)
    {A B : Set (PhaseState n)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ z in A, targetDensity U K N z * reflectiveKernel U Φ z B =
      ∫ z in B, targetDensity U K N z * reflectiveKernel U Φ z A := by
  set V : Set (PhaseState n) := U ×ˢ Set.univ
  have hV : MeasurableSet V := hU.prod MeasurableSet.univ
  let eΦ : PhaseState n ≃ᵐ PhaseState n := involutiveMeasurableEquiv Φ hΦ_meas hΦ_inv
  have heΦ_mp : MeasurePreserving eΦ volume volume := hΦ_mp
  have hterm1 : ∀ (Y : Set (PhaseState n)), MeasurableSet Y →
      Integrable (fun z ↦ targetDensity U K N z *
        (V.indicator (1 : PhaseState n → ℝ) (Φ z) * Y.indicator (1 : PhaseState n → ℝ) (Φ z)))
        volume := by
    intro Y hY
    refine hInt.norm.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact hInt.aestronglyMeasurable.mul
        (((measurable_const.indicator hV).comp hΦ_meas).mul
          ((measurable_const.indicator hY).comp hΦ_meas)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |V.indicator (1 : PhaseState n → ℝ) (Φ z) *
          Y.indicator (1 : PhaseState n → ℝ) (Φ z)| ≤ 1 := by
        by_cases hzv : Φ z ∈ V <;> by_cases hzy : Φ z ∈ Y <;> simp [hzv, hzy]
      calc |targetDensity U K N z| * |V.indicator 1 (Φ z) * Y.indicator 1 (Φ z)|
        _ ≤ |targetDensity U K N z| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = ‖targetDensity U K N z‖ := by simp [Real.norm_eq_abs]
  have hterm2 : ∀ (Y : Set (PhaseState n)), MeasurableSet Y →
      Integrable (fun z ↦ targetDensity U K N z *
        (Vᶜ.indicator (1 : PhaseState n → ℝ) (Φ z) * Y.indicator (1 : PhaseState n → ℝ) z))
        volume := by
    intro Y hY
    refine hInt.norm.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact hInt.aestronglyMeasurable.mul
        (((measurable_const.indicator hV.compl).comp hΦ_meas).mul
          (measurable_const.indicator hY)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |Vᶜ.indicator (1 : PhaseState n → ℝ) (Φ z) *
          Y.indicator (1 : PhaseState n → ℝ) z| ≤ 1 := by
        by_cases hzv : Φ z ∈ V <;> by_cases hzy : z ∈ Y <;> simp [hzv, hzy]
      calc |targetDensity U K N z| * |Vᶜ.indicator 1 (Φ z) * Y.indicator 1 z|
        _ ≤ |targetDensity U K N z| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = ‖targetDensity U K N z‖ := by simp [Real.norm_eq_abs]
  have hswap1 :
      ∫ z in A, targetDensity U K N z *
        (V.indicator (1 : PhaseState n → ℝ) (Φ z) * B.indicator (1 : PhaseState n → ℝ) (Φ z)) =
      ∫ z in B, targetDensity U K N z *
        (V.indicator (1 : PhaseState n → ℝ) (Φ z) * A.indicator (1 : PhaseState n → ℝ) (Φ z)) := by
    rw [← integral_indicator hA, ← integral_indicator hB]
    have hpt : ∀ z : PhaseState n,
        A.indicator (fun z ↦ targetDensity U K N z *
          (V.indicator (1 : PhaseState n → ℝ) (Φ z) *
            B.indicator (1 : PhaseState n → ℝ) (Φ z))) z =
        B.indicator (fun w ↦ targetDensity U K N w *
          (V.indicator (1 : PhaseState n → ℝ) (Φ w) *
            A.indicator (1 : PhaseState n → ℝ) (Φ w))) (eΦ z) := by
      intro z
      change A.indicator (fun z ↦ targetDensity U K N z *
          (V.indicator (1 : PhaseState n → ℝ) (Φ z) *
            B.indicator (1 : PhaseState n → ℝ) (Φ z))) z =
        B.indicator (fun w ↦ targetDensity U K N w *
          (V.indicator (1 : PhaseState n → ℝ) (Φ w) *
            A.indicator (1 : PhaseState n → ℝ) (Φ w))) (Φ z)
      by_cases hzA : z ∈ A <;> by_cases hzB : Φ z ∈ B <;>
        simp [hzA, hzB, targetDensity_apply, indicator_prod_univ_eq, hΦ_inv, hΦ_kin]
      ring
    simp_rw [hpt]
    exact heΦ_mp.integral_comp' _
  have hswap2 :
      ∫ z in A, targetDensity U K N z *
        (Vᶜ.indicator (1 : PhaseState n → ℝ) (Φ z) * B.indicator (1 : PhaseState n → ℝ) z) =
      ∫ z in B, targetDensity U K N z *
        (Vᶜ.indicator (1 : PhaseState n → ℝ) (Φ z) * A.indicator (1 : PhaseState n → ℝ) z) := by
    rw [← integral_indicator hA, ← integral_indicator hB]
    congr 1 with z
    by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;> simp [hzA, hzB]
  have hsplit : ∀ (X Y : Set (PhaseState n)), MeasurableSet Y →
      ∫ z in X, targetDensity U K N z * reflectiveKernel U Φ z Y =
        (∫ z in X, targetDensity U K N z *
          (V.indicator (1 : PhaseState n → ℝ) (Φ z) * Y.indicator (1 : PhaseState n → ℝ) (Φ z))) +
        (∫ z in X, targetDensity U K N z *
          (Vᶜ.indicator (1 : PhaseState n → ℝ) (Φ z) * Y.indicator (1 : PhaseState n → ℝ) z)) := by
    intro X Y hY
    have hfn : ∀ z, targetDensity U K N z * reflectiveKernel U Φ z Y =
        targetDensity U K N z *
          (V.indicator (1 : PhaseState n → ℝ) (Φ z) * Y.indicator (1 : PhaseState n → ℝ) (Φ z)) +
        targetDensity U K N z *
          (Vᶜ.indicator (1 : PhaseState n → ℝ) (Φ z) * Y.indicator (1 : PhaseState n → ℝ) z) := by
      intro z; simp only [reflectiveKernel_apply, V]; ring
    simp_rw [hfn]
    exact integral_add (hterm1 Y hY).integrableOn (hterm2 Y hY).integrableOn
  rw [hsplit A B hB, hsplit B A hA, hswap1, hswap2]

/-- Stationarity of `targetDensity` under `reflectiveKernel` (Supplemental Material Eq. (13)). -/
theorem reflectiveKernel_stationary {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {N : ℝ} {Φ : PhaseState n → PhaseState n}
    (hU : MeasurableSet U) (hΦ_meas : Measurable Φ)
    (hΦ_inv : ∀ z, Φ (Φ z) = z) (hΦ_mp : MeasurePreserving Φ volume volume)
    (hΦ_kin : ∀ z, K (Φ z).2 = K z.2)
    (hInt : Integrable (fun z ↦ targetDensity U K N z) volume)
    {B : Set (PhaseState n)} (hB : MeasurableSet B) :
    ∫ z, targetDensity U K N z * reflectiveKernel U Φ z B =
      ∫ z in B, targetDensity U K N z := by
  have hrev := reflectiveKernel_reversible hU hΦ_meas hΦ_inv hΦ_mp hΦ_kin hInt
    MeasurableSet.univ hB
  rw [setIntegral_univ] at hrev
  rw [hrev]
  congr 1 with z
  simp only [reflectiveKernel_apply, Set.indicator_univ, Pi.one_apply, mul_one]
  by_cases hz : Φ z ∈ U ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hz]

private def shearMap {n : ℕ} : PhaseState n ≃ᵐ PhaseState n where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd

private theorem shearMap_measurePreserving {n : ℕ} :
    MeasurePreserving (shearMap (n := n)) volume volume := by
  refine ⟨shearMap.measurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply shearMap.measurable hE]
  have hvol : (volume : Measure (PhaseState n)) = volume.prod volume := Measure.volume_eq_prod _ _
  rw [hvol, Measure.prod_apply_symm (shearMap.measurable hE), Measure.prod_apply_symm hE]
  congr 1 with p
  have hslice : (fun q ↦ (q, p)) ⁻¹' (shearMap ⁻¹' E) =
      (fun q ↦ q + p) ⁻¹' ((fun q ↦ (q, p)) ⁻¹' E) := by
    ext q; simp [shearMap]
  rw [hslice]
  exact (measurePreserving_add_right volume p).measure_preimage
    (measurable_prodMk_right hE).nullMeasurableSet

private def reflectLinearIsometry {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := reflectMomentum u
  invFun := reflectMomentum u
  left_inv := reflectMomentum_involutive hu
  right_inv := reflectMomentum_involutive hu
  map_add' := reflectMomentum_add u
  map_smul' c p := by simpa using reflectMomentum_smul u c p
  norm_map' := reflectMomentum_norm hu

private theorem measurable_reflectField {n : ℕ}
    {uField : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_meas : Measurable uField)
    {g : PhaseState n → EuclideanSpace ℝ (Fin n)} (hg_meas : Measurable g) :
    Measurable (fun z : PhaseState n ↦ reflectMomentum (uField (g z)) z.2) := by
  simp only [reflectMomentum_def]
  have hinner : Measurable (fun z : PhaseState n ↦ inner ℝ z.2 (uField (g z))) :=
    continuous_inner.measurable.comp (measurable_snd.prodMk (hu_meas.comp hg_meas))
  exact measurable_snd.sub
    ((measurable_const.mul hinner).smul (hu_meas.comp hg_meas))

private def fiberReflectEquiv {n : ℕ}
    (uField : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hu_meas : Measurable uField) (hu_unit : ∀ x, ‖uField x‖ = 1) :
    PhaseState n ≃ᵐ PhaseState n where
  toFun z := (z.1, reflectMomentum (uField z.1) z.2)
  invFun z := (z.1, reflectMomentum (uField z.1) z.2)
  left_inv z := Prod.ext rfl (reflectMomentum_involutive (hu_unit z.1) z.2)
  right_inv z := Prod.ext rfl (reflectMomentum_involutive (hu_unit z.1) z.2)
  measurable_toFun := measurable_fst.prodMk (measurable_reflectField hu_meas measurable_fst)
  measurable_invFun := measurable_fst.prodMk (measurable_reflectField hu_meas measurable_fst)

private theorem fiberReflectEquiv_measurePreserving {n : ℕ}
    (uField : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hu_meas : Measurable uField) (hu_unit : ∀ x, ‖uField x‖ = 1) :
    MeasurePreserving (fiberReflectEquiv uField hu_meas hu_unit) volume volume := by
  set e := fiberReflectEquiv uField hu_meas hu_unit
  refine ⟨e.measurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply e.measurable hE]
  have hvol : (volume : Measure (PhaseState n)) = volume.prod volume := Measure.volume_eq_prod _ _
  rw [hvol, Measure.prod_apply (e.measurable hE), Measure.prod_apply hE]
  congr 1 with q
  have hslice : Prod.mk q ⁻¹' (e ⁻¹' E) =
      (reflectLinearIsometry (uField q) (hu_unit q)) ⁻¹' (Prod.mk q ⁻¹' E) := by
    ext p; simp [e, fiberReflectEquiv, reflectLinearIsometry]
  rw [hslice]
  exact (reflectLinearIsometry (uField q) (hu_unit q)).measurePreserving.measure_preimage
    (measurable_prodMk_left hE).nullMeasurableSet

private def momentumFlipEquiv {n : ℕ} : PhaseState n ≃ᵐ PhaseState n where
  toFun := momentumFlip
  invFun := momentumFlip
  left_inv := momentumFlip_involutive
  right_inv := momentumFlip_involutive
  measurable_toFun := measurable_fst.prodMk measurable_snd.neg
  measurable_invFun := measurable_fst.prodMk measurable_snd.neg

private theorem momentumFlipEquiv_measurePreserving {n : ℕ} :
    MeasurePreserving (momentumFlipEquiv (n := n)) volume volume := by
  have hvol : (volume : Measure (PhaseState n)) = volume.prod volume := Measure.volume_eq_prod _ _
  have hmp : MeasurePreserving
      (Prod.map (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (Neg.neg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) volume volume := by
    rw [hvol]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  exact hmp

private theorem gmcStep_measurable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hU : MeasurableSet U) (hn_meas : Measurable nHat) :
    Measurable (gmcStep U nHat 1 1) := by
  classical
  have hq₁ : Measurable (fun z : PhaseState n ↦ z.1 + (1 / 1 : ℝ) • z.2) :=
    measurable_fst.add (measurable_snd.const_smul (1 / 1 : ℝ))
  have hp₁ : Measurable (fun z : PhaseState n ↦
      reflectMomentum (nHat (z.1 + (1 / 1 : ℝ) • z.2)) z.2) :=
    measurable_reflectField hn_meas hq₁
  have hq₂ : Measurable (fun z : PhaseState n ↦
      (z.1 + (1 / 1 : ℝ) • z.2) + (1 / 1 : ℝ) •
        reflectMomentum (nHat (z.1 + (1 / 1 : ℝ) • z.2)) z.2) :=
    hq₁.add (hp₁.const_smul (1 / 1 : ℝ))
  have heq : gmcStep U nHat 1 1 = fun z : PhaseState n ↦
      if z.1 + (1 / 1 : ℝ) • z.2 ∈ U then (z.1 + (1 / 1 : ℝ) • z.2, z.2)
      else if (z.1 + (1 / 1 : ℝ) • z.2) + (1 / 1 : ℝ) •
        reflectMomentum (nHat (z.1 + (1 / 1 : ℝ) • z.2)) z.2 ∈ U then
        ((z.1 + (1 / 1 : ℝ) • z.2) + (1 / 1 : ℝ) •
          reflectMomentum (nHat (z.1 + (1 / 1 : ℝ) • z.2)) z.2,
          reflectMomentum (nHat (z.1 + (1 / 1 : ℝ) • z.2)) z.2)
      else (z.1, -z.2) := by
    ext ⟨q, p⟩ <;> rw [gmcStep_def]
  rw [heq]
  exact Measurable.ite (hq₁ hU) (hq₁.prodMk measurable_snd)
    (Measurable.ite (hq₂ hU) (hq₂.prodMk hp₁) (measurable_fst.prodMk measurable_snd.neg))

/-- A single unit-parameter GMC step preserves Lebesgue volume on the phase-space domain
$\mathcal{V} = \mathcal{U} \times \mathbb{R}^n$ (Supplemental Material p. 3). -/
theorem gmcStep_measurePreserving {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hU : MeasurableSet U) (hn_meas : Measurable nHat)
    (hn_unit : ∀ x, x ∉ U → ‖nHat x‖ = 1) :
    MeasurePreserving (gmcStep U nHat 1 1)
      (volume.restrict (U ×ˢ Set.univ)) (volume.restrict (U ×ˢ Set.univ)) := by
  set V : Set (PhaseState n) := U ×ˢ Set.univ
  have hV : MeasurableSet V := hU.prod MeasurableSet.univ
  have hφ_meas : Measurable (gmcStep U nHat 1 1) := gmcStep_measurable hU hn_meas
  refine ⟨hφ_meas, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hφ_id : gmcStep U nHat 1 1 = id := funext fun z ↦ Subsingleton.elim _ _
    simp [hφ_id]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let uField : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := by
      classical
      exact fun x ↦ if x ∈ U then e₀ else nHat x
    have hu_meas : Measurable uField := by
      classical
      exact Measurable.ite hU measurable_const hn_meas
    have hu_unit : ∀ x, ‖uField x‖ = 1 := fun x ↦ by
      dsimp only [uField]
      split_ifs with hx
      · exact he₀
      · exact hn_unit x hx
    let T₁ : PhaseState n ≃ᵐ PhaseState n := shearMap
    let T₂ : PhaseState n ≃ᵐ PhaseState n :=
      T₁.trans ((fiberReflectEquiv uField hu_meas hu_unit).trans T₁)
    let T₃ : PhaseState n ≃ᵐ PhaseState n := momentumFlipEquiv
    have hT₁_mp : MeasurePreserving T₁ volume volume := shearMap_measurePreserving
    have hT₂_mp : MeasurePreserving T₂ volume volume :=
      (hT₁_mp.trans (fiberReflectEquiv_measurePreserving uField hu_meas hu_unit)).trans hT₁_mp
    have hT₃_mp : MeasurePreserving T₃ volume volume := momentumFlipEquiv_measurePreserving
    set S₁ : Set (PhaseState n) := V ∩ {z | z.1 + z.2 ∈ U}
    set S₂ : Set (PhaseState n) :=
      V ∩ {z | z.1 + z.2 ∉ U ∧ (z.1 + z.2) + reflectMomentum (nHat (z.1 + z.2)) z.2 ∈ U}
    set S₃ : Set (PhaseState n) :=
      V ∩ {z | z.1 + z.2 ∉ U ∧ (z.1 + z.2) + reflectMomentum (nHat (z.1 + z.2)) z.2 ∉ U}
    have hq₁_meas : Measurable (fun z : PhaseState n ↦ z.1 + z.2) :=
      measurable_fst.add measurable_snd
    have hp₁_meas : Measurable (fun z : PhaseState n ↦ reflectMomentum (nHat (z.1 + z.2)) z.2) :=
      measurable_reflectField hn_meas hq₁_meas
    have hq₂_meas : Measurable (fun z : PhaseState n ↦
        (z.1 + z.2) + reflectMomentum (nHat (z.1 + z.2)) z.2) := hq₁_meas.add hp₁_meas
    have hS₁_meas : MeasurableSet S₁ := hV.inter (hq₁_meas hU)
    have hS₂_meas : MeasurableSet S₂ := hV.inter ((hq₁_meas hU).compl.inter (hq₂_meas hU))
    have hS₃_meas : MeasurableSet S₃ := hV.inter ((hq₁_meas hU).compl.inter (hq₂_meas hU).compl)
    have hφ_S₁ : ∀ z ∈ S₁, gmcStep U nHat 1 1 z = T₁ z := fun z hz ↦ by
      rcases z with ⟨q, p⟩
      rw [gmcStep_unit_eq]
      split_ifs with h1 h2
      · rfl
      · exact absurd hz.2 h1
      · exact absurd hz.2 h1
    have hφ_S₂ : ∀ z ∈ S₂, gmcStep U nHat 1 1 z = T₂ z := fun z hz ↦ by
      rcases z with ⟨q, p⟩
      have hu : uField (q + p) = nHat (q + p) := by
        dsimp only [uField]; split_ifs with h
        · exact absurd h hz.2.1
        · rfl
      rw [gmcStep_unit_eq]
      split_ifs with h1 h2
      · exact absurd h1 hz.2.1
      · simp [T₂, T₁, shearMap, fiberReflectEquiv, hu]
      · exact absurd hz.2.2 h2
    have hφ_S₃ : ∀ z ∈ S₃, gmcStep U nHat 1 1 z = T₃ z := fun z hz ↦ by
      rcases z with ⟨q, p⟩
      rw [gmcStep_unit_eq]
      split_ifs with h1 h2
      · exact absurd h1 hz.2.1
      · exact absurd h2 hz.2.2
      · rfl
    have hV_union : V = S₁ ∪ S₂ ∪ S₃ := by
      ext z
      simp only [S₁, S₂, S₃, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    have hdisj₁₂ : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.1 h1.2
    have hdisj₁₃ : Disjoint S₁ S₃ := Set.disjoint_left.mpr fun _ h1 h3 ↦ h3.2.1 h1.2
    have hdisj₂₃ : Disjoint S₂ S₃ := Set.disjoint_left.mpr fun _ h2 h3 ↦ h3.2.2 h2.2.2
    have hφ_inj : Set.InjOn (gmcStep U nHat 1 1) V := by
      intro z hz w hw hzw
      have h1z := gmcFlow_one_involutive hn_unit (z := z) hz.1
      have h1w := gmcFlow_one_involutive hn_unit (z := w) hw.1
      have hflow_eq : gmcFlow U nHat 1 1 1 z = gmcFlow U nHat 1 1 1 w := by
        simp only [gmcFlow_def, gmcTrajectory_succ, gmcTrajectory_zero]
        exact congrArg momentumFlip hzw
      rw [← h1z, ← h1w, hflow_eq]
    have hφ_maps : Set.MapsTo (gmcStep U nHat 1 1) V V :=
      fun _ hz ↦ ⟨gmcStep_mem_domain hz.1, trivial⟩
    have hφ_surj : Set.SurjOn (gmcStep U nHat 1 1) V V := by
      intro y hy
      have hRy : momentumFlip y ∈ V := ⟨hy.1, trivial⟩
      have hw : momentumFlip (gmcStep U nHat 1 1 (momentumFlip y)) ∈ V :=
        ⟨(hφ_maps hRy).1, trivial⟩
      refine ⟨momentumFlip (gmcStep U nHat 1 1 (momentumFlip y)), hw, ?_⟩
      have hinv := gmcFlow_one_involutive hn_unit (z := momentumFlip y) hy.1
      have hinv' :
          momentumFlip (gmcStep U nHat 1 1 (momentumFlip (gmcStep U nHat 1 1 (momentumFlip y)))) =
            momentumFlip y := hinv
      calc gmcStep U nHat 1 1 (momentumFlip (gmcStep U nHat 1 1 (momentumFlip y)))
        _ = momentumFlip (momentumFlip
              (gmcStep U nHat 1 1 (momentumFlip (gmcStep U nHat 1 1 (momentumFlip y))))) :=
          (momentumFlip_involutive _).symm
        _ = momentumFlip (momentumFlip y) := congrArg momentumFlip hinv'
        _ = y := momentumFlip_involutive y
    have hφV : gmcStep U nHat 1 1 '' V = V := Set.Subset.antisymm hφ_maps.image_subset hφ_surj
    have himg_disj : ∀ {A B : Set (PhaseState n)}, A ⊆ V → B ⊆ V → Disjoint A B →
        Disjoint (gmcStep U nHat 1 1 '' A) (gmcStep U nHat 1 1 '' B) := by
      intro A B hAV hBV hAB
      rw [Set.disjoint_left]
      rintro _ ⟨z, hzA, rfl⟩ ⟨w, hwB, hzw⟩
      exact Set.disjoint_left.mp hAB hzA ((hφ_inj (hAV hzA) (hBV hwB) hzw.symm) ▸ hwB)
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply hφ_meas hE, Measure.restrict_apply hE,
      Measure.restrict_apply (hφ_meas hE)]
    have hpre_split : (gmcStep U nHat 1 1 ⁻¹' E) ∩ V =
        ((T₁ ⁻¹' E) ∩ S₁) ∪ ((T₂ ⁻¹' E) ∩ S₂) ∪ ((T₃ ⁻¹' E) ∩ S₃) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union]
      constructor
      · rintro ⟨hzE, hzV⟩
        rw [hV_union] at hzV
        rcases hzV with (hz1 | hz2) | hz3
        · left; left; exact ⟨by rwa [← hφ_S₁ z hz1], hz1⟩
        · left; right; exact ⟨by rwa [← hφ_S₂ z hz2], hz2⟩
        · right; exact ⟨by rwa [← hφ_S₃ z hz3], hz3⟩
      · rintro ((⟨hzE, hz1⟩ | ⟨hzE, hz2⟩) | ⟨hzE, hz3⟩)
        · exact ⟨by rwa [hφ_S₁ z hz1], hz1.1⟩
        · exact ⟨by rwa [hφ_S₂ z hz2], hz2.1⟩
        · exact ⟨by rwa [hφ_S₃ z hz3], hz3.1⟩
    have himg_split : E ∩ V =
        (E ∩ (T₁ '' S₁)) ∪ (E ∩ (T₂ '' S₂)) ∪ (E ∩ (T₃ '' S₃)) := by
      rw [← hφV, hV_union, Set.image_union, Set.image_union,
        Set.EqOn.image_eq hφ_S₁, Set.EqOn.image_eq hφ_S₂, Set.EqOn.image_eq hφ_S₃,
        Set.inter_union_distrib_left, Set.inter_union_distrib_left]
    have hpiece : ∀ (T : PhaseState n ≃ᵐ PhaseState n) (S : Set (PhaseState n)),
        MeasurableSet S → MeasurePreserving T volume volume →
        volume ((T ⁻¹' E) ∩ S) = volume (E ∩ (T '' S)) := by
      intro T S hS hTmp
      have himg : T '' S = T.symm ⁻¹' S := T.toEquiv.image_eq_preimage_symm S
      have hpre : (T ⁻¹' E) ∩ S = T ⁻¹' (E ∩ (T '' S)) := by ext z; simp [himg]
      rw [hpre]
      exact hTmp.measure_preimage (hE.inter (himg ▸ T.symm.measurable hS)).nullMeasurableSet
    have himg_disj₁₂ : Disjoint (T₁ '' S₁) (T₂ '' S₂) := by
      rw [← Set.EqOn.image_eq hφ_S₁, ← Set.EqOn.image_eq hφ_S₂]
      exact himg_disj (fun _ h ↦ h.1) (fun _ h ↦ h.1) hdisj₁₂
    have himg_disj₁₃ : Disjoint (T₁ '' S₁) (T₃ '' S₃) := by
      rw [← Set.EqOn.image_eq hφ_S₁, ← Set.EqOn.image_eq hφ_S₃]
      exact himg_disj (fun _ h ↦ h.1) (fun _ h ↦ h.1) hdisj₁₃
    have himg_disj₂₃ : Disjoint (T₂ '' S₂) (T₃ '' S₃) := by
      rw [← Set.EqOn.image_eq hφ_S₂, ← Set.EqOn.image_eq hφ_S₃]
      exact himg_disj (fun _ h ↦ h.1) (fun _ h ↦ h.1) hdisj₂₃
    rw [hpre_split, himg_split,
      measure_union (Disjoint.union_left
            (hdisj₁₃.mono Set.inter_subset_right Set.inter_subset_right)
            (hdisj₂₃.mono Set.inter_subset_right Set.inter_subset_right))
          ((T₃.measurable hE).inter hS₃_meas),
      measure_union (hdisj₁₂.mono Set.inter_subset_right Set.inter_subset_right)
          ((T₂.measurable hE).inter hS₂_meas),
      measure_union (Disjoint.union_left
            (himg_disj₁₃.mono Set.inter_subset_right Set.inter_subset_right)
            (himg_disj₂₃.mono Set.inter_subset_right Set.inter_subset_right))
          (hE.inter (T₃.toEquiv.image_eq_preimage_symm S₃ ▸ T₃.symm.measurable hS₃_meas)),
      measure_union (himg_disj₁₂.mono Set.inter_subset_right Set.inter_subset_right)
          (hE.inter (T₂.toEquiv.image_eq_preimage_symm S₂ ▸ T₂.symm.measurable hS₂_meas)),
      hpiece T₁ S₁ hS₁_meas hT₁_mp, hpiece T₂ S₂ hS₂_meas hT₂_mp, hpiece T₃ S₃ hS₃_meas hT₃_mp]

/-- The $L$-step GMC flow $\Phi_L = R \circ \varphi^{\circ L}$ with $(\tau, m) = (1, 1)$
preserves Lebesgue volume on $\mathcal{V} = \mathcal{U} \times \mathbb{R}^n$
(Supplemental Material p. 3). -/
theorem gmcFlow_measurePreserving {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (L : ℕ)
    (hU : MeasurableSet U) (hn_meas : Measurable nHat)
    (hn_unit : ∀ x, x ∉ U → ‖nHat x‖ = 1) :
    MeasurePreserving (gmcFlow U nHat 1 1 L)
      (volume.restrict (U ×ˢ Set.univ)) (volume.restrict (U ×ˢ Set.univ)) := by
  have htraj : MeasurePreserving (gmcTrajectory U nHat 1 1 L)
      (volume.restrict (U ×ˢ Set.univ)) (volume.restrict (U ×ˢ Set.univ)) :=
    (gmcStep_measurePreserving hU hn_meas hn_unit).iterate L
  have hflip : MeasurePreserving (momentumFlip (n := n))
      (volume.restrict (U ×ˢ Set.univ)) (volume.restrict (U ×ˢ Set.univ)) := by
    refine ⟨momentumFlipEquiv.measurable, Measure.ext fun E hE ↦ ?_⟩
    change (Measure.map momentumFlipEquiv (volume.restrict (U ×ˢ Set.univ))) E =
      (volume.restrict (U ×ˢ Set.univ)) E
    rw [Measure.map_apply momentumFlipEquiv.measurable hE,
      Measure.restrict_apply hE, Measure.restrict_apply (momentumFlipEquiv.measurable hE)]
    have hpre : (momentumFlipEquiv ⁻¹' E) ∩ (U ×ˢ Set.univ) =
        momentumFlipEquiv ⁻¹' (E ∩ (U ×ˢ Set.univ)) := rfl
    rw [hpre]
    exact momentumFlipEquiv_measurePreserving.measure_preimage
      (hE.inter (hU.prod MeasurableSet.univ)).nullMeasurableSet
  exact hflip.comp htraj

/-- Stationarity of the uniform target distribution
$\pi(\mathbf{q}, \mathbf{p}) = N^{-1}\mathbf{1}_{\mathcal{U}}(\mathbf{q})\exp(-K(\mathbf{p}))$
under the $L$-step GMC Markov transition kernel (Supplemental Material p. 3). -/
theorem gmcFlow_stationary {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {N : ℝ} (L : ℕ)
    (hU : MeasurableSet U) (hn_meas : Measurable nHat)
    (hn_unit : ∀ x, x ∉ U → ‖nHat x‖ = 1)
    {B : Set (PhaseState n)} (hB : MeasurableSet B) :
    ∫ z, targetDensity U kineticEnergy N z *
        reflectiveKernel U (gmcFlow U nHat 1 1 L) z B =
      ∫ z in B, targetDensity U kineticEnergy N z := by
  let V : Set (PhaseState n) := U ×ˢ Set.univ
  have hV : MeasurableSet V := hU.prod MeasurableSet.univ
  let Φ := gmcFlow U nHat 1 1 L
  have hΦ_mp : MeasurePreserving Φ (volume.restrict V) (volume.restrict V) :=
    gmcFlow_measurePreserving L hU hn_meas hn_unit
  have hzero_out : ∀ (g : PhaseState n → ℝ),
      ∫ z, targetDensity U kineticEnergy N z * g z =
        ∫ z in V, targetDensity U kineticEnergy N z * g z := by
    intro g
    rw [← integral_indicator hV]
    congr 1 with z
    by_cases hz : z ∈ V
    · simp [hz]
    · have hzu : z.1 ∉ U := fun h ↦ hz ⟨h, trivial⟩
      simp [hz, targetDensity_apply, hzu]
  rw [hzero_out (fun z ↦ reflectiveKernel U Φ z B)]
  have hker_in : Set.EqOn
      (fun z ↦ targetDensity U kineticEnergy N z * reflectiveKernel U Φ z B)
      (fun z ↦ targetDensity U kineticEnergy N (Φ z) * B.indicator (1 : PhaseState n → ℝ) (Φ z))
      V := by
    intro z hz
    have hΦz_mem : (Φ z).1 ∈ U := gmcTrajectory_mem_domain L hz.1
    have hΦzV : Φ z ∈ V := ⟨hΦz_mem, trivial⟩
    have hflip_kin : ∀ w : PhaseState n, kineticEnergy (momentumFlip w).2 = kineticEnergy w.2 := by
      rintro ⟨q', p'⟩
      simp [kineticEnergy_def]
    have hkin : kineticEnergy (Φ z).2 = kineticEnergy z.2 := by
      simp only [Φ, gmcFlow_def]
      rw [hflip_kin]
      exact gmcTrajectory_kineticEnergy U nHat 1 1 L z.1 z.2 hn_unit
    dsimp only [V] at hΦzV
    simp only [reflectiveKernel_apply, targetDensity_apply, hkin]
    rw [Set.indicator_of_mem hz.1, Set.indicator_of_mem hΦz_mem,
      Set.indicator_of_mem hΦzV,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hΦzV)]
    simp only [Pi.one_apply]
    ring
  rw [setIntegral_congr_fun hV hker_in]
  let g : PhaseState n → ℝ :=
    fun w ↦ targetDensity U kineticEnergy N w * B.indicator (1 : PhaseState n → ℝ) w
  have hg_meas : StronglyMeasurable g := by
    have htd : Measurable (targetDensity U kineticEnergy N) := by
      simp only [targetDensity_def, kineticEnergy_def]
      exact (measurable_const.mul ((measurable_const.indicator hU).comp measurable_fst)).mul
        (Real.measurable_exp.comp (measurable_const.mul (measurable_snd.norm.pow_const 2)).neg)
    exact (htd.mul (measurable_const.indicator hB)).stronglyMeasurable
  have hchange : ∫ z in V, g (Φ z) = ∫ w in V, g w := by
    calc ∫ z in V, g (Φ z)
      _ = ∫ w, g w ∂(Measure.map Φ (volume.restrict V)) :=
        (integral_map hΦ_mp.measurable.aemeasurable hg_meas.aestronglyMeasurable).symm
      _ = ∫ w in V, g w := by rw [hΦ_mp.map_eq]
  change ∫ z in V, g (Φ z) = ∫ z in B, targetDensity U kineticEnergy N z
  rw [hchange, ← hzero_out (fun w ↦ B.indicator (1 : PhaseState n → ℝ) w), ← integral_indicator hB]
  congr 1 with w
  by_cases hw : w ∈ B <;> simp [hw]

/-! ### Trajectory-wise acceptance rate bounds and Sinkhorn divergence properties -/

/-- The single-step acceptance fraction lies in $[1/3, 1]$ for all phase-space states. -/
theorem stepAcceptanceFrac_bounds {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (z : PhaseState n) :
    (1 / 3 : ℝ) ≤ stepAcceptanceFrac U nHat τ m z ∧ stepAcceptanceFrac U nHat τ m z ≤ 1 := by
  classical
  let val : ℝ :=
    let q₁ := z.1 + (τ / m) • z.2
    if q₁ ∈ U then 1
    else
      let p₁ := reflectMomentum (nHat q₁) z.2
      let q₂ := q₁ + (τ / m) • p₁
      if q₂ ∈ U then (1 / 2 : ℝ) else (1 / 3 : ℝ)
  change (1 / 3 : ℝ) ≤ val ∧ val ≤ 1
  dsimp only [val]
  split_ifs <;> norm_num

/-- The trajectory-wise acceptance rate over $L > 0$ steps lies in $[1/3, 1]$ for every domain
and initial state (Section VI). -/
theorem trajectoryAcceptanceRate_bounds {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (L : ℕ) (hL : 0 < L) (z : PhaseState n) :
    (1 / 3 : ℝ) ≤ trajectoryAcceptanceRate U nHat τ m L z ∧
      trajectoryAcceptanceRate U nHat τ m L z ≤ 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hlow : (L : ℝ) * (1 / 3 : ℝ) ≤
      ∑ t ∈ Finset.range L, stepAcceptanceFrac U nHat τ m (gmcTrajectory U nHat τ m t z) := by
    calc (L : ℝ) * (1 / 3 : ℝ)
      _ = ∑ _t ∈ Finset.range L, (1 / 3 : ℝ) := by simp
      _ ≤ ∑ t ∈ Finset.range L,
          stepAcceptanceFrac U nHat τ m (gmcTrajectory U nHat τ m t z) :=
        Finset.sum_le_sum fun t _ ↦ (stepAcceptanceFrac_bounds U nHat τ m _).1
  have hhigh :
      (∑ t ∈ Finset.range L, stepAcceptanceFrac U nHat τ m (gmcTrajectory U nHat τ m t z)) ≤
        (L : ℝ) * 1 := by
    calc (∑ t ∈ Finset.range L, stepAcceptanceFrac U nHat τ m (gmcTrajectory U nHat τ m t z))
      _ ≤ ∑ _t ∈ Finset.range L, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ (stepAcceptanceFrac_bounds U nHat τ m _).2
      _ = (L : ℝ) * 1 := by simp
  refine ⟨?_, ?_⟩
  · change (1 / 3 : ℝ) ≤
      (∑ t ∈ Finset.range L,
        stepAcceptanceFrac U nHat τ m (gmcTrajectory U nHat τ m t z)) / (L : ℝ)
    rw [le_div_iff₀ hLpos]
    linarith
  · change
      (∑ t ∈ Finset.range L,
        stepAcceptanceFrac U nHat τ m (gmcTrajectory U nHat τ m t z)) / (L : ℝ) ≤ 1
    rw [div_le_iff₀ hLpos]
    linarith

end

end Papers.arxiv_2504_12374
