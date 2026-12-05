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
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Sphere Dynamics, Two-Dimensional Reduction, and Supersonic Frequencies

This module formalizes the deterministic dynamics of Galilean Monte Carlo (GMC) inside the
$n$-dimensional closed unit ball $\overline{B}(\mathbf{0}, 1)$, including:

1. **Radius preservation and rejection-free dynamics** (`sphereNormalField_norm`,
   `sphere_reflect_norm_eq`, `sphere_gmcStep_rejection_free`, `sphere_gmcStep_reflect_norm`,
   `sphere_trajectoryAcceptanceRate_ge_half`): every reflection step preserves the Euclidean
   radius $\|\mathbf{q}\|$, so the rejection branch is never invoked and the trajectory-wise
   acceptance rate satisfies $1/2 \le a \le 1$.
2. **Two-dimensional subspace confinement** (`sphere_gmcStep_mem_span`,
   `sphere_gmcTrajectory_mem_span`): all positions and momenta along a GMC trajectory remain in
   $\mathrm{span}\{\mathbf{q}(0), \mathbf{p}(0)\}$.
3. **Explicit Gram–Schmidt rotation map $\mathbf{R}$ and 2D disc projection $\mathbf{P}\mathbf{R}$**
   (`gsOrthogonalPart`, `gsNormalize`, `planarRotation`, `sphereRotationMap`, `diskProjection`,
   `pointToAngle`): explicit orthogonal rotation mapping the trajectory plane onto the
   $\hat{\mathbf{n}}_1$–$\hat{\mathbf{n}}_2$ plane and equivariance with unit-ball GMC.
4. **Supersonic oscillation frequency** (`supersonic_one_step_angle`,
   `supersonicFrequency_eq_two_div_pi_arctan`, `diagFrequency_lt_supersonicFrequency`):
   angular advance along boundary-hugging trajectories and strict inequality
   $f_{\mathrm{diag}} < f_{\mathrm{super}}$ for $0 < \sigma_p\sqrt{n} < R$.

## Main declarations

* `sphereNormalField_norm`: Unit norm of the radial normal field for $n > 0$.
* `sphere_reflect_norm_eq`: Exact radius preservation
  $\|\mathbf{q}_1 + \mathbf{p}_1\| = \|\mathbf{q}\|$.
* `sphere_gmcStep_rejection_free`: Reflected proposals remain inside the unit ball.
* `sphere_trajectoryAcceptanceRate_ge_half`: Trajectory-wise acceptance rate lies in $[1/2, 1]$.
* `sphere_gmcTrajectory_mem_span`: Confinement of trajectories to
  $\mathrm{span}\{\mathbf{q}_0, \mathbf{p}_0\}$.
* `planarRotation`, `sphereRotationMap`, `diskProjection`, `pointToAngle`: Explicit 2D
  reduction.
* `supersonic_one_step_angle`: Single-step angular advance for orthogonal velocity.
* `supersonicFrequency_eq_two_div_pi_arctan`: Formula
  $f_{\mathrm{super}} = \frac{2}{\pi}\arctan\frac{\sigma_p\sqrt{n}}{R}$.
* `diagFrequency_lt_supersonicFrequency`: Strict inequality
  $f_{\mathrm{diag}} < f_{\mathrm{super}}$.

## Source correspondence

* `arXiv:2504.12374v1` (`gmc_problems.tex`): Sections
  `sec:sphere-lossless-two-dimensional-representation` (Eq. (4)),
  `sec:dynamics-sphere-frequency-spectrum` (Eqs. (7)–(8)), `sec:discussion`, Appendix
  `sec:appendix-explicit-construction` (Eqs. (A1)–(A7)), and Appendix
  `sec:appendix-derivation-of-the-supersonic-frequency` (Eqs. (C1)–(C3)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12374

noncomputable section

/-! ### 1. Unit-Ball Normal Field, Radius Preservation & Rejection-Free Dynamics -/

/-- For positive dimension $n > 0$, the inward radial vector field $\hat{\mathbf{n}}(\mathbf{q})$
has unit Euclidean norm everywhere on $\mathbb{R}^n$. -/
theorem sphereNormalField_norm {n : ℕ} (hn : 0 < n) (q : EuclideanSpace ℝ (Fin n)) :
    ‖sphereNormalField q‖ = 1 := by
  by_cases hq : q = 0
  · subst hq
    have hzero : sphereNormalField (0 : EuclideanSpace ℝ (Fin n)) =
        -EuclideanSpace.single ⟨0, hn⟩ 1 := by
      classical
      have h₁ : sphereNormalField (0 : EuclideanSpace ℝ (Fin n)) =
          if hn' : 0 < n then -EuclideanSpace.single ⟨0, hn'⟩ 1 else 0 :=
        dite_eq_left_iff.mpr (fun h => False.elim (h rfl))
      rw [h₁]
      split_ifs
      rfl
    rw [hzero, norm_neg, PiLp.norm_single, Real.norm_eq_abs, abs_one]
  · rw [sphereNormalField_of_ne_zero hq, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg q)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

/-- Algebraic position formula after a single radial reflection at
$\mathbf{q}_1 = \mathbf{q} + \mathbf{p} \ne \mathbf{0}$:
$\mathbf{q}_1 + \mathbf{p}_1 =
\frac{2\langle \mathbf{q}, \mathbf{q}_1\rangle}{\|\mathbf{q}_1\|^2}\mathbf{q}_1 - \mathbf{q}$. -/
private lemma sphere_reflect_pos_formula {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    (hq₁ : q + p ≠ 0) :
    (q + p) + reflectMomentum (sphereNormalField (q + p)) p =
      ((2 * inner ℝ q (q + p) / ‖q + p‖ ^ 2) • (q + p)) - q := by
  set q₁ := q + p
  have hnorm_ne : ‖q₁‖ ≠ 0 := norm_ne_zero_iff.mpr hq₁
  rw [reflectMomentum_def, sphereNormalField_of_ne_zero hq₁]
  have hinner_n : inner ℝ p (-(‖q₁‖⁻¹) • q₁) = -(‖q₁‖⁻¹) * inner ℝ p q₁ := by
    rw [inner_smul_right]
  have hp_eq : p = q₁ - q := by
    simp [q₁]
  have hinner_p : inner ℝ p q₁ = ‖q₁‖ ^ 2 - inner ℝ q q₁ := by
    rw [hp_eq, inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hinner_n, smul_smul]
  have hcoeff : 2 * (-(‖q₁‖⁻¹) * inner ℝ p q₁) * -(‖q₁‖⁻¹) =
      2 - 2 * inner ℝ q q₁ / ‖q₁‖ ^ 2 := by
    rw [hinner_p]
    field_simp [hnorm_ne]
  rw [hcoeff, sub_smul]
  calc
    q₁ + (p - ((2 : ℝ) • q₁ - (2 * inner ℝ q q₁ / ‖q₁‖ ^ 2) • q₁))
      = (q + p) + (p - ((2 : ℝ) • q₁ - (2 * inner ℝ q q₁ / ‖q₁‖ ^ 2) • q₁)) := rfl
    _ = ((2 * inner ℝ q q₁ / ‖q₁‖ ^ 2) • q₁) - q := by module

/-- Exact radius preservation under specular reflection at the unit sphere normal field:
for $\mathbf{q}_1 = \mathbf{q} + \mathbf{p} \ne \mathbf{0}$ and
$\mathbf{p}_1 = \mathbf{p} -
2\langle \mathbf{p}, \hat{\mathbf{n}}(\mathbf{q}_1)\rangle\hat{\mathbf{n}}(\mathbf{q}_1)$,
we have $\|\mathbf{q}_1 + \mathbf{p}_1\| = \|\mathbf{q}\|$. -/
theorem sphere_reflect_norm_eq {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)} (hq₁ : q + p ≠ 0) :
    ‖(q + p) + reflectMomentum (sphereNormalField (q + p)) p‖ = ‖q‖ := by
  set q₁ := q + p
  rw [sphere_reflect_pos_formula hq₁]
  set c : ℝ := 2 * inner ℝ q q₁ / ‖q₁‖ ^ 2
  have hsq : ‖c • q₁ - q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [real_inner_comm q q₁]
    by_cases hnorm : ‖q₁‖ = 0
    · simp [c, hnorm]
    · have hcancel : (|c| * ‖q₁‖) ^ 2 - 2 * (c * inner ℝ q q₁) = 0 := by
        rw [mul_pow, sq_abs]
        dsimp [c]
        field_simp [hnorm]
        ring
      linarith
  have hnonneg₁ : 0 ≤ ‖c • q₁ - q‖ := norm_nonneg _
  have hnonneg₂ : 0 ≤ ‖q‖ := norm_nonneg _
  nlinarith

/-- Rejection-free property in the unit ball: whenever $\mathbf{q} \in \overline{B}(\mathbf{0}, 1)$
and the forward step $\mathbf{q}_1 = \mathbf{q} + \mathbf{p}$ exits the unit ball, the reflected
proposal $\mathbf{q}_2 = \mathbf{q}_1 + \mathbf{p}_1$ necessarily lies inside the unit ball. -/
theorem sphere_gmcStep_rejection_free {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ unitBallDomain n) (hq₁ : q + p ∉ unitBallDomain n) :
    (q + p) + reflectMomentum (sphereNormalField (q + p)) p ∈ unitBallDomain n := by
  rw [mem_unitBallDomain_iff] at hq hq₁ ⊢
  have hne : q + p ≠ 0 := by
    intro h0
    apply hq₁
    simp [h0]
  rw [sphere_reflect_norm_eq hne]
  exact hq

/-- Every single GMC step in the unit ball with $\tau = m = 1$ keeps the position inside
$\overline{B}(\mathbf{0}, 1)$. -/
theorem sphere_gmcStep_mem_unitBall {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ unitBallDomain n) :
    (gmcStep (unitBallDomain n) sphereNormalField 1 1 (q, p)).1 ∈ unitBallDomain n := by
  classical
  rw [gmcStep_def]
  simp only [div_one, one_smul]
  split_ifs with hq₁ hq₂
  · exact hq₁
  · exact hq₂
  · exact False.elim (hq₂ (sphere_gmcStep_rejection_free hq hq₁))

/-- Every single GMC step in the unit ball with $\tau = m = 1$ preserves
$\|\mathbf{q}\| \le 1$. -/
theorem sphere_gmcStep_norm_le_one {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ unitBallDomain n) :
    ‖(gmcStep (unitBallDomain n) sphereNormalField 1 1 (q, p)).1‖ ≤ 1 :=
  mem_unitBallDomain_iff.mp (sphere_gmcStep_mem_unitBall hq)

/-- Whenever a GMC step in the unit ball reflects
($\mathbf{q} + \mathbf{p} \notin \overline{B}(\mathbf{0}, 1)$),
the updated position has the exact same Euclidean radius $\|\mathbf{q}\|$ as the initial
position. -/
theorem sphere_gmcStep_reflect_norm {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ unitBallDomain n) (hq₁ : q + p ∉ unitBallDomain n) :
    ‖(gmcStep (unitBallDomain n) sphereNormalField 1 1 (q, p)).1‖ = ‖q‖ := by
  classical
  rw [gmcStep_def]
  simp only [div_one, one_smul, hq₁, ↓reduceIte]
  have hq₂ : (q + p) + reflectMomentum (sphereNormalField (q + p)) p ∈ unitBallDomain n :=
    sphere_gmcStep_rejection_free hq hq₁
  simp only [hq₂, ↓reduceIte]
  have hne : q + p ≠ 0 := by
    intro h0
    apply hq₁
    simp [h0]
  exact sphere_reflect_norm_eq hne

/-- Every $L$-step GMC trajectory starting in $\overline{B}(\mathbf{0}, 1)$ remains inside
$\overline{B}(\mathbf{0}, 1)$. -/
theorem sphere_gmcTrajectory_mem_unitBall {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ unitBallDomain n) (L : ℕ) :
    (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 L (q, p)).1 ∈ unitBallDomain n := by
  induction L with
  | zero => exact hq
  | succ L ih =>
    rw [gmcTrajectory_succ]
    exact sphere_gmcStep_mem_unitBall ih

/-- Every $L$-step GMC trajectory starting in $\overline{B}(\mathbf{0}, 1)$ satisfies
$\|\mathbf{q}(L)\| \le 1$. -/
theorem sphere_gmcTrajectory_norm_le_one {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ unitBallDomain n) (L : ℕ) :
    ‖(gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 L (q, p)).1‖ ≤ 1 :=
  mem_unitBallDomain_iff.mp (sphere_gmcTrajectory_mem_unitBall hq L)

/-- If every step $t < L$ along a unit-ball GMC trajectory reflects at the boundary, then the
position radius is invariant across the entire trajectory:
$\|\mathbf{q}(L)\| = \|\mathbf{q}(0)\|$. -/
theorem sphere_gmcTrajectory_reflect_norm {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ unitBallDomain n) (L : ℕ)
    (hrefl : ∀ t < L,
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p)).1 +
        (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p)).2 ∉
          unitBallDomain n) :
    ‖(gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 L (q, p)).1‖ = ‖q‖ := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [gmcTrajectory_succ]
    have hmem : (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 L (q, p)).1 ∈
        unitBallDomain n := sphere_gmcTrajectory_mem_unitBall hq L
    rw [sphere_gmcStep_reflect_norm hmem (hrefl L (Nat.lt_succ_self L))]
    exact ih (fun t ht => hrefl t (Nat.lt_succ_of_lt ht))

/-- Exact per-step acceptance fraction formula in the unit ball: $1$ on a forward step and $1/2$
on a reflection step (the $1/3$ rejection branch never occurs). -/
private lemma sphere_stepAcceptanceFrac_eq_ite {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ unitBallDomain n) :
    stepAcceptanceFrac (unitBallDomain n) sphereNormalField 1 1 (q, p) =
      @ite ℝ (q + p ∈ unitBallDomain n) (Classical.propDecidable _) (1 : ℝ) (1 / 2 : ℝ) := by
  classical
  change (let q₁ := q + (1 / 1 : ℝ) • p
    if q₁ ∈ unitBallDomain n then (1 : ℝ)
    else
      let p₁ := reflectMomentum (sphereNormalField q₁) p
      let q₂ := q₁ + (1 / 1 : ℝ) • p₁
      if q₂ ∈ unitBallDomain n then (1 / 2 : ℝ) else (1 / 3 : ℝ)) = _
  dsimp only
  simp only [div_one, one_smul]
  split_ifs with hq₁ hq₂
  · rfl
  · rfl
  · exact False.elim (hq₂ (sphere_gmcStep_rejection_free hq hq₁))

/-- Because GMC in the unit ball is rejection free, every single-step acceptance fraction is at
least $1/2$. -/
theorem sphere_stepAcceptanceFrac_ge_half {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ unitBallDomain n) :
    (1 / 2 : ℝ) ≤ stepAcceptanceFrac (unitBallDomain n) sphereNormalField 1 1 (q, p) := by
  rw [sphere_stepAcceptanceFrac_eq_ite hq]
  split_ifs <;> norm_num

/-- Every single-step acceptance fraction in the unit ball is at most $1$. -/
theorem sphere_stepAcceptanceFrac_le_one {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)} :
    stepAcceptanceFrac (unitBallDomain n) sphereNormalField 1 1 (q, p) ≤ 1 := by
  classical
  change (let q₁ := q + (1 / 1 : ℝ) • p
    if q₁ ∈ unitBallDomain n then (1 : ℝ)
    else
      let p₁ := reflectMomentum (sphereNormalField q₁) p
      let q₂ := q₁ + (1 / 1 : ℝ) • p₁
      if q₂ ∈ unitBallDomain n then (1 / 2 : ℝ) else (1 / 3 : ℝ)) ≤ 1
  dsimp only
  split_ifs <;> norm_num

/-- Lower bound on the trajectory-wise acceptance rate in the unit ball (Section VI):
for $\mathbf{q} \in \overline{B}(\mathbf{0}, 1)$ and $L > 0$, the acceptance rate is at least
$1/2$. -/
theorem sphere_trajectoryAcceptanceRate_ge_half {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ unitBallDomain n) {L : ℕ} (hL : 0 < L) :
    (1 / 2 : ℝ) ≤ trajectoryAcceptanceRate (unitBallDomain n) sphereNormalField 1 1 L (q, p) := by
  change (1 / 2 : ℝ) ≤
    (∑ t ∈ Finset.range L, stepAcceptanceFrac (unitBallDomain n) sphereNormalField 1 1
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p))) / (L : ℝ)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [le_div_iff₀ hLpos]
  have hsum : (∑ _t ∈ Finset.range L, (1 / 2 : ℝ)) ≤
      ∑ t ∈ Finset.range L, stepAcceptanceFrac (unitBallDomain n) sphereNormalField 1 1
        (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    exact sphere_stepAcceptanceFrac_ge_half (sphere_gmcTrajectory_mem_unitBall hq t)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  linarith

/-- Upper bound on the trajectory-wise acceptance rate in the unit ball: for $L > 0$, the
acceptance rate is at most $1$. -/
theorem sphere_trajectoryAcceptanceRate_le_one {n : ℕ} {q p : EuclideanSpace ℝ (Fin n)}
    {L : ℕ} (hL : 0 < L) :
    trajectoryAcceptanceRate (unitBallDomain n) sphereNormalField 1 1 L (q, p) ≤ 1 := by
  change (∑ t ∈ Finset.range L, stepAcceptanceFrac (unitBallDomain n) sphereNormalField 1 1
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p))) / (L : ℝ) ≤ 1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [div_le_iff₀ hLpos, one_mul]
  have hsum : (∑ t ∈ Finset.range L, stepAcceptanceFrac (unitBallDomain n) sphereNormalField 1 1
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p))) ≤
      ∑ _t ∈ Finset.range L, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ => sphere_stepAcceptanceFrac_le_one
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  exact hsum

/-- Limiting boundary-hugging acceptance rate: when every step $t < L$ reflects at the unit sphere,
the trajectory-wise acceptance rate equals $1/2$. -/
theorem sphere_trajectoryAcceptanceRate_eq_half_of_all_reflect {n : ℕ}
    {q p : EuclideanSpace ℝ (Fin n)} (hq : q ∈ unitBallDomain n) {L : ℕ} (hL : 0 < L)
    (hrefl : ∀ t < L,
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p)).1 +
        (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p)).2 ∉
          unitBallDomain n) :
    trajectoryAcceptanceRate (unitBallDomain n) sphereNormalField 1 1 L (q, p) = 1 / 2 := by
  classical
  change (∑ t ∈ Finset.range L, stepAcceptanceFrac (unitBallDomain n) sphereNormalField 1 1
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p))) / (L : ℝ) = 1 / 2
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hsum : (∑ t ∈ Finset.range L, stepAcceptanceFrac (unitBallDomain n) sphereNormalField 1 1
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p))) =
      ∑ _t ∈ Finset.range L, (1 / 2 : ℝ) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [sphere_stepAcceptanceFrac_eq_ite (sphere_gmcTrajectory_mem_unitBall hq t),
      ite_eq_right_iff.mpr (fun h => False.elim (hrefl t (Finset.mem_range.mp ht) h))]
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hLne]

/-- Limiting small-step acceptance rate: when every step $t < L$ stays inside the unit ball
without reflecting, the trajectory-wise acceptance rate equals $1$. -/
theorem sphere_trajectoryAcceptanceRate_eq_one_of_all_forward {n : ℕ}
    {q p : EuclideanSpace ℝ (Fin n)} (hq : q ∈ unitBallDomain n) {L : ℕ} (hL : 0 < L)
    (hfwd : ∀ t < L,
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p)).1 +
        (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p)).2 ∈
          unitBallDomain n) :
    trajectoryAcceptanceRate (unitBallDomain n) sphereNormalField 1 1 L (q, p) = 1 := by
  classical
  change (∑ t ∈ Finset.range L, stepAcceptanceFrac (unitBallDomain n) sphereNormalField 1 1
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p))) / (L : ℝ) = 1
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hsum : (∑ t ∈ Finset.range L, stepAcceptanceFrac (unitBallDomain n) sphereNormalField 1 1
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p))) =
      ∑ _t ∈ Finset.range L, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [sphere_stepAcceptanceFrac_eq_ite (sphere_gmcTrajectory_mem_unitBall hq t),
      ite_eq_left_iff.mpr (fun h => False.elim (h (hfwd t (Finset.mem_range.mp ht))))]
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact div_self hLne

/-! ### 2. Two-Dimensional Subspace Confinement -/

/-- Single-step subspace confinement: if $\mathbf{q}$ and $\mathbf{p}$ lie in
$\mathrm{span}\{\mathbf{q}_0, \mathbf{p}_0\}$, then both the updated position and updated momentum
under unit-ball GMC remain in $\mathrm{span}\{\mathbf{q}_0, \mathbf{p}_0\}$. -/
theorem sphere_gmcStep_mem_span {n : ℕ} {q₀ p₀ q p : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ Submodule.span ℝ ({q₀, p₀} : Set (EuclideanSpace ℝ (Fin n))))
    (hp : p ∈ Submodule.span ℝ ({q₀, p₀} : Set (EuclideanSpace ℝ (Fin n)))) :
    (gmcStep (unitBallDomain n) sphereNormalField 1 1 (q, p)).1 ∈
        Submodule.span ℝ ({q₀, p₀} : Set (EuclideanSpace ℝ (Fin n))) ∧
      (gmcStep (unitBallDomain n) sphereNormalField 1 1 (q, p)).2 ∈
        Submodule.span ℝ ({q₀, p₀} : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  set S := Submodule.span ℝ ({q₀, p₀} : Set (EuclideanSpace ℝ (Fin n)))
  rw [gmcStep_def]
  simp only [div_one, one_smul]
  have hq₁ : q + p ∈ S := S.add_mem hq hp
  split_ifs with hmem₁ hmem₂
  · exact ⟨hq₁, hp⟩
  · have hne : q + p ≠ 0 := by
      intro h0
      apply hmem₁
      simp [h0]
    have hn : sphereNormalField (q + p) ∈ S := by
      rw [sphereNormalField_of_ne_zero hne]
      exact S.smul_mem _ hq₁
    have hp₁ : reflectMomentum (sphereNormalField (q + p)) p ∈ S := by
      rw [reflectMomentum_def]
      exact S.sub_mem hp (S.smul_mem _ hn)
    exact ⟨S.add_mem hq₁ hp₁, hp₁⟩
  · exact ⟨hq, S.neg_mem hp⟩

/-- Multi-step subspace confinement: for every $t \in \mathbb{N}$, both $\mathbf{q}(t)$ and
$\mathbf{p}(t)$ along a unit-ball GMC trajectory initialized at $(\mathbf{q}_0, \mathbf{p}_0)$ lie
in $\mathrm{span}\{\mathbf{q}_0, \mathbf{p}_0\}$. -/
theorem sphere_gmcTrajectory_mem_span {n : ℕ} (q₀ p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q₀, p₀)).1 ∈
        Submodule.span ℝ ({q₀, p₀} : Set (EuclideanSpace ℝ (Fin n))) ∧
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q₀, p₀)).2 ∈
        Submodule.span ℝ ({q₀, p₀} : Set (EuclideanSpace ℝ (Fin n))) := by
  induction t with
  | zero =>
    exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
  | succ t ih =>
    rw [gmcTrajectory_succ]
    exact sphere_gmcStep_mem_span ih.1 ih.2

/-! ### 3. Explicit Rotation Map $\mathbf{R}$ & 2D Disc Projection $\mathbf{P}\mathbf{R}$ -/

/-- Gram–Schmidt orthogonal projection of $\mathbf{v}$ onto $\mathbf{u}^\perp$:
$(\mathbf{1} - \mathbf{u}\mathbf{u}^\top)\mathbf{v} =
\mathbf{v} - \langle\mathbf{u}, \mathbf{v}\rangle\mathbf{u}$. -/
@[expose] def gsOrthogonalPart {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  v - inner ℝ u v • u

/-- Unapplied definitional equation for `gsOrthogonalPart`. -/
theorem gsOrthogonalPart_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    gsOrthogonalPart u v = v - inner ℝ u v • u :=
  rfl

/-- Unit normalization $\hat{\mathbf{v}} = \|\mathbf{v}\|^{-1}\mathbf{v}$ of a vector. -/
@[expose] def gsNormalize {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (‖v‖⁻¹) • v

/-- Unapplied definitional equation for `gsNormalize`. -/
theorem gsNormalize_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    gsNormalize v = (‖v‖⁻¹) • v :=
  rfl

private lemma inner_gsOrthogonalPart_self {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (gsOrthogonalPart u v) = 0 := by
  rw [gsOrthogonalPart_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

private lemma norm_gsNormalize {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ‖gsNormalize v‖ = 1 := by
  rw [gsNormalize_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Planar rotation operator $\mathbf{r}(\psi)$ in the $\hat{\mathbf{n}}_2$–$\hat{\mathbf{b}}$
plane acting as the identity on the orthogonal complement (Appendix A Eq. (A2)):
$\mathbf{r}(\psi)\mathbf{x} = \mathbf{x} +
\sin\psi(\langle\hat{\mathbf{n}}_2,\mathbf{x}\rangle\hat{\mathbf{b}} -
\langle\hat{\mathbf{b}},\mathbf{x}\rangle\hat{\mathbf{n}}_2) +
(\cos\psi - 1)(\langle\hat{\mathbf{b}},\mathbf{x}\rangle\hat{\mathbf{b}} +
\langle\hat{\mathbf{n}}_2,\mathbf{x}\rangle\hat{\mathbf{n}}_2)$. -/
@[expose] def planarRotation {n : ℕ} (n₂ b : EuclideanSpace ℝ (Fin n)) (ψ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + Real.sin ψ • (inner ℝ n₂ x • b - inner ℝ b x • n₂) +
    (Real.cos ψ - 1) • (inner ℝ b x • b + inner ℝ n₂ x • n₂)

/-- Unapplied definitional equation for `planarRotation`. -/
theorem planarRotation_def {n : ℕ} (n₂ b : EuclideanSpace ℝ (Fin n)) (ψ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    planarRotation n₂ b ψ x =
      x + Real.sin ψ • (inner ℝ n₂ x • b - inner ℝ b x • n₂) +
        (Real.cos ψ - 1) • (inner ℝ b x • b + inner ℝ n₂ x • n₂) :=
  rfl

private lemma planarRotation_add {n : ℕ} (n₂ b : EuclideanSpace ℝ (Fin n)) (ψ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    planarRotation n₂ b ψ (x + y) = planarRotation n₂ b ψ x + planarRotation n₂ b ψ y := by
  simp only [planarRotation_def, inner_add_right]
  module

private lemma planarRotation_smul {n : ℕ} (n₂ b : EuclideanSpace ℝ (Fin n)) (ψ c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    planarRotation n₂ b ψ (c • x) = c • planarRotation n₂ b ψ x := by
  simp only [planarRotation_def, inner_smul_right]
  module

private lemma planarRotation_decomp {n : ℕ} (n₂ b : EuclideanSpace ℝ (Fin n)) (ψ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    planarRotation n₂ b ψ x =
      (x - inner ℝ n₂ x • n₂ - inner ℝ b x • b) +
        (inner ℝ n₂ x * Real.cos ψ - inner ℝ b x * Real.sin ψ) • n₂ +
        (inner ℝ n₂ x * Real.sin ψ + inner ℝ b x * Real.cos ψ) • b := by
  simp only [planarRotation_def]
  module

/-- Orthogonality of `planarRotation`: when $\hat{\mathbf{n}}_2$ and $\hat{\mathbf{b}}$ are
orthonormal, $\mathbf{r}(\psi)$ preserves Euclidean inner products. -/
theorem planarRotation_inner {n : ℕ} {n₂ b : EuclideanSpace ℝ (Fin n)}
    (hn₂ : ‖n₂‖ = 1) (hb : ‖b‖ = 1) (horth : inner ℝ n₂ b = 0)
    (ψ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (planarRotation n₂ b ψ x) (planarRotation n₂ b ψ y) = inner ℝ x y := by
  have hn₂n₂ : inner ℝ n₂ n₂ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hbn₂ : inner ℝ b n₂ = 0 := by rw [real_inner_comm, horth]
  have horth_decomp : ∀ z : EuclideanSpace ℝ (Fin n),
      inner ℝ n₂ (z - inner ℝ n₂ z • n₂ - inner ℝ b z • b) = 0 ∧
        inner ℝ b (z - inner ℝ n₂ z • n₂ - inner ℝ b z • b) = 0 := by
    intro z
    constructor
    · simp only [inner_sub_right, inner_smul_right, hn₂n₂, horth]
      ring
    · simp only [inner_sub_right, inner_smul_right, hbn₂, hbb]
      ring
  have hinner_orth_pair : ∀ (z₁ z₂ : EuclideanSpace ℝ (Fin n)) (a₁ b₁ a₂ b₂ : ℝ),
      inner ℝ n₂ z₁ = 0 → inner ℝ b z₁ = 0 → inner ℝ n₂ z₂ = 0 → inner ℝ b z₂ = 0 →
      inner ℝ (z₁ + a₁ • n₂ + b₁ • b) (z₂ + a₂ • n₂ + b₂ • b) =
        inner ℝ z₁ z₂ + a₁ * a₂ + b₁ * b₂ := by
    intro z₁ z₂ a₁ b₁ a₂ b₂ h1 h2 h3 h4
    have h1' : inner ℝ z₁ n₂ = 0 := by rw [real_inner_comm, h1]
    have h2' : inner ℝ z₁ b = 0 := by rw [real_inner_comm, h2]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h3, h4, h1', h2', hn₂n₂, hbb, horth, hbn₂]
    ring
  obtain ⟨hx1, hx2⟩ := horth_decomp x
  obtain ⟨hy1, hy2⟩ := horth_decomp y
  have hx_eq : x = (x - inner ℝ n₂ x • n₂ - inner ℝ b x • b) +
      inner ℝ n₂ x • n₂ + inner ℝ b x • b := by abel
  have hy_eq : y = (y - inner ℝ n₂ y • n₂ - inner ℝ b y • b) +
      inner ℝ n₂ y • n₂ + inner ℝ b y • b := by abel
  rw [planarRotation_decomp, planarRotation_decomp,
    hinner_orth_pair _ _ _ _ _ _ hx1 hx2 hy1 hy2]
  conv_rhs => rw [hx_eq, hy_eq, hinner_orth_pair _ _ _ _ _ _ hx1 hx2 hy1 hy2]
  have htrig : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
  calc
    inner ℝ (x - inner ℝ n₂ x • n₂ - inner ℝ b x • b)
        (y - inner ℝ n₂ y • n₂ - inner ℝ b y • b) +
      (inner ℝ n₂ x * Real.cos ψ - inner ℝ b x * Real.sin ψ) *
        (inner ℝ n₂ y * Real.cos ψ - inner ℝ b y * Real.sin ψ) +
      (inner ℝ n₂ x * Real.sin ψ + inner ℝ b x * Real.cos ψ) *
        (inner ℝ n₂ y * Real.sin ψ + inner ℝ b y * Real.cos ψ)
      = inner ℝ (x - inner ℝ n₂ x • n₂ - inner ℝ b x • b)
          (y - inner ℝ n₂ y • n₂ - inner ℝ b y • b) +
        (inner ℝ n₂ x * inner ℝ n₂ y + inner ℝ b x * inner ℝ b y) *
          (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
    _ = inner ℝ (x - inner ℝ n₂ x • n₂ - inner ℝ b x • b)
          (y - inner ℝ n₂ y • n₂ - inner ℝ b y • b) +
        inner ℝ n₂ x * inner ℝ n₂ y + inner ℝ b x * inner ℝ b y := by
      rw [htrig]
      ring

/-- Norm preservation of `planarRotation` for orthonormal $\hat{\mathbf{n}}_2$ and
$\hat{\mathbf{b}}$. -/
theorem planarRotation_norm {n : ℕ} {n₂ b : EuclideanSpace ℝ (Fin n)}
    (hn₂ : ‖n₂‖ = 1) (hb : ‖b‖ = 1) (horth : inner ℝ n₂ b = 0)
    (ψ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖planarRotation n₂ b ψ x‖ = ‖x‖ := by
  have hsq : ‖planarRotation n₂ b ψ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact planarRotation_inner hn₂ hb horth ψ x x
  have hnonneg₁ : 0 ≤ ‖planarRotation n₂ b ψ x‖ := norm_nonneg _
  have hnonneg₂ : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

/-- Any vector orthogonal to both $\hat{\mathbf{n}}_2$ and $\hat{\mathbf{b}}$ is fixed by
`planarRotation n₂ b ψ`. -/
theorem planarRotation_fix_of_orth {n : ℕ} {n₂ b x : EuclideanSpace ℝ (Fin n)}
    (hn₂x : inner ℝ n₂ x = 0) (hbx : inner ℝ b x = 0) (ψ : ℝ) :
    planarRotation n₂ b ψ x = x := by
  simp [planarRotation_def, hn₂x, hbx]

private def sphereRotationAngle {n : ℕ} (n₂ p₀ aHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let c := inner ℝ n₂ aHat
  if 0 ≤ inner ℝ p₀ n₂ then -Real.arccos c else Real.arccos (-c)

/-- Explicit rotation map $\mathbf{R}$ from Appendix A Eqs. (A3)–(A4) rotating the plane spanned
by $\hat{\mathbf{n}}_1$ and $\mathbf{p}_0$ onto the $\hat{\mathbf{n}}_1$–$\hat{\mathbf{n}}_2$
plane while fixing $\hat{\mathbf{n}}_1$ and mapping $\hat{\mathbf{a}}$ to
$\mathrm{sgn}(\mathbf{p}_0 \cdot \hat{\mathbf{n}}_2)\hat{\mathbf{n}}_2$. -/
def sphereRotationMap {n : ℕ} (n₁ n₂ p₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := by
  classical
  let a := gsOrthogonalPart n₁ p₀
  exact if ha : a = 0 then id
  else
    let aHat := gsNormalize a
    let b := gsOrthogonalPart n₂ aHat
    if hb : b = 0 then id
    else
      let bHat := gsNormalize b
      planarRotation n₂ bHat (sphereRotationAngle n₂ p₀ aHat)

/-- Unapplied definitional equation for `sphereRotationMap`. -/
theorem sphereRotationMap_def {n : ℕ} (n₁ n₂ p₀ : EuclideanSpace ℝ (Fin n)) :
    sphereRotationMap n₁ n₂ p₀ = by
      classical
      let a := gsOrthogonalPart n₁ p₀
      exact if _ha : a = 0 then id
      else
        let aHat := gsNormalize a
        let b := gsOrthogonalPart n₂ aHat
        if _hb : b = 0 then id
        else
          let bHat := gsNormalize b
          let c := inner ℝ n₂ aHat
          let ψ := if 0 ≤ inner ℝ p₀ n₂ then -Real.arccos c else Real.arccos (-c)
          planarRotation n₂ bHat ψ := by
  simp [sphereRotationMap, sphereRotationAngle]

private lemma sphereRotationMap_add {n : ℕ} (n₁ n₂ p₀ x y : EuclideanSpace ℝ (Fin n)) :
    sphereRotationMap n₁ n₂ p₀ (x + y) =
      sphereRotationMap n₁ n₂ p₀ x + sphereRotationMap n₁ n₂ p₀ y := by
  classical
  dsimp only [sphereRotationMap]
  split_ifs
  · rfl
  · rfl
  · exact planarRotation_add _ _ _ x y

private lemma sphereRotationMap_smul {n : ℕ} (n₁ n₂ p₀ : EuclideanSpace ℝ (Fin n))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sphereRotationMap n₁ n₂ p₀ (c • x) = c • sphereRotationMap n₁ n₂ p₀ x := by
  classical
  dsimp only [sphereRotationMap]
  split_ifs
  · rfl
  · rfl
  · exact planarRotation_smul _ _ _ c x

/-- Orthogonality of $\mathbf{R}$: for orthonormal $\hat{\mathbf{n}}_1, \hat{\mathbf{n}}_2$,
`sphereRotationMap n₁ n₂ p₀` preserves Euclidean inner products. -/
theorem sphereRotationMap_inner {n : ℕ} {n₁ n₂ p₀ : EuclideanSpace ℝ (Fin n)}
    (hn₂ : ‖n₂‖ = 1) (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (sphereRotationMap n₁ n₂ p₀ x) (sphereRotationMap n₁ n₂ p₀ y) = inner ℝ x y := by
  classical
  dsimp only [sphereRotationMap]
  split_ifs with _ha hb
  · rfl
  · rfl
  · have horth_b : inner ℝ n₂ (gsNormalize (gsOrthogonalPart n₂
        (gsNormalize (gsOrthogonalPart n₁ p₀)))) = 0 := by
      rw [gsNormalize_def, inner_smul_right, inner_gsOrthogonalPart_self hn₂ _, mul_zero]
    exact planarRotation_inner hn₂ (norm_gsNormalize hb) horth_b _ x y

/-- Norm preservation of $\mathbf{R}$: `sphereRotationMap n₁ n₂ p₀` is an isometry for any unit
vector $\hat{\mathbf{n}}_2$. -/
theorem sphereRotationMap_norm {n : ℕ} {n₁ n₂ p₀ : EuclideanSpace ℝ (Fin n)}
    (hn₂ : ‖n₂‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖sphereRotationMap n₁ n₂ p₀ x‖ = ‖x‖ := by
  classical
  dsimp only [sphereRotationMap]
  split_ifs with _ha hb
  · rfl
  · rfl
  · have horth_b : inner ℝ n₂ (gsNormalize (gsOrthogonalPart n₂
        (gsNormalize (gsOrthogonalPart n₁ p₀)))) = 0 := by
      rw [gsNormalize_def, inner_smul_right, inner_gsOrthogonalPart_self hn₂ _, mul_zero]
    exact planarRotation_norm hn₂ (norm_gsNormalize hb) horth_b _ x

/-- Axis invariance of $\mathbf{R}$: for orthonormal $\hat{\mathbf{n}}_1, \hat{\mathbf{n}}_2$,
`sphereRotationMap n₁ n₂ p₀ n₁ = n₁`. -/
theorem sphereRotationMap_fix_n₁ {n : ℕ} {n₁ n₂ p₀ : EuclideanSpace ℝ (Fin n)}
    (hn₁ : ‖n₁‖ = 1) (horth : inner ℝ n₁ n₂ = 0) :
    sphereRotationMap n₁ n₂ p₀ n₁ = n₁ := by
  classical
  dsimp only [sphereRotationMap]
  split_ifs
  · rfl
  · rfl
  · refine planarRotation_fix_of_orth (by rw [real_inner_comm, horth]) ?_ _
    have hn₁_aHat : inner ℝ n₁ (gsNormalize (gsOrthogonalPart n₁ p₀)) = 0 := by
      rw [gsNormalize_def, inner_smul_right, inner_gsOrthogonalPart_self hn₁ p₀, mul_zero]
    rw [gsNormalize_def, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm n₁ (gsOrthogonalPart n₂ (gsNormalize (gsOrthogonalPart n₁ p₀))),
      gsOrthogonalPart_def, inner_sub_right, inner_smul_right, hn₁_aHat, horth]
    ring

/-- Action of $\mathbf{R}$ on the Gram–Schmidt unit vector $\hat{\mathbf{a}}$ (Appendix A
Eq. (A3)): when $\mathbf{a} \ne \mathbf{0}$ and $\mathbf{p}_0 \cdot \hat{\mathbf{n}}_2 \ne 0$,
$\mathbf{R}\hat{\mathbf{a}} =
\mathrm{sgn}(\mathbf{p}_0 \cdot \hat{\mathbf{n}}_2)\hat{\mathbf{n}}_2$. -/
theorem sphereRotationMap_aHat {n : ℕ} {n₁ n₂ p₀ : EuclideanSpace ℝ (Fin n)}
    (hn₂ : ‖n₂‖ = 1) (horth : inner ℝ n₁ n₂ = 0)
    (ha : gsOrthogonalPart n₁ p₀ ≠ 0) (hp₀ : inner ℝ p₀ n₂ ≠ 0) :
    sphereRotationMap n₁ n₂ p₀ (gsNormalize (gsOrthogonalPart n₁ p₀)) =
      ((SignType.sign (inner ℝ p₀ n₂) : ℝ)) • n₂ := by
  classical
  set a := gsOrthogonalPart n₁ p₀
  set aHat := gsNormalize a
  have haHat_norm : ‖aHat‖ = 1 := norm_gsNormalize ha
  have hn₂n₂ : inner ℝ n₂ n₂ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
  have haHat_n₂_rel : inner ℝ p₀ n₂ = ‖a‖ * inner ℝ n₂ aHat := by
    have hp_decomp : p₀ = inner ℝ n₁ p₀ • n₁ + a := by
      simp [a, gsOrthogonalPart_def]
    rw [hp_decomp, inner_add_left, inner_smul_left, RCLike.conj_to_real, horth, mul_zero, zero_add]
    dsimp [aHat]
    rw [real_inner_comm n₂ a, gsNormalize_def, inner_smul_right]
    have hnorm_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    field_simp [hnorm_ne]
  rw [sphereRotationMap_def]
  dsimp only
  rw [dite_eq_right_iff.mpr (fun h => False.elim (ha h))]
  set b := gsOrthogonalPart n₂ aHat
  set c := inner ℝ n₂ aHat
  have hc_abs : |c| ≤ 1 := by
    calc
      |inner ℝ n₂ aHat| ≤ ‖n₂‖ * ‖aHat‖ := abs_real_inner_le_norm n₂ aHat
      _ = 1 := by rw [hn₂, haHat_norm, mul_one]
  have hc_lower : -1 ≤ c := (abs_le.mp hc_abs).1
  have hc_upper : c ≤ 1 := (abs_le.mp hc_abs).2
  have hb_norm_sq : ‖b‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [b, c, gsOrthogonalPart_def, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hn₂n₂]
    rw [real_inner_self_eq_norm_sq, haHat_norm, real_inner_comm aHat n₂]
    ring
  by_cases hb : b = 0
  · rw [dite_eq_left_iff.mpr (fun h => False.elim (h hb))]
    have hc_sq : c ^ 2 = 1 := by
      have h0 : ‖b‖ = 0 := by simp [hb]
      rw [h0] at hb_norm_sq
      linarith
    have hcases : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc_sq
    have haHat_eq : aHat = c • n₂ := sub_eq_zero.mp hb
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rcases hcases with hc1 | hcm1
    · have hp_pos : 0 < inner ℝ p₀ n₂ := by
        rw [haHat_n₂_rel, hc1, mul_one]
        exact ha_pos
      rw [sign_pos hp_pos, SignType.coe_one, haHat_eq, hc1]
      rfl
    · have hp_neg : inner ℝ p₀ n₂ < 0 := by
        rw [haHat_n₂_rel, hcm1]
        nlinarith
      rw [sign_neg hp_neg, SignType.coe_neg_one, haHat_eq, hcm1]
      rfl
  · rw [dite_eq_right_iff.mpr (fun h => False.elim (hb h))]
    set bHat := gsNormalize b
    set s := inner ℝ bHat aHat
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hb_ne : ‖b‖ ≠ 0 := ne_of_gt hb_pos
    have hs_eq : s = ‖b‖ := by
      dsimp [s, bHat]
      rw [gsNormalize_def, inner_smul_left, RCLike.conj_to_real]
      have hba : inner ℝ b aHat = ‖b‖ ^ 2 := by
        have horth_b : inner ℝ b n₂ = 0 := by
          rw [real_inner_comm]
          exact inner_gsOrthogonalPart_self hn₂ aHat
        have ha_split : aHat = b + c • n₂ := by
          simp [b, c, gsOrthogonalPart_def]
        conv_lhs => rw [ha_split]
        rw [inner_add_right, inner_smul_right, horth_b, real_inner_self_eq_norm_sq]
        ring
      rw [hba]
      field_simp [hb_ne]
    have hsqrt_c : Real.sqrt (1 - c ^ 2) = s := by
      rw [← hb_norm_sq, Real.sqrt_sq (le_of_lt hb_pos), hs_eq]
    have haHat_decomp : aHat = c • n₂ + s • bHat := by
      have hb_eq : b = ‖b‖ • bHat := by
        dsimp [bHat]
        rw [gsNormalize_def, smul_smul, mul_inv_cancel₀ hb_ne, one_smul]
      have ha_split : aHat = c • n₂ + b := by
        simp [b, c, gsOrthogonalPart_def]
      rw [ha_split, hb_eq, hs_eq]
    have hinner_n₂ : inner ℝ n₂ aHat = c := rfl
    have hinner_bHat : inner ℝ bHat aHat = s := rfl
    have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
      rw [hs_eq]
      linarith
    by_cases hp_nonneg : 0 ≤ inner ℝ p₀ n₂
    · have hp_pos : 0 < inner ℝ p₀ n₂ := lt_of_le_of_ne hp_nonneg (Ne.symm hp₀)
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hp_nonneg)), sign_pos hp_pos,
        SignType.coe_one, one_smul]
      rw [planarRotation_def, hinner_n₂, hinner_bHat, Real.cos_neg,
        Real.cos_arccos hc_lower hc_upper, Real.sin_neg, Real.sin_arccos, hsqrt_c]
      conv_lhs => rw [haHat_decomp]
      have h1 : (c * c - s * -s) = 1 := by linarith
      have h2 : (c * -s + s * c) = 0 := by ring
      calc
        c • n₂ + s • bHat + (-s) • (c • bHat - s • n₂) + (c - 1) • (s • bHat + c • n₂)
          = (c * c - s * -s) • n₂ + (c * -s + s * c) • bHat := by module
        _ = (1 : ℝ) • n₂ + (0 : ℝ) • bHat := by rw [h1, h2]
        _ = n₂ := by simp
    · have hp_neg : inner ℝ p₀ n₂ < 0 := lt_of_not_ge hp_nonneg
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hp_nonneg h)), sign_neg hp_neg,
        SignType.coe_neg_one]
      have hmc_lower : -1 ≤ -c := by linarith
      have hmc_upper : -c ≤ 1 := by linarith
      have hsqrt_mc : Real.sqrt (1 - (-c) ^ 2) = s := by
        have : 1 - (-c) ^ 2 = 1 - c ^ 2 := by ring
        rw [this, hsqrt_c]
      rw [planarRotation_def, hinner_n₂, hinner_bHat, Real.cos_arccos hmc_lower hmc_upper,
        Real.sin_arccos, hsqrt_mc]
      conv_lhs => rw [haHat_decomp]
      have h1 : (c * -c - s * s) = -1 := by linarith
      have h2 : (c * s + s * -c) = 0 := by ring
      calc
        c • n₂ + s • bHat + s • (c • bHat - s • n₂) + (-c - 1) • (s • bHat + c • n₂)
          = (c * -c - s * s) • n₂ + (c * s + s * -c) • bHat := by module
        _ = (-1 : ℝ) • n₂ + (0 : ℝ) • bHat := by rw [h1, h2]
        _ = (-1 : ℝ) • n₂ := by simp

/-- Explicit image of any point $\mathbf{q} = q_1\hat{\mathbf{n}}_1 + q_a\hat{\mathbf{a}}$
($q_a \ge 0$) in the trajectory plane under $\mathbf{R}$ (Appendix A Eq. (A5)):
$\mathbf{R}\mathbf{q} = q_1\hat{\mathbf{n}}_1 +
\mathrm{sgn}(\mathbf{p}_0\cdot\hat{\mathbf{n}}_2)\sqrt{\|\mathbf{q}\|^2 - q_1^2}\,
\hat{\mathbf{n}}_2$. -/
theorem sphereRotationMap_plane_formula {n : ℕ} {n₁ n₂ p₀ : EuclideanSpace ℝ (Fin n)}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (horth : inner ℝ n₁ n₂ = 0)
    (ha : gsOrthogonalPart n₁ p₀ ≠ 0) (hp₀ : inner ℝ p₀ n₂ ≠ 0)
    {q₁ qₐ : ℝ} (hqₐ : 0 ≤ qₐ) :
    let aHat := gsNormalize (gsOrthogonalPart n₁ p₀)
    let q := q₁ • n₁ + qₐ • aHat
    sphereRotationMap n₁ n₂ p₀ q =
      q₁ • n₁ +
        (((SignType.sign (inner ℝ p₀ n₂) : ℝ)) * Real.sqrt (‖q‖ ^ 2 - q₁ ^ 2)) • n₂ := by
  intro aHat q
  have haHat_norm : ‖aHat‖ = 1 := norm_gsNormalize ha
  have hn₁_aHat : inner ℝ n₁ aHat = 0 := by
    dsimp [aHat]
    rw [gsNormalize_def, inner_smul_right, inner_gsOrthogonalPart_self hn₁ p₀, mul_zero]
  have haHat_n₁ : inner ℝ aHat n₁ = 0 := by rw [real_inner_comm, hn₁_aHat]
  have hn₁n₁ : inner ℝ n₁ n₁ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
  have haHat_aHat : inner ℝ aHat aHat = 1 := by rw [real_inner_self_eq_norm_sq, haHat_norm, one_pow]
  have hq_norm_sq : ‖q‖ ^ 2 = q₁ ^ 2 + qₐ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [q]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hn₁n₁, haHat_aHat, hn₁_aHat, haHat_n₁]
    ring
  have hsqrt : Real.sqrt (‖q‖ ^ 2 - q₁ ^ 2) = qₐ := by
    have hdiff : ‖q‖ ^ 2 - q₁ ^ 2 = qₐ ^ 2 := by linarith
    rw [hdiff, Real.sqrt_sq hqₐ]
  dsimp [q]
  rw [sphereRotationMap_add, sphereRotationMap_smul, sphereRotationMap_smul,
    sphereRotationMap_fix_n₁ hn₁ horth, sphereRotationMap_aHat hn₂ horth ha hp₀,
    hsqrt, smul_smul, mul_comm qₐ]

/-- Orthogonal projection $\mathbf{P} : \mathbb{R}^n \to \mathbb{R}^2$ onto the first two
coordinates $(x_0, x_1)$ for $n \ge 2$ (Section III.B Eq. (4)). -/
@[expose] def diskProjection {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩]

/-- Unapplied definitional equation for `diskProjection`. -/
theorem diskProjection_def {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    diskProjection hn x = WithLp.toLp 2 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩] :=
  rfl

/-- Equivariance of unit-ball GMC with respect to `sphereRotationMap`: for any unit vector
$\hat{\mathbf{n}}_2$ and state $(\mathbf{q}, \mathbf{p})$ with
$\mathbf{q} + \mathbf{p} \ne \mathbf{0}$, applying $\mathbf{R}$ to position and momentum
commutes with `gmcStep`. -/
theorem sphereRotationMap_gmcStep_equivariant {n : ℕ} {n₁ n₂ p₀ q p : EuclideanSpace ℝ (Fin n)}
    (hn₂ : ‖n₂‖ = 1) (hq₁ : q + p ≠ 0) :
    let R := sphereRotationMap n₁ n₂ p₀
    gmcStep (unitBallDomain n) sphereNormalField 1 1 (R q, R p) =
      (R (gmcStep (unitBallDomain n) sphereNormalField 1 1 (q, p)).1,
        R (gmcStep (unitBallDomain n) sphereNormalField 1 1 (q, p)).2) := by
  classical
  intro R
  have hR_add : ∀ x y, R (x + y) = R x + R y := sphereRotationMap_add n₁ n₂ p₀
  have hR_smul : ∀ (c : ℝ) x, R (c • x) = c • R x := sphereRotationMap_smul n₁ n₂ p₀
  have hR_neg : ∀ x, R (-x) = -R x := fun x => by
    have h := hR_smul (-1) x
    simpa using h
  have hR_sub : ∀ x y, R (x - y) = R x - R y := fun x y => by
    rw [sub_eq_add_neg, hR_add, hR_neg, ← sub_eq_add_neg]
  have hR_norm : ∀ x, ‖R x‖ = ‖x‖ := sphereRotationMap_norm hn₂
  have hR_inner : ∀ x y, inner ℝ (R x) (R y) = inner ℝ x y := sphereRotationMap_inner hn₂
  have hR_ball : ∀ x, R x ∈ unitBallDomain n ↔ x ∈ unitBallDomain n := fun x => by
    simp only [mem_unitBallDomain_iff, hR_norm]
  have hRq₁_ne : R (q + p) ≠ 0 := by
    intro h0
    apply hq₁
    rw [← norm_eq_zero, ← hR_norm, h0, norm_zero]
  have hR_normal : sphereNormalField (R (q + p)) = R (sphereNormalField (q + p)) := by
    rw [sphereNormalField_of_ne_zero hRq₁_ne, sphereNormalField_of_ne_zero hq₁, hR_norm, hR_smul]
  have hR_refl : reflectMomentum (sphereNormalField (R (q + p))) (R p) =
      R (reflectMomentum (sphereNormalField (q + p)) p) := by
    rw [hR_normal, reflectMomentum_def, reflectMomentum_def, hR_inner, hR_sub, hR_smul]
  rw [gmcStep_def, gmcStep_def]
  simp only [div_one, one_smul, ← hR_add, hR_refl, hR_ball]
  split_ifs <;> simp [hR_neg]

/-- Multi-step equivariance of unit-ball GMC trajectories under `sphereRotationMap` whenever all
intermediate forward proposals $\mathbf{q}(t) + \mathbf{p}(t)$ are nonzero. -/
theorem sphereRotationMap_gmcTrajectory_equivariant {n : ℕ}
    {n₁ n₂ p₀ q p : EuclideanSpace ℝ (Fin n)} (hn₂ : ‖n₂‖ = 1) (L : ℕ)
    (hne : ∀ t < L,
      (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p)).1 +
        (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 t (q, p)).2 ≠ 0) :
    let R := sphereRotationMap n₁ n₂ p₀
    gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 L (R q, R p) =
      (R (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 L (q, p)).1,
        R (gmcTrajectory (unitBallDomain n) sphereNormalField 1 1 L (q, p)).2) := by
  intro R
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [gmcTrajectory_succ, gmcTrajectory_succ]
    have ih' := ih (fun t ht => hne t (Nat.lt_succ_of_lt ht))
    rw [ih']
    exact sphereRotationMap_gmcStep_equivariant hn₂ (hne L (Nat.lt_succ_self L))

/-- Conjugacy of unit-ball GMC on the two-dimensional coordinate plane
$\mathrm{span}\{\mathbf{e}_0, \mathbf{e}_1\} \subseteq \mathbb{R}^n$ ($n \ge 2$) with
two-dimensional unit-disc GMC on $\mathbb{R}^2$ under `diskProjection` (Section III.B Eq. (4)). -/
theorem diskProjection_gmcStep_conjugate {n : ℕ} (hn : 2 ≤ n)
    {q p : EuclideanSpace ℝ (Fin n)}
    (hq_supp : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → q i = 0)
    (hp_supp : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → p i = 0)
    (hq₁ : q + p ≠ 0) :
    gmcStep (unitBallDomain 2) sphereNormalField 1 1
        (diskProjection hn q, diskProjection hn p) =
      (diskProjection hn (gmcStep (unitBallDomain n) sphereNormalField 1 1 (q, p)).1,
        diskProjection hn (gmcStep (unitBallDomain n) sphereNormalField 1 1 (q, p)).2) := by
  classical
  have hP_add : ∀ x y, diskProjection hn (x + y) = diskProjection hn x + diskProjection hn y := by
    intro x y
    ext i
    fin_cases i <;> rfl
  have hP_smul : ∀ (c : ℝ) x, diskProjection hn (c • x) = c • diskProjection hn x := by
    intro c x
    ext i
    fin_cases i <;> rfl
  have hP_neg : ∀ x, diskProjection hn (-x) = -diskProjection hn x := by
    intro x
    ext i
    fin_cases i <;> rfl
  have hP_sub : ∀ x y, diskProjection hn (x - y) = diskProjection hn x - diskProjection hn y := by
    intro x y
    ext i
    fin_cases i <;> rfl
  have hP_inner : ∀ x y : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → x i = 0) →
      inner ℝ (diskProjection hn x) (diskProjection hn y) = inner ℝ x y := by
    intro x y hx
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h
      exact absurd (congrArg Fin.val h) (by simp)
    have hsplit : (∑ i : Fin n, y i * x i) =
        y ⟨0, by omega⟩ * x ⟨0, by omega⟩ + y ⟨1, by omega⟩ * x ⟨1, by omega⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨h01.symm, Finset.mem_univ (⟨1, by omega⟩ : Fin n)⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, y i * x i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        rw [hx i hv0 hv1, mul_zero]
      rw [hrest]
      ring
    rw [hsplit]
    rfl
  have hP_norm : ∀ x : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → x i = 0) →
      ‖diskProjection hn x‖ = ‖x‖ := by
    intro x hx
    have hsq : ‖diskProjection hn x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact hP_inner x x hx
    have hnonneg₁ : 0 ≤ ‖diskProjection hn x‖ := norm_nonneg _
    have hnonneg₂ : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  have hq₁_supp : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → (q + p) i = 0 := by
    intro i hi0 hi1
    simp [hq_supp i hi0 hi1, hp_supp i hi0 hi1]
  have hPq₁_ne : diskProjection hn (q + p) ≠ 0 := by
    intro h0
    apply hq₁
    rw [← norm_eq_zero, ← hP_norm (q + p) hq₁_supp, h0, norm_zero]
  have hP_normal : sphereNormalField (diskProjection hn (q + p)) =
      diskProjection hn (sphereNormalField (q + p)) := by
    rw [sphereNormalField_of_ne_zero hPq₁_ne, sphereNormalField_of_ne_zero hq₁,
      hP_norm (q + p) hq₁_supp, hP_smul]
  have hn_supp : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → sphereNormalField (q + p) i = 0 := by
    intro i hi0 hi1
    rw [sphereNormalField_of_ne_zero hq₁]
    have hqp : (q + p).ofLp i = 0 := hq₁_supp i hi0 hi1
    simp only [PiLp.smul_apply, smul_eq_mul, hqp, mul_zero]
  have hP_refl : reflectMomentum (sphereNormalField (diskProjection hn (q + p)))
      (diskProjection hn p) =
      diskProjection hn (reflectMomentum (sphereNormalField (q + p)) p) := by
    rw [hP_normal, reflectMomentum_def, reflectMomentum_def,
      hP_inner p (sphereNormalField (q + p)) hp_supp, hP_sub, hP_smul]
  have hp₁_supp : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 →
      reflectMomentum (sphereNormalField (q + p)) p i = 0 := by
    intro i hi0 hi1
    rw [reflectMomentum_def]
    simp [hp_supp i hi0 hi1, hn_supp i hi0 hi1]
  have hq₂_supp : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 →
      ((q + p) + reflectMomentum (sphereNormalField (q + p)) p) i = 0 := by
    intro i hi0 hi1
    simp [hq₁_supp i hi0 hi1, hp₁_supp i hi0 hi1]
  have hball₁ : diskProjection hn (q + p) ∈ unitBallDomain 2 ↔ q + p ∈ unitBallDomain n := by
    simp only [mem_unitBallDomain_iff, hP_norm (q + p) hq₁_supp]
  have hball₂ : diskProjection hn ((q + p) + reflectMomentum (sphereNormalField (q + p)) p) ∈
      unitBallDomain 2 ↔
      (q + p) + reflectMomentum (sphereNormalField (q + p)) p ∈ unitBallDomain n := by
    simp only [mem_unitBallDomain_iff,
      hP_norm ((q + p) + reflectMomentum (sphereNormalField (q + p)) p) hq₂_supp]
  rw [gmcStep_def, gmcStep_def]
  simp only [div_one, one_smul, ← hP_add, hP_refl, hball₁, hball₂]
  split_ifs <;> simp [hP_neg]

/-- Polar angle map $\theta(\mathbf{x}) = \mathrm{sgn}(x_2)\cos^{-1}(x_1)$ in 0-based coordinates
$\mathrm{sgn}(x_1)\arccos(x_0)$ for $n \ge 2$ (Appendix A Eq. (A7)). -/
@[expose] def pointToAngle {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (SignType.sign (x ⟨1, by omega⟩) : ℝ) * Real.arccos (x ⟨0, by omega⟩)

/-- Unapplied definitional equation for `pointToAngle`. -/
theorem pointToAngle_def {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    pointToAngle hn x = (SignType.sign (x ⟨1, by omega⟩) : ℝ) * Real.arccos (x ⟨0, by omega⟩) :=
  rfl

private lemma coord_sq_le_one_of_mem_sphere {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin n) :
    (x i) ^ 2 ≤ 1 := by
  have hnorm : ‖x‖ = 1 := by simpa [dist_zero_right] using hx
  have hsum : ∑ j : Fin n, (x j) ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [hnorm, one_pow] at h
    exact h.symm
  calc
    (x i) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    _ = 1 := hsum

/-- Cosine of `pointToAngle` on the unit sphere $S^{n-1}$ ($n \ge 2$, $x_1 \ne 0$):
$\cos\theta(\mathbf{x}) = x_0$. -/
theorem cos_pointToAngle {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hx₁ : x ⟨1, by omega⟩ ≠ 0) :
    Real.cos (pointToAngle hn x) = x ⟨0, by omega⟩ := by
  have hsq : (x ⟨0, by omega⟩) ^ 2 ≤ 1 := coord_sq_le_one_of_mem_sphere hx ⟨0, by omega⟩
  have hlow : -1 ≤ x ⟨0, by omega⟩ := by nlinarith
  have hhigh : x ⟨0, by omega⟩ ≤ 1 := by nlinarith
  rw [pointToAngle_def]
  rcases lt_trichotomy (x ⟨1, by omega⟩) 0 with hneg | hzero | hpos
  · rw [sign_neg hneg, SignType.coe_neg_one, neg_one_mul, Real.cos_neg,
      Real.cos_arccos hlow hhigh]
  · exact False.elim (hx₁ hzero)
  · rw [sign_pos hpos, SignType.coe_one, one_mul, Real.cos_arccos hlow hhigh]

/-- Sine of `pointToAngle` on the unit sphere $S^{n-1}$ ($n \ge 2$, $x_1 \ne 0$):
$\sin\theta(\mathbf{x}) = \mathrm{sgn}(x_1)\sqrt{1 - x_0^2}$. -/
theorem sin_pointToAngle {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x ⟨1, by omega⟩ ≠ 0) :
    Real.sin (pointToAngle hn x) =
      (SignType.sign (x ⟨1, by omega⟩) : ℝ) * Real.sqrt (1 - (x ⟨0, by omega⟩) ^ 2) := by
  rw [pointToAngle_def]
  rcases lt_trichotomy (x ⟨1, by omega⟩) 0 with hneg | hzero | hpos
  · rw [sign_neg hneg, SignType.coe_neg_one, neg_one_mul, Real.sin_neg, Real.sin_arccos,
      neg_one_mul]
  · exact False.elim (hx₁ hzero)
  · rw [sign_pos hpos, SignType.coe_one, one_mul, Real.sin_arccos, one_mul]

/-! ### 4. Supersonic Frequency Derivation & Inequality -/

/-- Single-step angular advance along a boundary-hugging trajectory (Appendix C Eqs. (C1)–(C2)):
for orthogonal $\mathbf{r}_i \perp \mathbf{v}$ with $\|\mathbf{r}_i\| = r_0 > 0$ and
$\|\mathbf{v}\| = v_0 > 0$, after $\mathbf{q}_1 = \mathbf{r}_i + \mathbf{v}$ and specular
reflection $\mathbf{r}_f = \mathbf{q}_1 + \mathbf{v}_1$, the angle
$\Delta\theta = \arccos(\langle\mathbf{r}_i, \mathbf{r}_f\rangle / r_0^2)$ satisfies:
1. $\langle\mathbf{r}_i, \mathbf{r}_f\rangle / r_0^2 = (r_0^2 - v_0^2) / (r_0^2 + v_0^2)$,
2. $\cos\Delta\theta = 1 - \frac{v_0}{r_0}\sin\Delta\theta$,
3. $\Delta\theta = \arctan(v_0 / r_0) + \arccos(1 / \sqrt{1 + v_0^2 / r_0^2})$. -/
theorem supersonic_one_step_angle {n : ℕ} {rᵢ v : EuclideanSpace ℝ (Fin n)} {r₀ v₀ : ℝ}
    (horth : inner ℝ rᵢ v = 0) (hr₀ : ‖rᵢ‖ = r₀) (hr₀_pos : 0 < r₀)
    (hv₀ : ‖v‖ = v₀) (hv₀_pos : 0 < v₀) :
    let q₁ := rᵢ + v
    let v₁ := reflectMomentum (sphereNormalField q₁) v
    let r_f := q₁ + v₁
    let Δθ := Real.arccos (inner ℝ rᵢ r_f / r₀ ^ 2)
    inner ℝ rᵢ r_f / r₀ ^ 2 = (r₀ ^ 2 - v₀ ^ 2) / (r₀ ^ 2 + v₀ ^ 2) ∧
      Real.cos Δθ = 1 - (v₀ / r₀) * Real.sin Δθ ∧
      Δθ = Real.arctan (v₀ / r₀) +
        Real.arccos (1 / Real.sqrt (1 + v₀ ^ 2 / r₀ ^ 2)) := by
  intro q₁ v₁ r_f Δθ
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
  have hv₀_ne : v₀ ≠ 0 := ne_of_gt hv₀_pos
  have hsum_pos : 0 < r₀ ^ 2 + v₀ ^ 2 := by positivity
  have hsum_ne : r₀ ^ 2 + v₀ ^ 2 ≠ 0 := ne_of_gt hsum_pos
  have hq₁_sq : ‖q₁‖ ^ 2 = r₀ ^ 2 + v₀ ^ 2 := by
    dsimp [q₁]
    rw [norm_add_sq_real, hr₀, hv₀, horth]
    ring
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0
    have : ‖q₁‖ ^ 2 = 0 := by simp [h0]
    linarith
  have hinner_rq₁ : inner ℝ rᵢ q₁ = r₀ ^ 2 := by
    dsimp [q₁]
    rw [inner_add_right, real_inner_self_eq_norm_sq, hr₀, horth, add_zero]
  have hinner_rf : inner ℝ rᵢ r_f = r₀ ^ 2 * (r₀ ^ 2 - v₀ ^ 2) / (r₀ ^ 2 + v₀ ^ 2) := by
    dsimp [r_f, v₁, q₁]
    rw [sphere_reflect_pos_formula hq₁_ne]
    change inner ℝ rᵢ (((2 * inner ℝ rᵢ q₁ / ‖q₁‖ ^ 2) • q₁) - rᵢ) = _
    rw [inner_sub_right, inner_smul_right, hinner_rq₁, hq₁_sq, real_inner_self_eq_norm_sq, hr₀]
    field_simp [hsum_ne]
    ring
  have hcos_val : inner ℝ rᵢ r_f / r₀ ^ 2 = (r₀ ^ 2 - v₀ ^ 2) / (r₀ ^ 2 + v₀ ^ 2) := by
    rw [hinner_rf]
    field_simp [hr₀_ne, hsum_ne]
  have hc_low : -1 ≤ (r₀ ^ 2 - v₀ ^ 2) / (r₀ ^ 2 + v₀ ^ 2) := by
    rw [le_div_iff₀ hsum_pos]
    nlinarith [sq_nonneg r₀]
  have hc_high : (r₀ ^ 2 - v₀ ^ 2) / (r₀ ^ 2 + v₀ ^ 2) ≤ 1 := by
    rw [div_le_iff₀ hsum_pos]
    nlinarith [sq_nonneg v₀]
  have hcos_Δθ : Real.cos Δθ = (r₀ ^ 2 - v₀ ^ 2) / (r₀ ^ 2 + v₀ ^ 2) := by
    dsimp [Δθ]
    rw [hcos_val, Real.cos_arccos hc_low hc_high]
  have hsin_Δθ : Real.sin Δθ = 2 * r₀ * v₀ / (r₀ ^ 2 + v₀ ^ 2) := by
    dsimp [Δθ]
    rw [hcos_val, Real.sin_arccos]
    have hid : 1 - ((r₀ ^ 2 - v₀ ^ 2) / (r₀ ^ 2 + v₀ ^ 2)) ^ 2 =
        (2 * r₀ * v₀ / (r₀ ^ 2 + v₀ ^ 2)) ^ 2 := by
      field_simp [hsum_ne]
      ring
    rw [hid, Real.sqrt_sq (by positivity)]
  have htrig_rel : Real.cos Δθ = 1 - (v₀ / r₀) * Real.sin Δθ := by
    rw [hcos_Δθ, hsin_Δθ]
    field_simp [hr₀_ne, hsum_ne]
    ring
  have ht_pos : 0 < v₀ / r₀ := div_pos hv₀_pos hr₀_pos
  set α := Real.arctan (v₀ / r₀)
  have hα_pos : 0 < α := Real.arctan_pos.mpr ht_pos
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two (v₀ / r₀)
  have h2α_low : 0 ≤ 2 * α := by linarith
  have h2α_high : 2 * α ≤ Real.pi := by linarith
  have hcos_α : Real.cos α = 1 / Real.sqrt (1 + (v₀ / r₀) ^ 2) := Real.cos_arctan (v₀ / r₀)
  have harccos_eq : Real.arccos (1 / Real.sqrt (1 + v₀ ^ 2 / r₀ ^ 2)) = α := by
    have hdiv_sq : (v₀ / r₀) ^ 2 = v₀ ^ 2 / r₀ ^ 2 := div_pow v₀ r₀ 2
    rw [← hdiv_sq, ← hcos_α, Real.arccos_cos (le_of_lt hα_pos) (by linarith [Real.pi_pos])]
  have hcos_2α : Real.cos (2 * α) = (r₀ ^ 2 - v₀ ^ 2) / (r₀ ^ 2 + v₀ ^ 2) := by
    rw [Real.cos_two_mul, hcos_α]
    have h1t_pos : 0 < 1 + (v₀ / r₀) ^ 2 := by positivity
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt h1t_pos)]
    field_simp [hr₀_ne, hsum_ne]
    ring
  have hΔθ_eq : Δθ = α + Real.arccos (1 / Real.sqrt (1 + v₀ ^ 2 / r₀ ^ 2)) := by
    dsimp [Δθ]
    rw [hcos_val, ← hcos_2α, Real.arccos_cos h2α_low h2α_high, harccos_eq]
    ring
  exact ⟨hcos_val, htrig_rel, hΔθ_eq⟩

/-- Simplified closed form for the supersonic oscillation frequency:
for $\sigma_p \ge 0$ and $R > 0$,
$f_{\mathrm{super}}(\sigma_p, n, R) =
\frac{2}{\pi}\arctan\left(\frac{\sigma_p\sqrt{n}}{R}\right)$. -/
theorem supersonicFrequency_eq_two_div_pi_arctan {σp R : ℝ} (hσ : 0 ≤ σp) (hR : 0 < R)
    (n : ℕ) :
    supersonicFrequency σp n R = (2 / Real.pi) * Real.arctan (σp * Real.sqrt n / R) := by
  set t := σp * Real.sqrt n / R
  have ht_nonneg : 0 ≤ t := div_nonneg (mul_nonneg hσ (Real.sqrt_nonneg n)) (le_of_lt hR)
  have ht_sq : t ^ 2 = σp ^ 2 * (n : ℝ) / R ^ 2 := by
    dsimp [t]
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hα_nonneg : 0 ≤ Real.arctan t := Real.arctan_nonneg.mpr ht_nonneg
  have hα_le : Real.arctan t ≤ Real.pi :=
    le_trans (le_of_lt (Real.arctan_lt_pi_div_two t)) (by linarith [Real.pi_pos])
  rw [supersonicFrequency_def]
  change (1 / Real.pi) *
      (Real.arctan t + Real.arccos (1 / Real.sqrt (1 + σp ^ 2 * (n : ℝ) / R ^ 2))) = _
  rw [← ht_sq, ← Real.cos_arctan t, Real.arccos_cos hα_nonneg hα_le]
  ring

/-- Supersonic oscillation frequency strictly exceeds the diagonal oscillation frequency
(Section III.C & Fig. 4): for $0 < \sigma_p$, $0 < n$, $0 < R$, and $\sigma_p\sqrt{n} < R$,
$f_{\mathrm{diag}}(\sigma_p, n, R) < f_{\mathrm{super}}(\sigma_p, n, R)$. -/
theorem diagFrequency_lt_supersonicFrequency {σp R : ℝ} {n : ℕ}
    (hσ : 0 < σp) (hn : 0 < n) (hR : 0 < R) (hlt : σp * Real.sqrt n < R) :
    diagFrequency σp n R < supersonicFrequency σp n R := by
  have hsqrtn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  set x := σp * Real.sqrt n / R
  have hx_pos : 0 < x := div_pos (mul_pos hσ hsqrtn) hR
  have hx_lt_one : x < 1 := (div_lt_one hR).mpr hlt
  rw [diagFrequency_def, supersonicFrequency_eq_two_div_pi_arctan (le_of_lt hσ) hR n]
  have hdiag : σp * Real.sqrt n / (2 * R) = x / 2 := by
    dsimp [x]
    ring
  rw [hdiag]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgoal : (Real.pi / 4) * x < Real.arctan x := by
    let g : ℝ → ℝ := fun t => Real.arctan t - (Real.pi / 4) * t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g ((1 + t ^ 2)⁻¹ - Real.pi / 4) t := fun t =>
      HasDerivAt.sub (Real.hasDerivAt_arctan' t)
        (by simpa using (hasDerivAt_id t).const_mul (Real.pi / 4))
    have hg_cont : Continuous g := Real.continuous_arctan.sub (continuous_const.mul continuous_id)
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = 0 := by
      simp only [g, Real.arctan_one, mul_one, sub_self]
    by_contra hle
    push Not at hle
    have hgx : g x ≤ 0 := sub_nonpos.mpr hle
    obtain ⟨c₁, hc₁, hslope₁⟩ :=
      exists_hasDerivAt_eq_slope g (fun t => (1 + t ^ 2)⁻¹ - Real.pi / 4) hx_pos
        hg_cont.continuousOn (fun t _ => hg_deriv t)
    obtain ⟨c₂, hc₂, hslope₂⟩ :=
      exists_hasDerivAt_eq_slope g (fun t => (1 + t ^ 2)⁻¹ - Real.pi / 4) hx_lt_one
        hg_cont.continuousOn (fun t _ => hg_deriv t)
    have hderiv₁ : (1 + c₁ ^ 2)⁻¹ - Real.pi / 4 ≤ 0 := by
      rw [hslope₁, hg0, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg hgx (le_of_lt hx_pos)
    have hderiv₂ : 0 ≤ (1 + c₂ ^ 2)⁻¹ - Real.pi / 4 := by
      rw [hslope₂, hg1, zero_sub]
      exact div_nonneg (neg_nonneg.mpr hgx) (sub_nonneg.mpr (le_of_lt hx_lt_one))
    have hc₁_lt_c₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
    have hc₁_pos : 0 < c₁ := hc₁.1
    have hsq_lt : 1 + c₁ ^ 2 < 1 + c₂ ^ 2 := by nlinarith
    have hinv_lt : (1 + c₂ ^ 2)⁻¹ < (1 + c₁ ^ 2)⁻¹ :=
      inv_strictAnti₀ (by positivity) hsq_lt
    linarith
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    x = (4 / Real.pi) * ((Real.pi / 4) * x) := by field_simp [ne_of_gt hpi]
    _ < (4 / Real.pi) * Real.arctan x :=
      mul_lt_mul_of_pos_left hgoal (div_pos (by norm_num) hpi)
    _ = (2 / Real.pi) * Real.arctan x * 2 := by ring

end

end Papers.arxiv_2504_12374
