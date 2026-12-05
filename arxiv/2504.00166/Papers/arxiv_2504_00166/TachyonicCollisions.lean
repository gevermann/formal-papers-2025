module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, "Relativistic
   one-dimensional billiards", arXiv:2504.00166v1, https://arxiv.org/abs/2504.00166v1, DOI:
   https://doi.org/10.1007/s10955-024-03364-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00166.MirrorSystem

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tachyonic Collisions, Discriminant Classification, and Gravitational Scale Bounds

Formalization of Section 5 (including Section 5.1) of Alfonso Artigue,
*Relativistic one-dimensional billiards* (`arXiv:2504.00166v1`), under standard Lean axioms.

For a full bilateral $4$-particle mirror system `M : MirrorOrbit` with outer squared mass $\mu > 0$,
massless middle particles, and conserved half-system energy $\mathcal{E} = E_1 + E_2$, we connect
the discrete step condition $0 < \sigma_1^n (\sigma_1^n - 2 \mathcal{E})$ to continuous-time
tachyonic binary collisions along `M.particle` and to the energy sign reversal of the outer massive
bradyons, establish the complete classification of tachyonic collisions across negative, zero, and
positive discriminants $\Delta = \mathcal{E}^2 - \mu$, prove positivity of the dimensionless
scaling parameter $\kappa = -2 E_2^0 / \sigma_1^0$ whenever tachyonic collisions occur, establish
the position-ratio upper bound $x_1^n / x_1^0 \le 4 \kappa \mathcal{E}^2 / \mu$ for
$\Delta \ge -\mathcal{E}^2$, and derive the resulting gravitational spatial scale bound for
parabolic ($\Delta = 0$) mirror orbits.

## Main declarations

- `Papers.arxiv_2504_00166.MirrorOrbit.IsTachyonicStep`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tachyonicSteps`,
  `Papers.arxiv_2504_00166.MirrorOrbit.P₁_sub_E₂`,
  `Papers.arxiv_2504_00166.MirrorOrbit.energy_sq_lt_momentum_sum_sq_iff`,
  `Papers.arxiv_2504_00166.MirrorOrbit.E₁_mul_E₁_succ_neg_iff`: discrete tachyonic collision
  predicate, step set, total-momentum reformulation $\mathcal{E}^2 < (P_1^n - E_2^n)^2$, and
  outer-bradyon energy sign reversal $E_1^n E_1^{n + 1} < 0$.
- `Papers.arxiv_2504_00166.MirrorOrbit.preParticleAtCol`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_particle_eq_preParticleAtCol`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_isTachyonicBinaryCollision_zero_one`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_isTachyonicBinaryCollision_two_three`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_not_isTachyonicBinaryCollision_at_tMid`: bridge
  between `IsTachyonicStep` and continuous-time `IsTachyonicBinaryCollision` along `M.particle` at
  all outer and central collision times.
- `Papers.arxiv_2504_00166.MirrorOrbit.cofinal_tachyonicSteps_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.infinite_tachyonicSteps_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tachyonicSteps_of_discriminant_eq_zero`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tachyonicSteps_eq_empty_of_discriminant_pos`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tachyonicSteps_of_discriminant_pos_of_lt`,
  `Papers.arxiv_2504_00166.MirrorOrbit.nonempty_tachyonicSteps_iff_of_discriminant_pos`,
  `Papers.arxiv_2504_00166.MirrorOrbit.thmCondTach`: complete classification of tachyonic collisions
  for $\Delta < 0$, $\Delta = 0$, and $\Delta > 0$.
- `Papers.arxiv_2504_00166.MirrorOrbit.kappa_pos_of_tachyonic`,
  `Papers.arxiv_2504_00166.MirrorOrbit.constOfMotion_pos_of_tachyonic`,
  `Papers.arxiv_2504_00166.tachyonic_pos_scale_pos_and_lt`,
  `Papers.arxiv_2504_00166.MirrorOrbit.propEscalaTach_lt`,
  `Papers.arxiv_2504_00166.MirrorOrbit.propEscalaTach`,
  `Papers.arxiv_2504_00166.MirrorOrbit.propEscalaTach_collisionSite`: positivity of $\kappa$ and $k$
  for tachyonic orbits and spatial scaling upper bounds for $\Delta \ge -\mathcal{E}^2$.
- `Papers.arxiv_2504_00166.MirrorOrbit.abs_x₁_le_eight_mul_constOfMotion_of_discriminant_eq_zero`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tachyonic_gravitational_scale_bound`,
  `MirrorOrbit.separation_lt_of_discriminant_eq_zero`: parabolic ($\Delta = 0$)
  spatial and gravitational scale bounds $|x_1^n| \le 8 |k| = 2 G |\mathcal{E}| = 2 G m$ and
  collision-site separation bound $x_4^{n + 1} - x_1^{n + 1} < G m$.
- `Papers.arxiv_2504_00166.MirrorOrbit.zeroEnergyNegDiscr_tachyonicSteps`,
  `Papers.arxiv_2504_00166.MirrorOrbit.zeroEnergyNegDiscr_not_propEscalaTach_bound`,
  `Papers.arxiv_2504_00166.MirrorOrbit.parabolicThreeMulOrbit`,
  `Papers.arxiv_2504_00166.MirrorOrbit.parabolicThreeMulOrbit_tachyonicSteps`,
  `Papers.arxiv_2504_00166.MirrorOrbit.posDiscrNoTachOrbit`,
  `Papers.arxiv_2504_00166.MirrorOrbit.isRegularMirrorInitial_three_two_five`,
  `Papers.arxiv_2504_00166.MirrorOrbit.posDiscrTachOrbit`: explicit intended-domain witnesses and
  hypothesis-sharpness checks across $\Delta < 0$, $\Delta = 0$, and $\Delta > 0$.

## Source correspondence

From `main.tex` (`arXiv:2504.00166v1`):
- Section 5, Theorem 18 (`\label{secTachCol}`, `\label{thmCondTach}`, `\eqref{ecuDeltaNegAux}`,
  `\eqref{ecuNoTach}`, lines 895–955):
  `Papers.arxiv_2504_00166.MirrorOrbit.IsTachyonicStep`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tachyonicSteps`,
  `Papers.arxiv_2504_00166.MirrorOrbit.energy_sq_lt_momentum_sum_sq_iff`,
  `Papers.arxiv_2504_00166.MirrorOrbit.E₁_mul_E₁_succ_neg_iff`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_isTachyonicBinaryCollision_zero_one`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_isTachyonicBinaryCollision_two_three`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_not_isTachyonicBinaryCollision_at_tMid`,
  `Papers.arxiv_2504_00166.MirrorOrbit.cofinal_tachyonicSteps_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.infinite_tachyonicSteps_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tachyonicSteps_of_discriminant_eq_zero`,
  `Papers.arxiv_2504_00166.MirrorOrbit.nonempty_tachyonicSteps_iff_of_discriminant_pos`,
  `Papers.arxiv_2504_00166.MirrorOrbit.thmCondTach`.
- Section 5, Remark 19 (lines 960–971):
  `Papers.arxiv_2504_00166.MirrorOrbit.kappa_pos_of_tachyonic`,
  `Papers.arxiv_2504_00166.MirrorOrbit.constOfMotion_pos_of_tachyonic`.
- Section 5, Proposition 20 (`\label{propEscalaTach}`, `\eqref{ecuTacho}`, lines 974–995):
  `Papers.arxiv_2504_00166.tachyonic_pos_scale_pos_and_lt`,
  `Papers.arxiv_2504_00166.MirrorOrbit.propEscalaTach_lt`,
  `Papers.arxiv_2504_00166.MirrorOrbit.propEscalaTach`,
  `Papers.arxiv_2504_00166.MirrorOrbit.propEscalaTach_collisionSite`.
- Section 5.1 (`\label{secEstimation}`, lines 997–1031):
  `Papers.arxiv_2504_00166.MirrorOrbit.abs_x₁_le_eight_mul_constOfMotion_of_discriminant_eq_zero`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tachyonic_gravitational_scale_bound`,
  `Papers.arxiv_2504_00166.MirrorOrbit.separation_lt_of_discriminant_eq_zero`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2504_00166

namespace MirrorOrbit

/-! ### Tachyonic collision steps, kinematic characterizations, and continuous-time bridge -/

/-- Step `n` of a bilateral mirror orbit produces a tachyonic outer collision (occurring at time
`M.tCol (n + 1)` from pre-collision forward light-cone coordinate `M.sigma₁ n`) when
$0 < \sigma_1^n (\sigma_1^n - 2 \mathcal{E})$. -/
def IsTachyonicStep (M : MirrorOrbit) (n : ℤ) : Prop :=
  0 < M.sigma₁ n * (M.sigma₁ n - 2 * M.ℰ)

theorem isTachyonicStep_def (M : MirrorOrbit) (n : ℤ) :
    M.IsTachyonicStep n = (0 < M.sigma₁ n * (M.sigma₁ n - 2 * M.ℰ)) := rfl

theorem isTachyonicStep_iff (M : MirrorOrbit) (n : ℤ) :
    M.IsTachyonicStep n ↔ 0 < M.sigma₁ n * (M.sigma₁ n - 2 * M.ℰ) := Iff.rfl

/-- Set of integer step indices $n \in \mathbb{Z}$ at which `M` undergoes a tachyonic outer
collision. -/
def tachyonicSteps (M : MirrorOrbit) : Set ℤ := {n : ℤ | M.IsTachyonicStep n}

theorem tachyonicSteps_def (M : MirrorOrbit) :
    M.tachyonicSteps = {n : ℤ | M.IsTachyonicStep n} := rfl

@[simp, grind =]
theorem mem_tachyonicSteps_iff (M : MirrorOrbit) (n : ℤ) :
    n ∈ M.tachyonicSteps ↔ M.IsTachyonicStep n := Iff.rfl

/-- Pre-collision total momentum identity $P_1^n - E_2^n = \sigma_1^n - \mathcal{E}$ for the
colliding $1$-$2$ pair (where the left-moving massless particle $2$ has momentum $P_2 = -E_2^n$). -/
theorem P₁_sub_E₂ (M : MirrorOrbit) (n : ℤ) : M.P₁ n - M.E₂ n = M.sigma₁ n - M.ℰ := by
  have hsum := M.E₁_add_E₂ n; rw [E₁_def] at hsum; rw [P₁_def]; linarith

/-- Step `n` is tachyonic if and only if $\mathcal{E}^2 < (\sigma_1^n - \mathcal{E})^2$. -/
theorem energy_sq_lt_sigma₁_sub_sq_iff (M : MirrorOrbit) (n : ℤ) :
    M.ℰ ^ 2 < (M.sigma₁ n - M.ℰ) ^ 2 ↔ M.IsTachyonicStep n := by
  rw [isTachyonicStep_iff]
  have hid : (M.sigma₁ n - M.ℰ) ^ 2 - M.ℰ ^ 2 = M.sigma₁ n * (M.sigma₁ n - 2 * M.ℰ) := by ring
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Step `n` is tachyonic if and only if the pre-collision total energy and momentum of the $1$-$2$
pair satisfy $\mathcal{E}^2 < (P_1^n - E_2^n)^2$. -/
theorem energy_sq_lt_momentum_sum_sq_iff (M : MirrorOrbit) (n : ℤ) :
    M.ℰ ^ 2 < (M.P₁ n - M.E₂ n) ^ 2 ↔ M.IsTachyonicStep n := by
  rw [M.P₁_sub_E₂ n, M.energy_sq_lt_sigma₁_sub_sq_iff n]

/-- Step `n` is tachyonic if and only if consecutive forward light-cone coordinates have opposite
signs: $\sigma_1^n \sigma_1^{n + 1} < 0$. -/
theorem sigma₁_mul_sigma₁_succ_neg_iff (M : MirrorOrbit) (n : ℤ) :
    M.sigma₁ n * M.sigma₁ (n + 1) < 0 ↔ M.IsTachyonicStep n := by
  have hd : 2 * M.ℰ - M.sigma₁ n ≠ 0 := sub_ne_zero.mpr (M.sigma₁_ne_two_mul n).symm
  have hd2 : 0 < (2 * M.ℰ - M.sigma₁ n) ^ 2 := sq_pos_of_ne_zero hd
  have hid : M.sigma₁ n * M.sigma₁ (n + 1) * (2 * M.ℰ - M.sigma₁ n) ^ 2 =
      -M.μ * (M.sigma₁ n * (M.sigma₁ n - 2 * M.ℰ)) := by
    rw [M.sigma₁_succ n, mirrorMap_def]; field_simp; ring
  rw [isTachyonicStep_iff]
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · have hmul := mul_neg_of_neg_of_pos hneg hd2; rw [hid] at hmul; by_contra! hle
    linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith [M.sqMass_pos] : -M.μ ≤ 0) hle]
  · have hmul := mul_neg_of_neg_of_pos (neg_lt_zero.mpr M.sqMass_pos) hpos; rw [← hid] at hmul
    by_contra! hge; linarith [mul_nonneg hge hd2.le]

/-- Across the outer collision from step `n` to step `n + 1`, the energy $E_1$ of massive bradyon
$1$ reverses sign ($E_1^n E_1^{n + 1} < 0$) if and only if step `n` is tachyonic. -/
theorem E₁_mul_E₁_succ_neg_iff (M : MirrorOrbit) (n : ℤ) :
    M.E₁ n * M.E₁ (n + 1) < 0 ↔ M.IsTachyonicStep n := by
  have hpos₀ : 0 < M.sigma₁ n ^ 2 + M.μ := add_pos_of_nonneg_of_pos (sq_nonneg _) M.sqMass_pos
  have hpos₁ : 0 < M.sigma₁ (n + 1) ^ 2 + M.μ := add_pos_of_nonneg_of_pos (sq_nonneg _) M.sqMass_pos
  have hprod : 0 < 4 * (M.E₁ n * M.E₁ (n + 1)) * (M.sigma₁ n * M.sigma₁ (n + 1)) :=
    calc
      0 < (M.sigma₁ n ^ 2 + M.μ) * (M.sigma₁ (n + 1) ^ 2 + M.μ) := mul_pos hpos₀ hpos₁
      _ = (2 * M.E₁ n * M.sigma₁ n) * (2 * M.E₁ (n + 1) * M.sigma₁ (n + 1)) := by
        rw [M.two_mul_E₁_mul_sigma₁ n, M.two_mul_E₁_mul_sigma₁ (n + 1)]
      _ = 4 * (M.E₁ n * M.E₁ (n + 1)) * (M.sigma₁ n * M.sigma₁ (n + 1)) := by ring
  rw [← M.sigma₁_mul_sigma₁_succ_neg_iff n]
  refine ⟨fun hE ↦ ?_, fun hσ ↦ ?_⟩
  · by_contra! hge
    linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 4 * (M.E₁ n * M.E₁ (n + 1)) ≤ 0) hge]
  · by_contra! hge
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 4 * (M.E₁ n * M.E₁ (n + 1))) hσ.le]

/-- Pre-collision $4$-particle state immediately preceding the $n$-th outer collision time
`M.tCol n` (constant on `[M.tMid (n - 1), M.tCol n)`). -/
noncomputable def preParticleAtCol (M : MirrorOrbit) (n : ℤ) : Fin 4 → RelativisticParticle :=
  M.particle (M.tMid (n - 1))

theorem preParticleAtCol_def (M : MirrorOrbit) (n : ℤ) :
    M.preParticleAtCol n = M.particle (M.tMid (n - 1)) := rfl

private lemma particle_eq_tMid_on_Ico (M : MirrorOrbit) {n : ℤ} {s : ℝ}
    (hlo : M.tMid n ≤ s) (hhi : s < M.tCol (n + 1)) : M.particle s = M.particle (M.tMid n) := by
  have hidx := M.stepIndex_eq_iff.mpr ⟨(M.tCol_lt_tMid n).le.trans hlo, hhi⟩
  funext i; fin_cases i <;>
    simp [particle_zero, particle_one, particle_two, particle_three, hidx, not_lt.mpr hlo]

private lemma particle_eq_tCol_on_Ico (M : MirrorOrbit) {n : ℤ} {s : ℝ}
    (hlo : M.tCol n ≤ s) (hhi : s < M.tMid n) : M.particle s = M.particle (M.tCol n) := by
  have hidx := M.stepIndex_eq_iff.mpr ⟨hlo, hhi.trans (M.tMid_lt_tCol_succ n)⟩
  funext i; fin_cases i <;>
    simp [particle_zero, particle_one, particle_two, particle_three, hidx, hhi, M.tCol_lt_tMid n]

/-- On a left neighborhood of `M.tCol n`, the continuous-time particle state `M.particle s` equals
`M.preParticleAtCol n`. -/
theorem eventually_particle_eq_preParticleAtCol (M : MirrorOrbit) (n : ℤ) :
    (fun s ↦ M.particle s) =ᶠ[𝓝[<] M.tCol n] fun _ ↦ M.preParticleAtCol n := by
  have hlt : M.tMid (n - 1) < M.tCol n := by
    simpa [sub_add_cancel] using M.tMid_lt_tCol_succ (n - 1)
  filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
  rw [preParticleAtCol_def]
  exact M.particle_eq_tMid_on_Ico hs.1.le (by simpa [sub_add_cancel] using hs.2)

/-- The pre-collision $1$-$2$ pair `(M.preParticleAtCol (n + 1) 0, M.preParticleAtCol (n + 1) 1)` at
time `M.tCol (n + 1)` undergoes a tachyonic binary collision iff `M.IsTachyonicStep n`. -/
theorem isTachyonicBinaryCollision_preParticleAtCol_zero_one_iff (M : MirrorOrbit) (n : ℤ) :
    IsTachyonicBinaryCollision (M.preParticleAtCol (n + 1) 0) (M.preParticleAtCol (n + 1) 1) ↔
      M.IsTachyonicStep n := by
  rw [preParticleAtCol_def, add_sub_cancel_right]
  have hv₂ : (M.particle (M.tMid n) 1).velocity = -1 := by
    simp [particle_one, neg_div, div_self (M.E₂_ne_zero n)]
  have hℰ : M.ℰ = (M.particle (M.tMid n) 0).E + (M.particle (M.tMid n) 1).E :=
    (M.particle_zero_E_add_particle_one_E (M.tMid n)).symm
  have hσ : (M.particle (M.tMid n) 0).sigma = M.sigma₁ n :=
    M.particle_zero_sigma_of_mem_Ico (M.tCol_lt_tMid n).le (M.tMid_lt_tCol_succ n)
  rw [mirrorCollision12_isTachyonic_iff hv₂ hℰ, hσ, isTachyonicStep_iff]

/-- By spatial parity, the pre-collision $3$-$4$ pair
`(M.preParticleAtCol (n + 1) 2, M.preParticleAtCol (n + 1) 3)` at time `M.tCol (n + 1)` undergoes a
tachyonic binary collision if and only if `M.IsTachyonicStep n`. -/
theorem isTachyonicBinaryCollision_preParticleAtCol_two_three_iff (M : MirrorOrbit) (n : ℤ) :
    IsTachyonicBinaryCollision (M.preParticleAtCol (n + 1) 2) (M.preParticleAtCol (n + 1) 3) ↔
      M.IsTachyonicStep n := by
  set p₁ := M.preParticleAtCol (n + 1) 0
  set p₂ := M.preParticleAtCol (n + 1) 1
  have hp₃ : (⟨p₂.E, -p₂.P, p₂.energy_ne_zero⟩ : RelativisticParticle) =
      M.preParticleAtCol (n + 1) 2 := by
    ext <;> simp [p₂, preParticleAtCol_def, add_sub_cancel_right, particle_one, particle_two]
  have hp₄ : (⟨p₁.E, -p₁.P, p₁.energy_ne_zero⟩ : RelativisticParticle) =
      M.preParticleAtCol (n + 1) 3 := by
    ext <;> simp [p₁, preParticleAtCol_def, add_sub_cancel_right, particle_zero, particle_three]
  have hpar := (mirrorCollision34_parity p₁ p₂).2.2.1
  rw [hp₃, hp₄] at hpar
  exact hpar.trans (M.isTachyonicBinaryCollision_preParticleAtCol_zero_one_iff n)

/-- Approaching the outer collision time `M.tCol (n + 1)` from the left, the continuous-time pair
`(M.particle s 0, M.particle s 1)` is in a tachyonic binary collision state iff
`M.IsTachyonicStep n`. -/
theorem eventually_isTachyonicBinaryCollision_zero_one (M : MirrorOrbit) (n : ℤ) :
    ∀ᶠ s in 𝓝[<] M.tCol (n + 1),
      IsTachyonicBinaryCollision (M.particle s 0) (M.particle s 1) ↔ M.IsTachyonicStep n := by
  filter_upwards [M.eventually_particle_eq_preParticleAtCol (n + 1)] with s hs
  rw [hs]; exact M.isTachyonicBinaryCollision_preParticleAtCol_zero_one_iff n

/-- Approaching the outer collision time `M.tCol (n + 1)` from the left, the continuous-time pair
`(M.particle s 2, M.particle s 3)` is in a tachyonic binary collision state iff
`M.IsTachyonicStep n`. -/
theorem eventually_isTachyonicBinaryCollision_two_three (M : MirrorOrbit) (n : ℤ) :
    ∀ᶠ s in 𝓝[<] M.tCol (n + 1),
      IsTachyonicBinaryCollision (M.particle s 2) (M.particle s 3) ↔ M.IsTachyonicStep n := by
  filter_upwards [M.eventually_particle_eq_preParticleAtCol (n + 1)] with s hs
  rw [hs]; exact M.isTachyonicBinaryCollision_preParticleAtCol_two_three_iff n

/-- Approaching any central $2$-$3$ collision time `M.tMid n` at $x = 0$ from the left, the
colliding middle massless particles `(M.particle s 1, M.particle s 2)` are never in a tachyonic
binary collision state. -/
theorem eventually_not_isTachyonicBinaryCollision_at_tMid (M : MirrorOrbit) (n : ℤ) :
    ∀ᶠ s in 𝓝[<] M.tMid n,
      ¬ IsTachyonicBinaryCollision (M.particle s 1) (M.particle s 2) := by
  filter_upwards [Ioo_mem_nhdsLT (M.tCol_lt_tMid n)] with s hs
  rw [M.particle_eq_tCol_on_Ico hs.1.le hs.2]
  obtain ⟨-, -, -, -, hnt, -⟩ := mirrorCollision23_central (M.E₂_ne_zero n)
  have hp₁ : (⟨M.E₂ n, M.E₂ n, M.E₂_ne_zero n⟩ : RelativisticParticle) =
      M.particle (M.tCol n) 1 := by simp [particle_one, M.tCol_lt_tMid n]
  have hp₂ : (⟨M.E₂ n, -M.E₂ n, M.E₂_ne_zero n⟩ : RelativisticParticle) =
      M.particle (M.tCol n) 2 := by simp [particle_two, M.tCol_lt_tMid n]
  rwa [hp₁, hp₂] at hnt

/-! ### Complete classification of tachyonic collisions across discriminant signs -/

private noncomputable def negEnergy (M : MirrorOrbit) : MirrorOrbit where
  μ := M.μ; ℰ := -M.ℰ; sigma₁ n := -M.sigma₁ n; x₁ := M.x₁; tCol := M.tCol
  sqMass_pos := M.sqMass_pos; x₁_neg := M.x₁_neg
  sigma₁_ne_zero n := neg_ne_zero.mpr (M.sigma₁_ne_zero n)
  sigma₁_ne_two_mul n := fun h ↦ M.sigma₁_ne_two_mul n (by linarith)
  quadratic_ne_zero n := by
    simpa [show (-M.sigma₁ n) ^ 2 - 2 * -M.ℰ * -M.sigma₁ n + M.μ =
      M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ by ring] using M.quadratic_ne_zero n
  sigma₁_succ n := by
    rw [M.sigma₁_succ n, mirrorMap_def, mirrorMap_def,
      show 2 * -M.ℰ - -M.sigma₁ n = -(2 * M.ℰ - M.sigma₁ n) by ring, div_neg]
  x₁_succ n := by rw [neg_sq]; exact M.x₁_succ n
  tCol_succ := M.tCol_succ

private lemma negEnergy_discriminant (M : MirrorOrbit) :
    M.negEnergy.discriminant = M.discriminant := by
  rw [discriminant_def, discriminant_def, mirrorDiscriminant_def, mirrorDiscriminant_def]
  dsimp [negEnergy]; ring

private lemma negEnergy_tachyonicSteps (M : MirrorOrbit) :
    M.negEnergy.tachyonicSteps = M.tachyonicSteps := by
  ext n
  rw [mem_tachyonicSteps_iff, mem_tachyonicSteps_iff, isTachyonicStep_iff, isTachyonicStep_iff]
  dsimp [negEnergy]
  rw [show -M.sigma₁ n * (-M.sigma₁ n - 2 * -M.ℰ) = M.sigma₁ n * (M.sigma₁ n - 2 * M.ℰ) by ring]

private lemma bounds_of_not_isTachyonicStep_of_pos (M : MirrorOrbit) (hℰ : 0 < M.ℰ) {n : ℤ}
    (hnt : ¬ M.IsTachyonicStep n) : 0 < M.sigma₁ n ∧ M.sigma₁ n < 2 * M.ℰ := by
  rw [isTachyonicStep_iff, not_lt] at hnt
  refine ⟨?_, ?_⟩
  · rcases lt_or_gt_of_ne (M.sigma₁_ne_zero n) with hneg | hpos
    · exfalso; linarith [mul_pos_of_neg_of_neg hneg (by linarith : M.sigma₁ n - 2 * M.ℰ < 0)]
    · exact hpos
  · rcases lt_or_gt_of_ne (M.sigma₁_ne_two_mul n) with hlt | hgt
    · exact hlt
    · exfalso; linarith [mul_pos (by linarith : 0 < M.sigma₁ n) (sub_pos.mpr hgt)]

private lemma cofinal_of_discriminant_neg_of_energy_pos (M : MirrorOrbit)
    (hΔ : M.discriminant < 0) (hℰ : 0 < M.ℰ) :
    (∀ N : ℤ, ∃ n ≥ N, n ∈ M.tachyonicSteps) ∧
      (∀ N : ℤ, ∃ n ≤ N, n ∈ M.tachyonicSteps) := by
  set δ := -M.discriminant
  have hδ : 0 < δ := neg_pos.mpr hΔ
  set c := δ / (2 * M.ℰ)
  have hc : 0 < c := div_pos hδ (by positivity)
  have hquad_ge : ∀ n : ℤ, δ ≤ M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ := fun n ↦ by
    rw [← sub_sq_sub_mirrorDiscriminant, ← discriminant_def]
    linarith [sq_nonneg (M.sigma₁ n - M.ℰ)]
  refine ⟨fun N ↦ ?_, fun N ↦ ?_⟩
  · by_contra! hnone
    have hbnd : ∀ n ≥ N, 0 < M.sigma₁ n ∧ M.sigma₁ n < 2 * M.ℰ :=
      fun n hn ↦ M.bounds_of_not_isTachyonicStep_of_pos hℰ (hnone n hn)
    have hstep : ∀ n ≥ N, M.sigma₁ n + c ≤ M.sigma₁ (n + 1) := fun n hn ↦ by
      obtain ⟨hpos, hlt⟩ := hbnd n hn
      have hden_pos : 0 < 2 * M.ℰ - M.sigma₁ n := sub_pos.mpr hlt
      have hdiff : M.sigma₁ (n + 1) - M.sigma₁ n =
          (M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ) / (2 * M.ℰ - M.sigma₁ n) := by
        rw [M.sigma₁_succ n, mirrorMap_def]; field_simp; ring
      have hge : c ≤ (M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ) / (2 * M.ℰ - M.sigma₁ n) :=
        (div_le_div_of_nonneg_left hδ.le hden_pos (by linarith)).trans
          (div_le_div_of_nonneg_right (hquad_ge n) hden_pos.le)
      linarith
    have hind : ∀ k : ℕ, M.sigma₁ N + (k : ℝ) * c ≤ M.sigma₁ (N + k) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hs := hstep (N + k) (by omega)
        rw [show N + ((k + 1 : ℕ) : ℤ) = (N + k) + 1 by omega]; push_cast; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((2 * M.ℰ - M.sigma₁ N) / c)
    linarith [hind k, (div_lt_iff₀ hc).mp hk, (hbnd (N + k) (by omega)).2]
  · by_contra! hnone
    have hbnd : ∀ n ≤ N, 0 < M.sigma₁ n ∧ M.sigma₁ n < 2 * M.ℰ :=
      fun n hn ↦ M.bounds_of_not_isTachyonicStep_of_pos hℰ (hnone n hn)
    have hstep : ∀ n ≤ N, M.sigma₁ (n - 1) ≤ M.sigma₁ n - c := fun n hn ↦ by
      obtain ⟨hpos, hlt⟩ := hbnd n hn
      have hdiff : M.sigma₁ n - M.sigma₁ (n - 1) =
          (M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ) / M.sigma₁ n := by
        rw [M.sigma₁_pred n, mirrorInvMap_def]; field_simp; ring
      have hge : c ≤ (M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ) / M.sigma₁ n :=
        (div_le_div_of_nonneg_left hδ.le hpos hlt.le).trans
          (div_le_div_of_nonneg_right (hquad_ge n) hpos.le)
      linarith
    have hind : ∀ k : ℕ, M.sigma₁ (N - k) ≤ M.sigma₁ N - (k : ℝ) * c := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hs := hstep (N - k) (by omega)
        rw [show N - ((k + 1 : ℕ) : ℤ) = (N - k) - 1 by omega]; push_cast; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (M.sigma₁ N / c)
    linarith [hind k, (div_lt_iff₀ hc).mp hk, (hbnd (N - k) (by omega)).1]

/-- When $\Delta < 0$, tachyonic collisions occur arbitrarily far in the future and arbitrarily far
in the past along the bilateral orbit. -/
theorem cofinal_tachyonicSteps_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0) :
    (∀ N : ℤ, ∃ n ≥ N, n ∈ M.tachyonicSteps) ∧
      (∀ N : ℤ, ∃ n ≤ N, n ∈ M.tachyonicSteps) := by
  rcases lt_trichotomy M.ℰ 0 with hneg | hzero | hpos
  · have hpos' : 0 < M.negEnergy.ℰ := neg_pos.mpr hneg
    have hΔ' : M.negEnergy.discriminant < 0 := M.negEnergy_discriminant.trans_lt hΔ
    simpa [M.negEnergy_tachyonicSteps] using
      M.negEnergy.cofinal_of_discriminant_neg_of_energy_pos hΔ' hpos'
  · have hall : ∀ n : ℤ, n ∈ M.tachyonicSteps := fun n ↦ by
      rw [mem_tachyonicSteps_iff, isTachyonicStep_iff, hzero, mul_zero, sub_zero, ← sq]
      exact sq_pos_of_ne_zero (M.sigma₁_ne_zero n)
    exact ⟨fun N ↦ ⟨N, le_rfl, hall N⟩, fun N ↦ ⟨N, le_rfl, hall N⟩⟩
  · exact M.cofinal_of_discriminant_neg_of_energy_pos hΔ hpos

/-- When $\Delta < 0$, every bilateral mirror orbit undergoes infinitely many tachyonic collisions.
-/
theorem infinite_tachyonicSteps_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0) :
    M.tachyonicSteps.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨n, hn_ge, hn_mem⟩ := (M.cofinal_tachyonicSteps_of_discriminant_neg hΔ).1 (B + 1)
  have hn_le : n ≤ B := hB hn_mem
  omega

private lemma setOf_abs_sub_intCast_lt_one {γ : ℝ} (hγ : ∀ k : ℤ, γ ≠ (k : ℝ)) :
    {n : ℤ | |γ - (n : ℝ)| < 1} = {⌊γ⌋, ⌊γ⌋ + 1} := by
  set m : ℤ := ⌊γ⌋
  have hm_lt : (m : ℝ) < γ := lt_of_le_of_ne (Int.floor_le γ) (hγ m).symm
  have hlt_succ : γ < (m : ℝ) + 1 := Int.lt_floor_add_one γ
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, abs_lt]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h2 : (n : ℝ) < ((m + 2 : ℤ) : ℝ) := by push_cast; linarith
    have hm_le : m < n + 1 := Int.cast_lt.mp h1
    have hn_le : n < m + 2 := Int.cast_lt.mp h2
    omega
  · rcases h with rfl | rfl
    · exact ⟨by linarith, by linarith⟩
    · push_cast; exact ⟨by linarith, by linarith⟩

private lemma ncard_consecutive_pair (m : ℤ) : ({m, m + 1} : Set ℤ).ncard = 2 := by
  rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]

private lemma parabolic_energy_div_sub_eq (M : MirrorOrbit) (hΔ : M.discriminant = 0) (n : ℤ) :
    M.ℰ / (M.sigma₁ n - M.ℰ) = M.ℰ / (M.sigma₁ 0 - M.ℰ) - (n : ℝ) := by
  have hne_E : ∀ k : ℤ, M.sigma₁ k ≠ M.ℰ := fun k hk ↦ by
    have hq := M.quadratic_ne_zero k
    rw [← sub_sq_sub_mirrorDiscriminant, show mirrorDiscriminant M.μ M.ℰ = 0 from hΔ, hk] at hq
    norm_num at hq
  have hstep : ∀ k : ℤ, M.ℰ / (M.sigma₁ (k + 1) - M.ℰ) = M.ℰ / (M.sigma₁ k - M.ℰ) - 1 := fun k ↦ by
    rw [M.sigma₁_succ k]
    exact mirrorMap_parabolic_energy_div_sub M.sqMass_pos hΔ (hne_E k) (M.sigma₁_ne_two_mul k)
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep k, ih]; push_cast; ring
  | pred k ih =>
    have hs := hstep (-k - 1); rw [sub_add_cancel] at hs; push_cast at ih ⊢; linarith

/-- When $\Delta = 0$, every bilateral mirror orbit has exactly two tachyonic collisions, occurring
at consecutive integer steps `{m, m + 1}`. -/
theorem tachyonicSteps_of_discriminant_eq_zero (M : MirrorOrbit) (hΔ : M.discriminant = 0) :
    (∃ m : ℤ, M.tachyonicSteps = {m, m + 1}) ∧ M.tachyonicSteps.ncard = 2 := by
  have hℰ : M.ℰ ≠ 0 := energy_ne_zero_of_discriminant_nonneg M.sqMass_pos hΔ.symm.le
  set α : ℝ := M.ℰ / (M.sigma₁ 0 - M.ℰ)
  have hne_sub : ∀ n : ℤ, M.sigma₁ n - M.ℰ ≠ 0 := fun n h0 ↦ by
    have hq := M.quadratic_ne_zero n
    rw [← sub_sq_sub_mirrorDiscriminant, show mirrorDiscriminant M.μ M.ℰ = 0 from hΔ, h0] at hq
    norm_num at hq
  have hα_sub_ne : ∀ n : ℤ, α - (n : ℝ) ≠ 0 := fun n ↦ by
    rw [← M.parabolic_energy_div_sub_eq hΔ n]; exact div_ne_zero hℰ (hne_sub n)
  have hα_not_int : ∀ k : ℤ, α ≠ (k : ℝ) := fun k hk ↦ hα_sub_ne k (sub_eq_zero.mpr hk)
  have htach_iff : ∀ n : ℤ, M.IsTachyonicStep n ↔ |α - (n : ℝ)| < 1 := fun n ↦ by
    have hmul : M.ℰ = (α - (n : ℝ)) * (M.sigma₁ n - M.ℰ) :=
      (div_eq_iff (hne_sub n)).mp (M.parabolic_energy_div_sub_eq hΔ n)
    have hsub_eq : M.sigma₁ n - M.ℰ = M.ℰ / (α - (n : ℝ)) :=
      eq_div_of_mul_eq (hα_sub_ne n) (by linear_combination -hmul)
    rw [← M.energy_sq_lt_sigma₁_sub_sq_iff n, hsub_eq, div_pow,
      lt_div_iff₀ (sq_pos_of_ne_zero (hα_sub_ne n)),
      mul_lt_iff_lt_one_right (sq_pos_of_ne_zero hℰ), sq_lt_one_iff_abs_lt_one]
  have hset : M.tachyonicSteps = {⌊α⌋, ⌊α⌋ + 1} := by
    rw [← setOf_abs_sub_intCast_lt_one hα_not_int]; ext n; exact htach_iff n
  exact ⟨⟨⌊α⌋, hset⟩, hset ▸ ncard_consecutive_pair ⌊α⌋⟩

private lemma mobius_sigma₁_eq_zpow_mul (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) (n : ℤ) :
    mirrorMobius (mirrorAttractingPt M.μ M.ℰ) (mirrorRepellingPt M.μ M.ℰ) (M.sigma₁ n) =
      (mirrorAttractingPt M.μ M.ℰ / mirrorRepellingPt M.μ M.ℰ) ^ n *
        mirrorMobius (mirrorAttractingPt M.μ M.ℰ) (mirrorRepellingPt M.μ M.ℰ) (M.sigma₁ 0) := by
  have hΔ' : 0 ≤ mirrorDiscriminant M.μ M.ℰ := hΔ
  set a := mirrorAttractingPt M.μ M.ℰ
  set b := mirrorRepellingPt M.μ M.ℰ
  set lam := a / b
  have hlam : lam ≠ 0 :=
    div_ne_zero (mirrorAttractingPt_ne_zero M.sqMass_pos hΔ')
      (mirrorRepellingPt_ne_zero M.sqMass_pos hΔ')
  have hstep : ∀ k : ℤ, mirrorMobius a b (M.sigma₁ (k + 1)) = lam * mirrorMobius a b (M.sigma₁ k) :=
    fun k ↦ by
      rw [M.sigma₁_succ k]
      exact mirrorMobius_mirrorMap hΔ' (M.sigma₁_ne_two_mul k)
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep k, ih, zpow_add_one₀ hlam]; ring
  | pred k ih =>
    have hs := hstep (-k - 1); rw [sub_add_cancel] at hs
    have hinv : mirrorMobius a b (M.sigma₁ (-k - 1)) = lam⁻¹ * mirrorMobius a b (M.sigma₁ (-k)) :=
      by rw [hs, inv_mul_cancel_left₀ hlam]
    rw [hinv, ih, show lam⁻¹ * (lam ^ (-k : ℤ) * mirrorMobius a b (M.sigma₁ 0)) =
      (lam ^ (-k : ℤ) * lam⁻¹) * mirrorMobius a b (M.sigma₁ 0) by ring,
      ← zpow_sub_one₀ hlam (-k : ℤ)]

private lemma sigma₁_ne_mirrorRepellingPt (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) (n : ℤ) :
    M.sigma₁ n ≠ mirrorRepellingPt M.μ M.ℰ := fun heq ↦
  M.quadratic_ne_zero n <| by
    rw [← sub_sq_sub_mirrorDiscriminant, sub_sq_sub_mirrorDiscriminant_eq_mul hΔ, heq, sub_self,
      mul_zero]

private lemma mobius_sigma₁_eq_neg_quad_div (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) (n : ℤ) :
    mirrorMobius (mirrorAttractingPt M.μ M.ℰ) (mirrorRepellingPt M.μ M.ℰ) (M.sigma₁ n) =
      -((M.sigma₁ n - M.ℰ) ^ 2 - M.discriminant) /
        (mirrorRepellingPt M.μ M.ℰ - M.sigma₁ n) ^ 2 := by
  have hne_b : mirrorRepellingPt M.μ M.ℰ - M.sigma₁ n ≠ 0 :=
    sub_ne_zero.mpr (M.sigma₁_ne_mirrorRepellingPt hΔ n).symm
  rw [mirrorMobius_def, discriminant_def, sub_sq_sub_mirrorDiscriminant_eq_mul hΔ]
  field_simp; ring

/-- When $\Delta > 0$ and $(\sigma_1^0 - \mathcal{E})^2 \le \Delta$, the bilateral mirror orbit has
no tachyonic collisions (`M.tachyonicSteps = ∅`). -/
theorem tachyonicSteps_eq_empty_of_discriminant_pos (M : MirrorOrbit)
    (hΔ : 0 < M.discriminant) (hσ₀ : (M.sigma₁ 0 - M.ℰ) ^ 2 ≤ M.discriminant) :
    M.tachyonicSteps = ∅ ∧ M.tachyonicSteps.ncard = 0 := by
  have hlt₀ : (M.sigma₁ 0 - M.ℰ) ^ 2 < M.discriminant := by
    refine lt_of_le_of_ne hσ₀ fun heq ↦ M.quadratic_ne_zero 0 ?_
    rw [← sub_sq_sub_mirrorDiscriminant, ← discriminant_def, heq, sub_self]
  set a := mirrorAttractingPt M.μ M.ℰ
  set b := mirrorRepellingPt M.μ M.ℰ
  set lam := a / b
  have hlam_pos : 0 < lam := mirrorAttractingPt_div_mirrorRepellingPt_pos M.sqMass_pos hΔ
  have hz₀_pos : 0 < mirrorMobius a b (M.sigma₁ 0) := by
    rw [M.mobius_sigma₁_eq_neg_quad_div hΔ.le 0]
    exact div_pos (by linarith) (sq_pos_of_ne_zero
      (sub_ne_zero.mpr (M.sigma₁_ne_mirrorRepellingPt hΔ.le 0).symm))
  have hempty : M.tachyonicSteps = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro n hn
    rw [mem_tachyonicSteps_iff, ← M.energy_sq_lt_sigma₁_sub_sq_iff n] at hn
    have hz_pos : 0 < mirrorMobius a b (M.sigma₁ n) := by
      rw [M.mobius_sigma₁_eq_zpow_mul hΔ.le n]
      exact mul_pos (zpow_pos hlam_pos n) hz₀_pos
    rw [M.mobius_sigma₁_eq_neg_quad_div hΔ.le n] at hz_pos
    have hden_pos : 0 < (b - M.sigma₁ n) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (M.sigma₁_ne_mirrorRepellingPt hΔ.le n).symm)
    have hnum_pos : 0 < -((M.sigma₁ n - M.ℰ) ^ 2 - M.discriminant) :=
      (div_pos_iff_of_pos_right hden_pos).mp hz_pos
    have hΔ_lt : M.discriminant < M.ℰ ^ 2 := by
      rw [discriminant_def, mirrorDiscriminant_def]
      linarith [M.sqMass_pos]
    linarith
  exact ⟨hempty, by rw [hempty, Set.ncard_empty]⟩

/-- When $\Delta > 0$ and $\Delta < (\sigma_1^0 - \mathcal{E})^2$, the bilateral mirror orbit has
exactly two tachyonic collisions, occurring at consecutive integer steps `{m, m + 1}`. -/
theorem tachyonicSteps_of_discriminant_pos_of_lt (M : MirrorOrbit)
    (hΔ : 0 < M.discriminant) (hσ₀ : M.discriminant < (M.sigma₁ 0 - M.ℰ) ^ 2) :
    (∃ m : ℤ, M.tachyonicSteps = {m, m + 1}) ∧ M.tachyonicSteps.ncard = 2 := by
  have hΔ' : 0 < mirrorDiscriminant M.μ M.ℰ := hΔ
  set a := mirrorAttractingPt M.μ M.ℰ
  set b := mirrorRepellingPt M.μ M.ℰ
  set lam := a / b
  have hab : a ≠ b := mirrorAttractingPt_ne_mirrorRepellingPt hΔ'
  have hb_ne : b ≠ 0 := mirrorRepellingPt_ne_zero M.sqMass_pos hΔ'.le
  have hlam_pos : 0 < lam := mirrorAttractingPt_div_mirrorRepellingPt_pos M.sqMass_pos hΔ'
  have hlam_lt : lam < 1 := mirrorAttractingPt_div_mirrorRepellingPt_lt_one M.sqMass_pos hΔ'
  have ha_eq : a = lam * b := (div_mul_cancel₀ a hb_ne).symm
  have hsum_ab : a + b = 2 * M.ℰ := mirrorAttractingPt_add_mirrorRepellingPt M.μ M.ℰ
  set z : ℤ → ℝ := fun n ↦ mirrorMobius a b (M.sigma₁ n)
  set u₀ : ℝ := -z 0
  have hu₀_pos : 0 < u₀ := by
    dsimp only [u₀, z]; rw [M.mobius_sigma₁_eq_neg_quad_div hΔ.le 0, neg_div, neg_neg]
    exact div_pos (sub_pos.mpr hσ₀)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (M.sigma₁_ne_mirrorRepellingPt hΔ.le 0).symm))
  set u : ℤ → ℝ := fun n ↦ lam ^ n * u₀
  have hu_eq_neg_z : ∀ n : ℤ, u n = -z n := fun n ↦ by
    dsimp only [u, u₀, z]; rw [M.mobius_sigma₁_eq_zpow_mul hΔ.le n]; ring
  have hu_pos : ∀ n : ℤ, 0 < u n := fun n ↦ mul_pos (zpow_pos hlam_pos n) hu₀_pos
  have hu_ne_one : ∀ n : ℤ, u n ≠ 1 := fun n h1 ↦
    mirrorMobius_ne_neg_one hab (M.sigma₁_ne_mirrorRepellingPt hΔ.le n)
      (by linarith [hu_eq_neg_z n])
  have hσ_eq : ∀ n : ℤ, M.sigma₁ n = (a - u n * b) / (1 - u n) := fun n ↦ by
    have hinv := mirrorMobiusInv_mirrorMobius hab (M.sigma₁_ne_mirrorRepellingPt hΔ.le n)
    have hz : mirrorMobius a b (M.sigma₁ n) = -u n := by
      have h := hu_eq_neg_z n; dsimp only [z] at h; linarith
    rw [← hinv, mirrorMobiusInv_def, hz]; ring
  have hprod_eq : ∀ n : ℤ, M.sigma₁ n * (M.sigma₁ n - 2 * M.ℰ) =
      b ^ 2 * ((u n - lam) * (1 - lam * u n)) / (1 - u n) ^ 2 := fun n ↦ by
    have hd : 1 - u n ≠ 0 := sub_ne_zero.mpr (hu_ne_one n).symm
    rw [hσ_eq n, ← hsum_ab, ha_eq]; field_simp; ring
  have htach_u : ∀ n : ℤ, M.IsTachyonicStep n ↔ lam < u n ∧ lam * u n < 1 := fun n ↦ by
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb_ne
    have hd2 : 0 < (1 - u n) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hu_ne_one n).symm)
    rw [isTachyonicStep_iff, hprod_eq n, div_pos_iff_of_pos_right hd2,
      mul_pos_iff_of_pos_left hb2]
    refine ⟨fun hmul ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)⟩
    · by_contra! hle
      have hlu : lam * u n < 1 := (mul_le_mul_of_nonneg_left hle hlam_pos.le).trans_lt
        (by simpa using mul_lt_mul hlam_lt hlam_lt.le hlam_pos zero_le_one)
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr hlu).le]
    · by_contra! hge
      have hlt_mul : lam * lam < lam * u n :=
        (mul_lt_mul hlam_lt hlam_lt.le hlam_pos zero_le_one).trans_le (by simpa using hge)
      linarith [mul_nonpos_of_nonneg_of_nonpos
        (sub_pos.mpr (lt_of_mul_lt_mul_left hlt_mul hlam_pos.le)).le (sub_nonpos.mpr hge)]
  set L : ℝ := -Real.log lam
  have hL_pos : 0 < L := neg_pos.mpr (Real.log_neg hlam_pos hlam_lt)
  set β : ℝ := Real.log u₀ / L
  have hlog_u : ∀ n : ℤ, Real.log (u n) = (β - (n : ℝ)) * L := fun n ↦ by
    rw [show u n = lam ^ n * u₀ from rfl, Real.log_mul (zpow_pos hlam_pos n).ne' hu₀_pos.ne',
      Real.log_zpow, show Real.log lam = -L by dsimp [L]; ring,
      show Real.log u₀ = β * L from (div_mul_cancel₀ _ hL_pos.ne').symm]
    ring
  have hβ_not_int : ∀ k : ℤ, β ≠ (k : ℝ) := fun k hk ↦
    hu_ne_one k <| Real.log_injOn_pos (hu_pos k) zero_lt_one <| by
      rw [hlog_u k, hk, sub_self, zero_mul, Real.log_one]
  have htach_iff : ∀ n : ℤ, M.IsTachyonicStep n ↔ |β - (n : ℝ)| < 1 := fun n ↦ by
    rw [htach_u n, abs_lt]
    have h1 : lam < u n ↔ -1 < β - (n : ℝ) := by
      rw [← Real.log_lt_log_iff hlam_pos (hu_pos n), hlog_u n,
        show Real.log lam = (-1 : ℝ) * L by dsimp [L]; ring, mul_lt_mul_iff_left₀ hL_pos]
    have h2 : lam * u n < 1 ↔ β - (n : ℝ) < 1 := by
      rw [← Real.log_lt_log_iff (mul_pos hlam_pos (hu_pos n)) zero_lt_one,
        Real.log_mul hlam_pos.ne' (hu_pos n).ne', Real.log_one, hlog_u n,
        show Real.log lam + (β - (n : ℝ)) * L = (β - (n : ℝ) - 1) * L by dsimp [L]; ring,
        show (0 : ℝ) = 0 * L by ring, mul_lt_mul_iff_left₀ hL_pos, sub_neg]
    rw [h1, h2]
  have hset : M.tachyonicSteps = {⌊β⌋, ⌊β⌋ + 1} := by
    rw [← setOf_abs_sub_intCast_lt_one hβ_not_int]; ext n; exact htach_iff n
  exact ⟨⟨⌊β⌋, hset⟩, hset ▸ ncard_consecutive_pair ⌊β⌋⟩

/-- When $\Delta > 0$, a bilateral mirror orbit has tachyonic collisions if and only if
$\Delta < (\sigma_1^0 - \mathcal{E})^2$. -/
theorem nonempty_tachyonicSteps_iff_of_discriminant_pos (M : MirrorOrbit)
    (hΔ : 0 < M.discriminant) :
    M.tachyonicSteps.Nonempty ↔ M.discriminant < (M.sigma₁ 0 - M.ℰ) ^ 2 := by
  refine ⟨fun hne ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra! hle
    rw [(M.tachyonicSteps_eq_empty_of_discriminant_pos hΔ hle).1] at hne
    exact Set.not_nonempty_empty hne
  · obtain ⟨⟨m, hm⟩, -⟩ := M.tachyonicSteps_of_discriminant_pos_of_lt hΔ hlt
    exact hm ▸ ⟨m, Set.mem_insert m {m + 1}⟩

/-- Complete characterization and cardinalities of tachyonic collisions for a $4$-particle mirror
orbit:
1. on a left neighborhood of `M.tCol (n + 1)`, the binary $1$-$2$ collision is tachyonic if and
   only if $0 < \sigma_1^n (\sigma_1^n - 2 \mathcal{E})$;
2. if $\Delta < 0$, the orbit has infinitely many tachyonic collisions;
3. if $\Delta = 0$, the orbit has exactly two tachyonic collisions, and they are consecutive;
4. if $\Delta > 0$, the orbit has tachyonic collisions if and only if
   $\Delta < (\sigma_1^0 - \mathcal{E})^2$, in which case there are exactly two tachyonic
   collisions and they are consecutive. -/
theorem thmCondTach (M : MirrorOrbit) :
    (∀ n : ℤ, ∀ᶠ s in 𝓝[<] M.tCol (n + 1),
      IsTachyonicBinaryCollision (M.particle s 0) (M.particle s 1) ↔
        0 < M.sigma₁ n * (M.sigma₁ n - 2 * M.ℰ)) ∧
      (M.discriminant < 0 → M.tachyonicSteps.Infinite) ∧
      (M.discriminant = 0 →
        (∃ m : ℤ, M.tachyonicSteps = {m, m + 1}) ∧ M.tachyonicSteps.ncard = 2) ∧
      (0 < M.discriminant →
        (M.tachyonicSteps.Nonempty ↔ M.discriminant < (M.sigma₁ 0 - M.ℰ) ^ 2) ∧
          (M.discriminant < (M.sigma₁ 0 - M.ℰ) ^ 2 →
            (∃ m : ℤ, M.tachyonicSteps = {m, m + 1}) ∧ M.tachyonicSteps.ncard = 2)) :=
  ⟨M.eventually_isTachyonicBinaryCollision_zero_one,
    M.infinite_tachyonicSteps_of_discriminant_neg,
    M.tachyonicSteps_of_discriminant_eq_zero,
    fun hΔ ↦ ⟨M.nonempty_tachyonicSteps_iff_of_discriminant_pos hΔ,
      M.tachyonicSteps_of_discriminant_pos_of_lt hΔ⟩⟩

/-! ### Positivity of $\kappa$, spatial scaling bounds, and gravitational scale estimation -/

/-- Every bilateral mirror orbit possessing at least one tachyonic collision satisfies
$E_2^0 \sigma_1^0 < 0$ and $0 < \kappa$. -/
theorem kappa_pos_of_tachyonic (M : MirrorOrbit) (htach : M.tachyonicSteps.Nonempty) :
    M.E₂ 0 * M.sigma₁ 0 < 0 ∧ 0 < M.kappa := by
  have hlt : M.discriminant < (M.sigma₁ 0 - M.ℰ) ^ 2 := by
    rcases lt_trichotomy M.discriminant 0 with hneg | hzero | hpos
    · exact hneg.trans_le (sq_nonneg _)
    · rw [hzero]; refine lt_of_le_of_ne (sq_nonneg _) fun h0 ↦ M.quadratic_ne_zero 0 ?_
      rw [← sub_sq_sub_mirrorDiscriminant, ← discriminant_def, hzero, ← h0, sub_zero]
    · exact (M.nonempty_tachyonicSteps_iff_of_discriminant_pos hpos).mp htach
  have hprod_neg : M.E₂ 0 * M.sigma₁ 0 < 0 := by linarith [M.two_mul_E₂_mul_sigma₁_eq_sub 0]
  have hσ0 : M.sigma₁ 0 ≠ 0 := M.sigma₁_ne_zero 0
  have hκ_eq : M.kappa = (-2 * (M.E₂ 0 * M.sigma₁ 0)) / M.sigma₁ 0 ^ 2 := by
    rw [kappa_def]; field_simp
  exact ⟨hprod_neg, hκ_eq ▸ div_pos (by linarith) (sq_pos_of_ne_zero hσ0)⟩

/-- Every bilateral mirror orbit possessing at least one tachyonic collision has strictly positive
discrete constant of motion $0 < k$. -/
theorem constOfMotion_pos_of_tachyonic (M : MirrorOrbit) (htach : M.tachyonicSteps.Nonempty) :
    0 < M.constOfMotion := by
  rw [M.constOfMotion_eq_neg_x₁_mul_kappa_div_two]
  have hκ : 0 < M.kappa := (M.kappa_pos_of_tachyonic htach).2
  have hx : 0 < -M.x₁ 0 := neg_pos.mpr (M.x₁_neg 0)
  positivity

end MirrorOrbit

/-- For $\mu > 0$, $-\mathcal{E}^2 \le \Delta = \mathcal{E}^2 - \mu$, and
$0 < \sigma (\sigma - 2 \mathcal{E})$, the denominator $(\sigma - \mathcal{E})^2 - \Delta$ exceeds
$\mu > 0$ and the scaling function satisfies
$\sigma^2 / ((\sigma - \mathcal{E})^2 - \Delta) < 4 \mathcal{E}^2 / \mu$. -/
theorem tachyonic_pos_scale_pos_and_lt {μ ℰ σ : ℝ}
    (hμ : 0 < μ) (hΔ : -ℰ ^ 2 ≤ mirrorDiscriminant μ ℰ) (hσ : 0 < σ * (σ - 2 * ℰ)) :
    μ < (σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ ∧
      σ ^ 2 / ((σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ) < 4 * ℰ ^ 2 / μ := by
  have hμ_le : μ ≤ 2 * ℰ ^ 2 := by rw [mirrorDiscriminant_def] at hΔ; linarith
  have hden_eq : (σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ = σ * (σ - 2 * ℰ) + μ := by
    rw [sub_sq_sub_mirrorDiscriminant]; ring
  have hμ_lt_den : μ < (σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ := by linarith
  have hden_pos : 0 < (σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ := hμ.trans hμ_lt_den
  have hid : 4 * ℰ ^ 2 * ((σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ) - σ ^ 2 * μ =
      2 * (2 * ℰ ^ 2 - μ) * (σ * (σ - 2 * ℰ)) + μ * (σ - 2 * ℰ) ^ 2 := by rw [hden_eq]; ring
  have h1 : 0 ≤ 2 * (2 * ℰ ^ 2 - μ) * (σ * (σ - 2 * ℰ)) := mul_nonneg (by linarith) hσ.le
  have h2 : 0 < μ * (σ - 2 * ℰ) ^ 2 := mul_pos hμ (sq_pos_of_ne_zero (right_ne_zero_of_mul hσ.ne'))
  exact ⟨hμ_lt_den, (div_lt_div_iff₀ hden_pos hμ).mpr (by linarith)⟩

namespace MirrorOrbit

/-- Strict spatial position-ratio bound $x_1^n / x_1^0 < 4 \kappa \mathcal{E}^2 / \mu$ when
$-\mathcal{E}^2 \le \Delta$ and step `n` is tachyonic. -/
theorem propEscalaTach_lt (M : MirrorOrbit) {n : ℤ}
    (hΔ : -M.ℰ ^ 2 ≤ M.discriminant) (hn : M.IsTachyonicStep n) :
    M.x₁ n / M.x₁ 0 < 4 * M.kappa * M.ℰ ^ 2 / M.μ := by
  have hκ : 0 < M.kappa := (M.kappa_pos_of_tachyonic ⟨n, hn⟩).2
  have hlt := (tachyonic_pos_scale_pos_and_lt M.sqMass_pos hΔ hn).2
  calc
    M.x₁ n / M.x₁ 0 = M.kappa * (M.sigma₁ n ^ 2 / ((M.sigma₁ n - M.ℰ) ^ 2 - M.discriminant)) :=
      M.x₁_div_x₁_zero n
    _ < M.kappa * (4 * M.ℰ ^ 2 / M.μ) := mul_lt_mul_of_pos_left hlt hκ
    _ = 4 * M.kappa * M.ℰ ^ 2 / M.μ := by ring

/-- Spatial position-ratio upper bound $x_1^n / x_1^0 \le 4 \kappa \mathcal{E}^2 / \mu$ when
$-\mathcal{E}^2 \le \Delta$ and step `n` is tachyonic. -/
theorem propEscalaTach (M : MirrorOrbit) {n : ℤ}
    (hΔ : -M.ℰ ^ 2 ≤ M.discriminant) (hn : M.IsTachyonicStep n) :
    M.x₁ n / M.x₁ 0 ≤ 4 * M.kappa * M.ℰ ^ 2 / M.μ :=
  (M.propEscalaTach_lt hΔ hn).le

/-- At the physical collision site `M.x₁ (n + 1)` where the tachyonic state `M.sigma₁ n` collides
(at time `M.tCol (n + 1)`), the position ratio satisfies $x_1^{n + 1} / x_1^0 < \kappa$ and, when
$-\mathcal{E}^2 \le \Delta$, $x_1^{n + 1} / x_1^0 \le 4 \kappa \mathcal{E}^2 / \mu$. -/
theorem propEscalaTach_collisionSite (M : MirrorOrbit) {n : ℤ}
    (hΔ : -M.ℰ ^ 2 ≤ M.discriminant) (hn : M.IsTachyonicStep n) :
    M.x₁ (n + 1) / M.x₁ 0 < M.kappa ∧
      M.x₁ (n + 1) / M.x₁ 0 ≤ 4 * M.kappa * M.ℰ ^ 2 / M.μ := by
  have hκ : 0 < M.kappa := (M.kappa_pos_of_tachyonic ⟨n, hn⟩).2
  have hμ_lt_den := (tachyonic_pos_scale_pos_and_lt M.sqMass_pos hΔ hn).1
  have hdiv_lt_one : M.μ / ((M.sigma₁ n - M.ℰ) ^ 2 - M.discriminant) < 1 :=
    (div_lt_one (M.sqMass_pos.trans hμ_lt_den)).mpr hμ_lt_den
  have hlt_κ : M.x₁ (n + 1) / M.x₁ 0 < M.kappa := by
    simpa [M.x₁_succ_div_x₁_zero n] using mul_lt_mul_of_pos_left hdiv_lt_one hκ
  have hμ_le : M.μ ≤ 2 * M.ℰ ^ 2 := by
    rw [discriminant_def, mirrorDiscriminant_def] at hΔ; linarith
  have hκ_le : M.kappa ≤ 4 * M.kappa * M.ℰ ^ 2 / M.μ :=
    (le_div_iff₀ M.sqMass_pos).mpr (by nlinarith [M.sqMass_pos])
  exact ⟨hlt_κ, hlt_κ.le.trans hκ_le⟩

/-- In the parabolic zero-discriminant regime $\Delta = 0$, every tachyonic step `n` satisfies both
$|x_1^n| \le 8 |k|$ and $|x_1^{n + 1}| \le 8 |k|$, where $k = x_1^0 E_2^0 / \sigma_1^0$ is the
discrete constant of motion. -/
theorem abs_x₁_le_eight_mul_constOfMotion_of_discriminant_eq_zero (M : MirrorOrbit) {n : ℤ}
    (hΔ : M.discriminant = 0) (hn : M.IsTachyonicStep n) :
    |M.x₁ n| ≤ 8 * |M.constOfMotion| ∧ |M.x₁ (n + 1)| ≤ 8 * |M.constOfMotion| := by
  have hΔ_ge : -M.ℰ ^ 2 ≤ M.discriminant := by rw [hΔ]; linarith [sq_nonneg M.ℰ]
  have hℰ2_eq : M.ℰ ^ 2 = M.μ := by rw [discriminant_def, mirrorDiscriminant_def] at hΔ; linarith
  have hrhs : 4 * M.kappa * M.ℰ ^ 2 / M.μ = 4 * M.kappa := by
    rw [hℰ2_eq, mul_div_cancel_right₀ _ M.sqMass_pos.ne']
  have hk_pos : 0 < M.constOfMotion := M.constOfMotion_pos_of_tachyonic ⟨n, hn⟩
  have hx0_abs : |M.x₁ 0| = -M.x₁ 0 := abs_of_neg (M.x₁_neg 0)
  have hx0_pos : 0 < |M.x₁ 0| := abs_pos.mpr (M.x₁_neg 0).ne
  have hk_abs : 2 * |M.constOfMotion| = |M.x₁ 0| * M.kappa := by
    rw [abs_of_pos hk_pos, M.constOfMotion_eq_neg_x₁_mul_kappa_div_two, hx0_abs]; ring
  have hconv : ∀ m : ℤ, M.x₁ m / M.x₁ 0 ≤ 4 * M.kappa → |M.x₁ m| ≤ 8 * |M.constOfMotion| :=
    fun m hm ↦ by
      have hdiv : |M.x₁ m| / |M.x₁ 0| = M.x₁ m / M.x₁ 0 := by
        rw [abs_of_neg (M.x₁_neg m), hx0_abs, neg_div_neg_eq]
      linarith [(div_le_iff₀ hx0_pos).mp (hdiv.trans_le hm)]
  exact ⟨hconv n (hrhs ▸ M.propEscalaTach hΔ_ge hn),
    hconv (n + 1) (hrhs ▸ (M.propEscalaTach_collisionSite hΔ_ge hn).2)⟩

/-- Gravitational scale bound for a parabolic ($\Delta = 0$) mirror orbit under the asymptotic
Newtonian potential identification $|k| = G |\mathcal{E}| / 4$ with outer particle mass
$m = \sqrt{\mu} \ge 0$: every tachyonic step `n` satisfies $|x_1^n| \le 2 G |\mathcal{E}|$,
$|x_1^{n + 1}| \le 2 G |\mathcal{E}|$, and $2 G |\mathcal{E}| = 2 G m$. -/
theorem tachyonic_gravitational_scale_bound (M : MirrorOrbit) {G m : ℝ} {n : ℤ}
    (hΔ : M.discriminant = 0) (hn : M.IsTachyonicStep n)
    (hm : 0 ≤ m) (hm_sq : m ^ 2 = M.μ) (hk : |M.constOfMotion| = G * |M.ℰ| / 4) :
    |M.x₁ n| ≤ 2 * G * |M.ℰ| ∧
      |M.x₁ (n + 1)| ≤ 2 * G * |M.ℰ| ∧
      2 * G * |M.ℰ| = 2 * G * m := by
  obtain ⟨hb1, hb2⟩ := M.abs_x₁_le_eight_mul_constOfMotion_of_discriminant_eq_zero hΔ hn
  have h8k : 8 * |M.constOfMotion| = 2 * G * |M.ℰ| := by rw [hk]; ring
  have hℰ_sq : M.ℰ ^ 2 = m ^ 2 := by
    rw [discriminant_def, mirrorDiscriminant_def] at hΔ; linarith
  have habs_ℰ : |M.ℰ| = m := by rw [← Real.sqrt_sq_eq_abs, hℰ_sq, Real.sqrt_sq hm]
  exact ⟨h8k ▸ hb1, h8k ▸ hb2, by rw [habs_ℰ]⟩

/-- At the physical collision site of any tachyonic step `n` in a parabolic ($\Delta = 0$) mirror
orbit with $|k| = G |\mathcal{E}| / 4$ and $m = \sqrt{\mu} \ge 0$, the outer-particle separation
$R = x_4^{n + 1} - x_1^{n + 1} = -2 x_1^{n + 1}$ satisfies $x_4^{n + 1} - x_1^{n + 1} < G m$ (and
in particular $x_4^{n + 1} - x_1^{n + 1} < 2 G m$). -/
theorem separation_lt_of_discriminant_eq_zero (M : MirrorOrbit) {G m : ℝ} {n : ℤ}
    (hΔ : M.discriminant = 0) (hn : M.IsTachyonicStep n)
    (hm : 0 ≤ m) (hm_sq : m ^ 2 = M.μ) (hk : |M.constOfMotion| = G * |M.ℰ| / 4) :
    M.x₄ (n + 1) - M.x₁ (n + 1) < G * m ∧
      M.x₄ (n + 1) - M.x₁ (n + 1) < 2 * G * m := by
  have hΔ_ge : -M.ℰ ^ 2 ≤ M.discriminant := by rw [hΔ]; linarith [sq_nonneg M.ℰ]
  have hlt_κ : M.x₁ (n + 1) / M.x₁ 0 < M.kappa := (M.propEscalaTach_collisionSite hΔ_ge hn).1
  have hk_pos : 0 < M.constOfMotion := M.constOfMotion_pos_of_tachyonic ⟨n, hn⟩
  have hx0_pos : 0 < -M.x₁ 0 := neg_pos.mpr (M.x₁_neg 0)
  have hx_lt : -M.x₁ (n + 1) < M.kappa * (-M.x₁ 0) :=
    (div_lt_iff₀ hx0_pos).mp ((neg_div_neg_eq _ _).trans_lt hlt_κ)
  have hk_eq : M.kappa * (-M.x₁ 0) = 2 * |M.constOfMotion| := by
    rw [abs_of_pos hk_pos, M.constOfMotion_eq_neg_x₁_mul_kappa_div_two]; ring
  have habs_ℰ : |M.ℰ| = m := by
    have hℰ_sq : M.ℰ ^ 2 = m ^ 2 := by
      rw [discriminant_def, mirrorDiscriminant_def] at hΔ; linarith
    rw [← Real.sqrt_sq_eq_abs, hℰ_sq, Real.sqrt_sq hm]
  have hGm_pos : 0 < G * m := by
    have hpos : 0 < G * |M.ℰ| / 4 := hk ▸ abs_pos.mpr hk_pos.ne'
    rw [habs_ℰ] at hpos; linarith
  have hsep : M.x₄ (n + 1) - M.x₁ (n + 1) = 2 * (-M.x₁ (n + 1)) := by rw [x₄_def]; ring
  have h4k : 4 * |M.constOfMotion| = G * m := by rw [hk, habs_ℰ]; ring
  exact ⟨by linarith, by linarith⟩

/-! ### Explicit intended-domain witnesses and hypothesis-sharpness benchmarks -/

/-- Along the explicit $\Delta = -1 < 0$ zero-energy orbit `MirrorOrbit.zeroEnergyNegDiscr`
($\mu = 1$, $\mathcal{E} = 0$, $\sigma_1^0 = 2$), every integer step is tachyonic:
`tachyonicSteps = Set.univ`. -/
theorem zeroEnergyNegDiscr_tachyonicSteps :
    MirrorOrbit.zeroEnergyNegDiscr.tachyonicSteps = Set.univ := by
  ext n
  simp only [mem_tachyonicSteps_iff, isTachyonicStep_iff, zeroEnergyNegDiscr_ℰ, mul_zero, sub_zero,
    ← sq, Set.mem_univ, iff_true]
  exact sq_pos_of_ne_zero (MirrorOrbit.zeroEnergyNegDiscr.sigma₁_ne_zero n)

/-- Hypothesis-sharpness benchmark for `propEscalaTach`: `MirrorOrbit.zeroEnergyNegDiscr` violates
$-\mathcal{E}^2 \le \Delta$ ($0 \not\le -1$), has tachyonic step `n = 0`, and fails the conclusion
$x_1^0 / x_1^0 \le 4 \kappa \mathcal{E}^2 / \mu$ ($1 \not\le 0$). -/
theorem zeroEnergyNegDiscr_not_propEscalaTach_bound :
    MirrorOrbit.zeroEnergyNegDiscr.IsTachyonicStep 0 ∧
      MirrorOrbit.zeroEnergyNegDiscr.discriminant < -MirrorOrbit.zeroEnergyNegDiscr.ℰ ^ 2 ∧
      ¬ (MirrorOrbit.zeroEnergyNegDiscr.x₁ 0 / MirrorOrbit.zeroEnergyNegDiscr.x₁ 0 ≤
        4 * MirrorOrbit.zeroEnergyNegDiscr.kappa * MirrorOrbit.zeroEnergyNegDiscr.ℰ ^ 2 /
          MirrorOrbit.zeroEnergyNegDiscr.μ) := by
  refine ⟨by rw [← mem_tachyonicSteps_iff, zeroEnergyNegDiscr_tachyonicSteps]; trivial,
    by simp, ?_⟩
  rw [zeroEnergyNegDiscr_x₁_zero, zeroEnergyNegDiscr_ℰ, zeroEnergyNegDiscr_μ]
  norm_num

private lemma tachyonicSteps_eq_zero_one (M : MirrorOrbit)
    (hex : ∃ m : ℤ, M.tachyonicSteps = {m, m + 1})
    (ht0 : M.IsTachyonicStep 0) (ht1 : M.IsTachyonicStep 1) :
    M.tachyonicSteps = {0, 1} := by
  obtain ⟨m, hm⟩ := hex
  have h0m : (0 : ℤ) ∈ ({m, m + 1} : Set ℤ) := hm ▸ ht0
  have h1m : (1 : ℤ) ∈ ({m, m + 1} : Set ℤ) := hm ▸ ht1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0m h1m
  have hm0 : m = 0 := by omega
  simpa [hm0] using hm

/-- Explicit parabolic ($\Delta = 0$) `MirrorOrbit` with $\mu = 1$, $\mathcal{E} = 1$,
$\sigma_1^0 = 3$, $x_1^0 = -1$, and $t_0 = 0$. -/
noncomputable def parabolicThreeMulOrbit : MirrorOrbit :=
  MirrorOrbit.ofInitial 0 one_pos (by norm_num : (-1 : ℝ) < 0)
    (isRegularMirrorInitial_three_mul_of_discriminant_eq_zero one_pos
      (by rw [mirrorDiscriminant_def]; norm_num : mirrorDiscriminant 1 1 = 0))

/-- Verification on `parabolicThreeMulOrbit` ($\Delta = 0$): its tachyonic collision steps are
precisely $\{0, 1\}$, $\kappa = 4 / 9 > 0$, and the spatial scaling bound holds at both tachyonic
steps. -/
theorem parabolicThreeMulOrbit_tachyonicSteps :
    parabolicThreeMulOrbit.discriminant = 0 ∧
      parabolicThreeMulOrbit.tachyonicSteps = {0, 1} ∧
      parabolicThreeMulOrbit.kappa = 4 / 9 ∧
      parabolicThreeMulOrbit.x₁ 0 / parabolicThreeMulOrbit.x₁ 0 ≤
        4 * parabolicThreeMulOrbit.kappa * parabolicThreeMulOrbit.ℰ ^ 2 /
          parabolicThreeMulOrbit.μ ∧
      parabolicThreeMulOrbit.x₁ 1 / parabolicThreeMulOrbit.x₁ 0 ≤
        4 * parabolicThreeMulOrbit.kappa * parabolicThreeMulOrbit.ℰ ^ 2 /
          parabolicThreeMulOrbit.μ := by
  have hμ : parabolicThreeMulOrbit.μ = 1 := rfl
  have hℰ : parabolicThreeMulOrbit.ℰ = 1 := rfl
  have hσ₀ : parabolicThreeMulOrbit.sigma₁ 0 = 3 := by change (3 : ℝ) * 1 = 3; norm_num
  have hΔ : parabolicThreeMulOrbit.discriminant = 0 := by
    rw [discriminant_def, hμ, hℰ, mirrorDiscriminant_def]; norm_num
  have hσ₁ : parabolicThreeMulOrbit.sigma₁ 1 = -1 := by
    have hs := parabolicThreeMulOrbit.sigma₁_succ 0
    rw [zero_add, hσ₀, hμ, hℰ, mirrorMap_def] at hs; linarith
  have ht0 : parabolicThreeMulOrbit.IsTachyonicStep 0 := by
    rw [isTachyonicStep_iff, hσ₀, hℰ]; norm_num
  have ht1 : parabolicThreeMulOrbit.IsTachyonicStep 1 := by
    rw [isTachyonicStep_iff, hσ₁, hℰ]; norm_num
  have hset := parabolicThreeMulOrbit.tachyonicSteps_eq_zero_one
    (parabolicThreeMulOrbit.tachyonicSteps_of_discriminant_eq_zero hΔ).1 ht0 ht1
  have hκ : parabolicThreeMulOrbit.kappa = 4 / 9 := by
    rw [kappa_def, E₂_def, hℰ, hμ, hσ₀]; norm_num
  have hΔ_ge : -parabolicThreeMulOrbit.ℰ ^ 2 ≤ parabolicThreeMulOrbit.discriminant := by
    rw [hΔ, hℰ]; norm_num
  exact ⟨hΔ, hset, hκ, parabolicThreeMulOrbit.propEscalaTach hΔ_ge ht0,
    parabolicThreeMulOrbit.propEscalaTach hΔ_ge ht1⟩

/-- Explicit positive-discriminant ($\Delta = 3 > 0$) `MirrorOrbit` with $\mu = 1$,
$\mathcal{E} = 2$, $\sigma_1^0 = 2$ inside the fixed-point interval ($(\sigma_1^0 -
\mathcal{E})^2 = 0 < 3$), $x_1^0 = -1$, and $t_0 = 0$. -/
noncomputable def posDiscrNoTachOrbit : MirrorOrbit :=
  MirrorOrbit.ofInitial 0 one_pos (by norm_num : (-1 : ℝ) < 0)
    (isRegularMirrorInitial_energy_of_discriminant_pos one_pos
      (by rw [mirrorDiscriminant_def]; norm_num : 0 < mirrorDiscriminant 1 2))

/-- Verification on `posDiscrNoTachOrbit` ($\Delta = 3 > 0$, $(\sigma_1^0 - \mathcal{E})^2 \le
\Delta$): the orbit has zero tachyonic collisions and negative $\kappa = -3 / 4 < 0$ (confirming
that `tachyonicSteps.Nonempty` in `kappa_pos_of_tachyonic` cannot be omitted). -/
theorem posDiscrNoTachOrbit_tachyonicSteps :
    0 < posDiscrNoTachOrbit.discriminant ∧
      posDiscrNoTachOrbit.tachyonicSteps = ∅ ∧
      posDiscrNoTachOrbit.kappa = -3 / 4 := by
  have hμ : posDiscrNoTachOrbit.μ = 1 := rfl
  have hℰ : posDiscrNoTachOrbit.ℰ = 2 := rfl
  have hσ₀ : posDiscrNoTachOrbit.sigma₁ 0 = 2 := rfl
  have hΔ : posDiscrNoTachOrbit.discriminant = 3 := by
    rw [discriminant_def, hμ, hℰ, mirrorDiscriminant_def]; norm_num
  have hΔ_pos : 0 < posDiscrNoTachOrbit.discriminant := by linarith
  have hle : (posDiscrNoTachOrbit.sigma₁ 0 - posDiscrNoTachOrbit.ℰ) ^ 2 ≤
      posDiscrNoTachOrbit.discriminant := by rw [hσ₀, hℰ, hΔ]; norm_num
  have hκ : posDiscrNoTachOrbit.kappa = -3 / 4 := by
    rw [kappa_def, E₂_def, hℰ, hμ, hσ₀]; norm_num
  exact ⟨hΔ_pos, (posDiscrNoTachOrbit.tachyonicSteps_eq_empty_of_discriminant_pos hΔ_pos hle).1,
    hκ⟩

/-- Explicit regularity of $\sigma_0 = 5$ for $\mu = 3$, $\mathcal{E} = 2$ ($\Delta = 1 > 0$)
outside the fixed-point interval $[1, 3]$. -/
theorem isRegularMirrorInitial_three_two_five : IsRegularMirrorInitial 3 2 5 := by
  let seq : ℤ → ℝ := fun n ↦ (1 - 6 * (1 / 3 : ℝ) ^ n) / (1 - 2 * (1 / 3 : ℝ) ^ n)
  have hpow_ne_two : ∀ m : ℤ, (3 : ℝ) ^ m ≠ 2 := fun m hm ↦ by
    rcases le_or_gt m 0 with hle | hgt
    · linarith [zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 3) hle]
    · have h3 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : (1 : ℤ) ≤ m)
      norm_num at h3; linarith
  have hd_ne : ∀ n : ℤ, 1 - 2 * (1 / 3 : ℝ) ^ n ≠ 0 := fun n h0 ↦ by
    have hp : (1 / 3 : ℝ) ^ n * (3 : ℝ) ^ n = 1 := by
      rw [one_div, inv_zpow, inv_mul_cancel₀ (zpow_pos (by norm_num) n).ne']
    exact hpow_ne_two n (by linear_combination (3 : ℝ) ^ n * h0 + 2 * hp)
  have hseq_ne : ∀ n : ℤ, seq n ≠ 0 ∧ seq n ≠ 2 * 2 := fun n ↦ by
    have hd : 1 - 2 * (1 / 3 : ℝ) ^ n ≠ 0 := hd_ne n
    refine ⟨fun h0 ↦ ?_, fun h4 ↦ ?_⟩
    · have hnum : 1 - 6 * (1 / 3 : ℝ) ^ n = 0 := (div_eq_zero_iff.mp h0).resolve_right hd
      have hshift : (1 / 3 : ℝ) ^ n = (1 / 3 : ℝ) ^ (n - 1) * (1 / 3 : ℝ) := by
        rw [← zpow_add_one₀ (by norm_num), sub_add_cancel]
      exact hd_ne (n - 1) (by linarith)
    · have heq : 1 - 6 * (1 / 3 : ℝ) ^ n = 4 * (1 - 2 * (1 / 3 : ℝ) ^ n) :=
        (div_eq_iff hd).mp (by linarith : seq n = 4)
      exact hd_ne (n + 1) (by linarith [zpow_add_one₀ (by norm_num : (1 / 3 : ℝ) ≠ 0) n])
  have hmap : ∀ n : ℤ, mirrorMap 3 2 (seq n) = seq (n + 1) := fun n ↦ by
    have hd1 : 1 - 2 * (1 / 3 : ℝ) ^ n ≠ 0 := hd_ne n
    have hpow : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by
      rw [zpow_add_one₀ (by norm_num)]; ring
    have hd2' : 1 - 2 * (1 / 3 * (1 / 3 : ℝ) ^ n) ≠ 0 := hpow ▸ hd_ne (n + 1)
    have hsub : 2 * 2 - (1 - 6 * (1 / 3 : ℝ) ^ n) / (1 - 2 * (1 / 3 : ℝ) ^ n) =
        3 * (1 - 2 * (1 / 3 * (1 / 3 : ℝ) ^ n)) / (1 - 2 * (1 / 3 : ℝ) ^ n) := by field_simp; ring
    rw [mirrorMap_def]; dsimp only [seq]; rw [hpow, hsub]; field_simp; ring
  have hinv : ∀ n : ℤ, mirrorInvMap 3 2 (seq n) = seq (n - 1) := fun n ↦ by
    have hs := hmap (n - 1); rw [sub_add_cancel] at hs
    rw [← hs, (mirrorInvMap_mirrorMap (by norm_num : (0 : ℝ) < 3) (hseq_ne (n - 1)).2).2]
  have hiter : ∀ n : ℤ, mirrorIter 3 2 n 5 = seq n := fun n ↦ by
    have h0 : (5 : ℝ) = seq 0 := by dsimp [seq]; norm_num
    cases n with
    | ofNat k =>
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        rw [mirrorIter_ofNat, Function.iterate_succ_apply']
        rw [mirrorIter_ofNat] at ih; rw [ih]; exact hmap (Int.ofNat k)
    | negSucc k =>
      induction k with
      | zero => rw [mirrorIter_negSucc, Function.iterate_one, h0]; exact hinv 0
      | succ k ih =>
        rw [mirrorIter_negSucc, Function.iterate_succ_apply']
        rw [mirrorIter_negSucc] at ih; rw [ih]; exact hinv (Int.negSucc k)
  exact isRegularMirrorInitial_iff.mpr ⟨fun n ↦ hiter n ▸ hseq_ne n, by norm_num⟩

/-- Explicit positive-discriminant ($\Delta = 1 > 0$) `MirrorOrbit` with $\mu = 3$,
$\mathcal{E} = 2$, $\sigma_1^0 = 5$ outside the fixed-point interval ($\Delta = 1 < 9 =
(\sigma_1^0 - \mathcal{E})^2$), $x_1^0 = -1$, and $t_0 = 0$. -/
noncomputable def posDiscrTachOrbit : MirrorOrbit :=
  MirrorOrbit.ofInitial 0 (by norm_num : (0 : ℝ) < 3) (by norm_num : (-1 : ℝ) < 0)
    isRegularMirrorInitial_three_two_five

/-- Verification on `posDiscrTachOrbit` ($\Delta = 1 > 0$, $\Delta < (\sigma_1^0 -
\mathcal{E})^2$): its tachyonic collision steps are precisely `{0, 1}` and $\kappa = 8 / 25 > 0$. -/
theorem posDiscrTachOrbit_tachyonicSteps :
    0 < posDiscrTachOrbit.discriminant ∧
      posDiscrTachOrbit.discriminant < (posDiscrTachOrbit.sigma₁ 0 - posDiscrTachOrbit.ℰ) ^ 2 ∧
      posDiscrTachOrbit.tachyonicSteps = {0, 1} ∧
      posDiscrTachOrbit.kappa = 8 / 25 := by
  have hμ : posDiscrTachOrbit.μ = 3 := rfl
  have hℰ : posDiscrTachOrbit.ℰ = 2 := rfl
  have hσ₀ : posDiscrTachOrbit.sigma₁ 0 = 5 := rfl
  have hΔ : posDiscrTachOrbit.discriminant = 1 := by
    rw [discriminant_def, hμ, hℰ, mirrorDiscriminant_def]; norm_num
  have hΔ_pos : 0 < posDiscrTachOrbit.discriminant := by linarith
  have hgt : posDiscrTachOrbit.discriminant <
      (posDiscrTachOrbit.sigma₁ 0 - posDiscrTachOrbit.ℰ) ^ 2 := by rw [hΔ, hσ₀, hℰ]; norm_num
  have hσ₁ : posDiscrTachOrbit.sigma₁ 1 = -3 := by
    have hs := posDiscrTachOrbit.sigma₁_succ 0
    rw [zero_add, hσ₀, hμ, hℰ, mirrorMap_def] at hs; linarith
  have ht0 : posDiscrTachOrbit.IsTachyonicStep 0 := by rw [isTachyonicStep_iff, hσ₀, hℰ]; norm_num
  have ht1 : posDiscrTachOrbit.IsTachyonicStep 1 := by rw [isTachyonicStep_iff, hσ₁, hℰ]; norm_num
  have hset := posDiscrTachOrbit.tachyonicSteps_eq_zero_one
    (posDiscrTachOrbit.tachyonicSteps_of_discriminant_pos_of_lt hΔ_pos hgt).1 ht0 ht1
  have hκ : posDiscrTachOrbit.kappa = 8 / 25 := by rw [kappa_def, E₂_def, hℰ, hμ, hσ₀]; norm_num
  exact ⟨hΔ_pos, hgt, hset, hκ⟩

end MirrorOrbit

end Papers.arxiv_2504_00166

end
