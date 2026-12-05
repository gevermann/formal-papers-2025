module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Barkman, "From Kinetic
   Nonequilibrium to Deviatoric Stress: An Operator Formulation of the First-Order
   Chapman--Enskog Transport Map", arXiv:2511.05514, https://arxiv.org/abs/2511.05514, DOI:
   https://doi.org/10.1515/tp-2026-0121. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.CollisionInvariant
public import Papers.arxiv_2511_05514.MaxwellianMoments

/-!
# Collision-Invariant Nullspace `N(L)` and Orthogonal Projection `Π`

Collision-invariant nullspace and orthogonal projection in `L²_v(M⁻¹ dv)` around a local
Maxwellian `M(v) = ρ (2π R T)^(-d/2) exp(-‖v - u‖² / (2 R T))` on `EuclideanSpace ℝ (Fin d)`
(`arXiv:2511.05514`), proved under standard Lean axioms:

1. **Basis modes in `L²_v(M⁻¹ dv)`**: `maxwellianLp`, `maxwellianCoordLp`,
   `maxwellianEnergyLp`, `maxwellianCenteredCoordLp`, and `maxwellianCenteredEnergyOrthogLp`.
2. **Collision-invariant nullspace `N(L)`**: `collisionInvariantSubspace`, centered span
   equivalence, exact dimension `d + 2` for `1 ≤ d` (and `1` for `d = 0`), closedness, and
   bridge `mem_collisionInvariantSubspace_iff_inCollisionInvariantSpan` to
   `MeasureTheory.InCollisionInvariantSpan`.
3. **Orthogonal projection `Π` and moment characterizations**: `collProj`,
   `collProj_eq_zero_iff_moments`, `collProj_eq_zero_iff_centered_moments`, explicit expansion
   `collProj_apply_eq`, and non-trivial shear-stress/non-hydrodynamic witnesses in `N(L)ᗮ`.

## Main declarations

* `Papers.arxiv_2511_05514.collisionInvariantSubspace`: span of `{M, v_1 M, ..., v_d M, ‖v‖² M}`
  in `WeightedVelL2 R ρ u T`.
* `Papers.arxiv_2511_05514.collProj`: orthogonal projection `Π` onto
  `collisionInvariantSubspace R ρ u T`.
* `Papers.arxiv_2511_05514.collProj_apply_eq`: explicit orthogonal basis expansion of `Π`.

## Source correspondence (`Molecular_Seeds_of_Shear_final.tex`)

* `\label{eq:nullspace-structure}`: `collisionInvariantSubspace`,
  `finrank_collisionInvariantSubspace_eq`, `isCompl_collisionInvariantSubspace_orthogonal`,
  `sup_orthogonal_collisionInvariantSubspace_eq_top`.
* `\label{eq:nullspace}`: `collisionInvariantSubspace_eq_span`,
  `mem_collisionInvariantSubspace_iff_inCollisionInvariantSpan`.
* `\label{eq:fredholm-solv}`, `\label{eq:projection}`: `collProj`,
  `mem_collisionInvariantSubspace_orthogonal_iff`, `collProj_eq_zero_iff_moments`,
  `collProj_eq_zero_iff_centered_moments`, `collProj_apply_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05514

open MeasureTheory PaperLib.Analysis.PDE Real Set
open scoped InnerProductSpace

section CollisionInvariants

/-- Integrability of `(‖v - u‖^2 - d * R * T)^2 * M(v)` against Lebesgue measure. -/
theorem integrable_centered_energy_orthog_sq_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    Integrable (fun v ↦ (‖v - u‖ ^ 2 - (d : ℝ) * R * T) ^ 2 * maxwellianRT R ρ u T v) volume :=
  (((integrable_norm_sub_pow_mul_maxwellianRT ρ u hR hT 4).sub
    ((integrable_norm_sub_pow_mul_maxwellianRT ρ u hR hT 2).const_mul
      (2 * ((d : ℝ) * R * T)))).add
      ((integrable_maxwellianRT ρ u hR hT).const_mul (((d : ℝ) * R * T) ^ 2))).congr
    (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)

/-- The Maxwellian equilibrium `v ↦ M(v)` in `WeightedVelL2 R ρ u T`. -/
def maxwellianLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) : WeightedVelL2 R ρ u T :=
  maxwellianMulLp hR hρ hT (ψ := fun _ ↦ 1) aestronglyMeasurable_const
    (by simpa using integrable_maxwellianRT ρ u hR hT)

/-- Defining formula for `maxwellianLp`. -/
theorem maxwellianLp_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    maxwellianLp R ρ u T hR hρ hT = maxwellianMulLp hR hρ hT (ψ := fun _ ↦ 1)
      aestronglyMeasurable_const (by simpa using integrable_maxwellianRT ρ u hR hT) := by rfl

/-- The momentum collision invariant `v ↦ v i * M(v)` in `WeightedVelL2 R ρ u T`. -/
def maxwellianCoordLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i : Fin d) : WeightedVelL2 R ρ u T :=
  maxwellianMulLp hR hρ hT (ψ := fun v ↦ v i) (by fun_prop)
    (integrable_coord_sq_mul_maxwellianRT ρ u hR hT i)

/-- Defining formula for `maxwellianCoordLp`. -/
theorem maxwellianCoordLp_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i : Fin d) :
    maxwellianCoordLp R ρ u T hR hρ hT i = maxwellianMulLp hR hρ hT (ψ := fun v ↦ v i)
      (by fun_prop) (integrable_coord_sq_mul_maxwellianRT ρ u hR hT i) := by rfl

/-- The energy collision invariant `v ↦ ‖v‖^2 * M(v)` in `WeightedVelL2 R ρ u T`. -/
def maxwellianEnergyLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) : WeightedVelL2 R ρ u T :=
  maxwellianMulLp hR hρ hT (ψ := fun v ↦ ‖v‖ ^ 2) (by fun_prop)
    ((integrable_norm_pow_mul_maxwellianRT ρ u hR hT 4).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring))

/-- Defining formula for `maxwellianEnergyLp`. -/
theorem maxwellianEnergyLp_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    maxwellianEnergyLp R ρ u T hR hρ hT = maxwellianMulLp hR hρ hT (ψ := fun v ↦ ‖v‖ ^ 2)
      (by fun_prop) ((integrable_norm_pow_mul_maxwellianRT ρ u hR hT 4).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)) := by rfl

/-- The centered momentum mode `v ↦ (v i - u i) * M(v)` in `WeightedVelL2 R ρ u T`. -/
def maxwellianCenteredCoordLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i : Fin d) : WeightedVelL2 R ρ u T :=
  maxwellianMulLp hR hρ hT (ψ := fun v ↦ v i - u i) (by fun_prop)
    (by simpa using integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT i i 2 0)

/-- Defining formula for `maxwellianCenteredCoordLp`. -/
theorem maxwellianCenteredCoordLp_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i : Fin d) :
    maxwellianCenteredCoordLp R ρ u T hR hρ hT i =
      maxwellianMulLp hR hρ hT (ψ := fun v ↦ v i - u i) (by fun_prop)
        (by simpa using integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT i i 2 0) := by rfl

/-- The orthogonalized centered energy mode `v ↦ (‖v - u‖^2 - d * R * T) * M(v)`. -/
def maxwellianCenteredEnergyOrthogLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) : WeightedVelL2 R ρ u T :=
  maxwellianMulLp hR hρ hT (ψ := fun v ↦ ‖v - u‖ ^ 2 - (d : ℝ) * R * T) (by fun_prop)
    (integrable_centered_energy_orthog_sq_mul_maxwellianRT ρ u hR hT)

/-- Defining formula for `maxwellianCenteredEnergyOrthogLp`. -/
theorem maxwellianCenteredEnergyOrthogLp_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT =
      maxwellianMulLp hR hρ hT (ψ := fun v ↦ ‖v - u‖ ^ 2 - (d : ℝ) * R * T) (by fun_prop)
        (integrable_centered_energy_orthog_sq_mul_maxwellianRT ρ u hR hT) := by rfl

private lemma coeFn_sum_weightedVelL2 {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    {ι : Type*} (s : Finset ι) (f : ι → WeightedVelL2 R ρ u T) :
    (∑ i ∈ s, f i : WeightedVelL2 R ρ u T) =ᵐ[velWeightMeasure R ρ u T]
      fun v ↦ ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (velWeightMeasure R ρ u T)] with v hv
      rw [Finset.sum_empty, hv, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with v hv hih
      rw [hv, Pi.add_apply, hih, Finset.sum_insert ha]

/-- Pointwise a.e. representative of `maxwellianLp` against Lebesgue measure. -/
theorem coeFn_maxwellianLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    maxwellianLp R ρ u T hR hρ hT =ᵐ[volume] maxwellianRT R ρ u T := by
  rw [maxwellianLp_def]
  filter_upwards [coeFn_maxwellianMulLp hR hρ hT (ψ := fun _ ↦ 1) aestronglyMeasurable_const
    (by simpa using integrable_maxwellianRT ρ u hR hT)] with v hv; rw [hv, one_mul]

/-- Pointwise a.e. representative of `maxwellianCoordLp i` against Lebesgue measure. -/
theorem coeFn_maxwellianCoordLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i : Fin d) :
    maxwellianCoordLp R ρ u T hR hρ hT i =ᵐ[volume] fun v ↦ v i * maxwellianRT R ρ u T v :=
  coeFn_maxwellianMulLp hR hρ hT (ψ := fun v ↦ v i) (by fun_prop)
    (integrable_coord_sq_mul_maxwellianRT ρ u hR hT i)

/-- Pointwise a.e. representative of `maxwellianEnergyLp` against Lebesgue measure. -/
theorem coeFn_maxwellianEnergyLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    maxwellianEnergyLp R ρ u T hR hρ hT =ᵐ[volume] fun v ↦ ‖v‖ ^ 2 * maxwellianRT R ρ u T v :=
  coeFn_maxwellianMulLp hR hρ hT (ψ := fun v ↦ ‖v‖ ^ 2) (by fun_prop) _

/-- Pointwise a.e. representative of `maxwellianCenteredCoordLp i` against Lebesgue measure. -/
theorem coeFn_maxwellianCenteredCoordLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i : Fin d) :
    maxwellianCenteredCoordLp R ρ u T hR hρ hT i =ᵐ[volume]
      fun v ↦ (v i - u i) * maxwellianRT R ρ u T v :=
  coeFn_maxwellianMulLp hR hρ hT (ψ := fun v ↦ v i - u i) (by fun_prop) _

/-- Pointwise a.e. representative of `maxwellianCenteredEnergyOrthogLp` against Lebesgue
measure. -/
theorem coeFn_maxwellianCenteredEnergyOrthogLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT =ᵐ[volume]
      fun v ↦ (‖v - u‖ ^ 2 - (d : ℝ) * R * T) * maxwellianRT R ρ u T v :=
  coeFn_maxwellianMulLp hR hρ hT (ψ := fun v ↦ ‖v - u‖ ^ 2 - (d : ℝ) * R * T) (by fun_prop) _

/-- `maxwellianCenteredCoordLp` in terms of `maxwellianCoordLp` and `maxwellianLp`. -/
theorem maxwellianCenteredCoordLp_eq {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i : Fin d) :
    maxwellianCenteredCoordLp R ρ u T hR hρ hT i =
      maxwellianCoordLp R ρ u T hR hρ hT i - u i • maxwellianLp R ρ u T hR hρ hT := by
  refine Lp.ext ?_
  filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mpr
      (coeFn_maxwellianCenteredCoordLp R ρ u T hR hρ hT i),
    Lp.coeFn_sub (maxwellianCoordLp R ρ u T hR hρ hT i) (u i • maxwellianLp R ρ u T hR hρ hT),
    Lp.coeFn_smul (u i) (maxwellianLp R ρ u T hR hρ hT),
    (ae_eq_velWeightMeasure_iff hR hρ hT).mpr (coeFn_maxwellianCoordLp R ρ u T hR hρ hT i),
    (ae_eq_velWeightMeasure_iff hR hρ hT).mpr (coeFn_maxwellianLp R ρ u T hR hρ hT)]
    with v h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5]; ring

/-- `maxwellianCenteredEnergyOrthogLp` in terms of `maxwellianEnergyLp`, `maxwellianCoordLp`, and
`maxwellianLp`. -/
theorem maxwellianCenteredEnergyOrthogLp_eq {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT =
      maxwellianEnergyLp R ρ u T hR hρ hT -
        (2 : ℝ) • ∑ i : Fin d, u i • maxwellianCoordLp R ρ u T hR hρ hT i +
        (‖u‖ ^ 2 - (d : ℝ) * R * T) • maxwellianLp R ρ u T hR hρ hT := by
  refine Lp.ext ?_
  have hsum_ae : ∀ᵐ v ∂velWeightMeasure R ρ u T,
      (∑ i : Fin d, u i • maxwellianCoordLp R ρ u T hR hρ hT i) v =
        ∑ i : Fin d, u i * (v i * maxwellianRT R ρ u T v) := by
    have hsmul (i : Fin d) : u i • maxwellianCoordLp R ρ u T hR hρ hT i =ᵐ[velWeightMeasure R ρ u T]
        fun v ↦ u i * (v i * maxwellianRT R ρ u T v) := by
      filter_upwards [Lp.coeFn_smul (u i) (maxwellianCoordLp R ρ u T hR hρ hT i),
        (ae_eq_velWeightMeasure_iff hR hρ hT).mpr (coeFn_maxwellianCoordLp R ρ u T hR hρ hT i)]
        with v h1 h2; rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [coeFn_sum_weightedVelL2 Finset.univ
        (fun i ↦ u i • maxwellianCoordLp R ρ u T hR hρ hT i),
      Filter.eventually_all.mpr hsmul] with v h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun i _ ↦ h2 i
  filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mpr
      (coeFn_maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT),
    Lp.coeFn_add (maxwellianEnergyLp R ρ u T hR hρ hT -
        (2 : ℝ) • ∑ i : Fin d, u i • maxwellianCoordLp R ρ u T hR hρ hT i)
      ((‖u‖ ^ 2 - (d : ℝ) * R * T) • maxwellianLp R ρ u T hR hρ hT),
    Lp.coeFn_sub (maxwellianEnergyLp R ρ u T hR hρ hT)
      ((2 : ℝ) • ∑ i : Fin d, u i • maxwellianCoordLp R ρ u T hR hρ hT i),
    Lp.coeFn_smul (2 : ℝ) (∑ i : Fin d, u i • maxwellianCoordLp R ρ u T hR hρ hT i),
    Lp.coeFn_smul (‖u‖ ^ 2 - (d : ℝ) * R * T) (maxwellianLp R ρ u T hR hρ hT), hsum_ae,
    (ae_eq_velWeightMeasure_iff hR hρ hT).mpr (coeFn_maxwellianEnergyLp R ρ u T hR hρ hT),
    (ae_eq_velWeightMeasure_iff hR hρ hT).mpr (coeFn_maxwellianLp R ρ u T hR hρ hT)]
    with v h1 hadd hsub h2s hu2s hsum hE hM
  rw [h1, hadd, Pi.add_apply, hsub, Pi.sub_apply, h2s, Pi.smul_apply, smul_eq_mul, hu2s,
    Pi.smul_apply, smul_eq_mul, hsum, hE, hM]
  have hnorm : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ∑ i : Fin d, u i * v i + ‖u‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
    simp_rw [fun i : Fin d ↦ show (v i - u i) ^ 2 = v i ^ 2 - 2 * (u i * v i) + u i ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum2 : ∑ i : Fin d, u i * (v i * maxwellianRT R ρ u T v) =
      (∑ i : Fin d, u i * v i) * maxwellianRT R ρ u T v := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnorm, hsum2]; ring

/-- Inner product of `g` with `maxwellianLp` equals `∫ g(v) dv`. -/
theorem inner_maxwellianLp_right {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T) :
    ⟪g, maxwellianLp R ρ u T hR hρ hT⟫_ℝ = ∫ v, g v :=
  (inner_maxwellianMulLp_right hR hρ hT g _ _).trans (by simp)

/-- Inner product of `g` with `maxwellianCoordLp i` equals `∫ g(v) v_i dv`. -/
theorem inner_maxwellianCoordLp_right {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T) (i : Fin d) :
    ⟪g, maxwellianCoordLp R ρ u T hR hρ hT i⟫_ℝ = ∫ v, g v * v i :=
  inner_maxwellianMulLp_right hR hρ hT g _ _

/-- Inner product of `g` with `maxwellianEnergyLp` equals `∫ g(v) ‖v‖² dv`. -/
theorem inner_maxwellianEnergyLp_right {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T) :
    ⟪g, maxwellianEnergyLp R ρ u T hR hρ hT⟫_ℝ = ∫ v, g v * ‖v‖ ^ 2 :=
  inner_maxwellianMulLp_right hR hρ hT g _ _

/-- Inner product of `g` with `maxwellianCenteredCoordLp i` equals `∫ g(v) (v_i - u_i) dv`. -/
theorem inner_maxwellianCenteredCoordLp_right {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T) (i : Fin d) :
    ⟪g, maxwellianCenteredCoordLp R ρ u T hR hρ hT i⟫_ℝ = ∫ v, g v * (v i - u i) :=
  inner_maxwellianMulLp_right hR hρ hT g _ _

/-- Inner product of `g` with `maxwellianCenteredEnergyOrthogLp`. -/
theorem inner_maxwellianCenteredEnergyOrthogLp_right {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (g : WeightedVelL2 R ρ u T) : ⟪g, maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT⟫_ℝ =
      ∫ v, g v * (‖v - u‖ ^ 2 - (d : ℝ) * R * T) :=
  inner_maxwellianMulLp_right hR hρ hT g _ _

/-- Squared `L²(M⁻¹ dv)` norm of `maxwellianLp` equals `ρ`. -/
theorem norm_sq_maxwellianLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) : ‖maxwellianLp R ρ u T hR hρ hT‖ ^ 2 = ρ := by
  rw [maxwellianLp_def, norm_sq_maxwellianMulLp]
  simpa using integral_maxwellianRT ρ u hR hT

/-- `maxwellianLp` is orthogonal to `maxwellianCenteredCoordLp i`. -/
theorem inner_maxwellianLp_centeredCoord {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i : Fin d) :
    ⟪maxwellianLp R ρ u T hR hρ hT, maxwellianCenteredCoordLp R ρ u T hR hρ hT i⟫_ℝ = 0 := by
  rw [maxwellianLp_def, maxwellianCenteredCoordLp_def, inner_maxwellianMulLp_maxwellianMulLp]
  simpa using integral_sub_coord_mul_maxwellianRT ρ u hR hT i

/-- `maxwellianLp` is orthogonal to `maxwellianCenteredEnergyOrthogLp`. -/
theorem inner_maxwellianLp_centeredEnergyOrthog {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ⟪maxwellianLp R ρ u T hR hρ hT, maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT⟫_ℝ = 0 := by
  rw [maxwellianLp_def, maxwellianCenteredEnergyOrthogLp_def, inner_maxwellianMulLp_maxwellianMulLp,
    show (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 : ℝ) * (‖v - u‖ ^ 2 - (d : ℝ) * R * T) * maxwellianRT R ρ u T v) =
      fun v ↦ ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v -
        ((d : ℝ) * R * T) * maxwellianRT R ρ u T v by ext v; ring,
    integral_sub (integrable_norm_sub_pow_mul_maxwellianRT ρ u hR hT 2)
      ((integrable_maxwellianRT ρ u hR hT).const_mul ((d : ℝ) * R * T)),
    integral_const_mul, integral_norm_sub_sq_mul_maxwellianRT ρ u hR hT,
    integral_maxwellianRT ρ u hR hT]; ring

/-- Inner product of two centered coordinate modes: `ρ R T δ_{ij}`. -/
theorem inner_centeredCoord_centeredCoord {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i j : Fin d) :
    ⟪maxwellianCenteredCoordLp R ρ u T hR hρ hT i,
        maxwellianCenteredCoordLp R ρ u T hR hρ hT j⟫_ℝ =
      if i = j then ρ * R * T else 0 := by
  rw [maxwellianCenteredCoordLp_def, maxwellianCenteredCoordLp_def,
    inner_maxwellianMulLp_maxwellianMulLp]
  exact integral_sub_coord_mul_sub_coord_mul_maxwellianRT ρ u hR hT i j

/-- `maxwellianCenteredCoordLp i` is orthogonal to `maxwellianCenteredEnergyOrthogLp`. -/
theorem inner_centeredCoord_centeredEnergyOrthog {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i : Fin d) :
    ⟪maxwellianCenteredCoordLp R ρ u T hR hρ hT i,
        maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT⟫_ℝ = 0 := by
  rw [maxwellianCenteredCoordLp_def, maxwellianCenteredEnergyOrthogLp_def,
    inner_maxwellianMulLp_maxwellianMulLp]
  have h1 : Integrable (fun v ↦ (v i - u i) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v) volume :=
    integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := 3)
      fun v ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v - u‖), one_mul]
        have hle : |v i - u i| * ‖v - u‖ ^ 2 ≤ ‖v - u‖ ^ 3 := by
          rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]
          exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (v - u) i) (sq_nonneg _)
        linarith [pow_nonneg (norm_nonneg (v - u)) 3]
  have h2 : Integrable (fun v ↦ ((d : ℝ) * R * T) *
      ((v i - u i) * maxwellianRT R ρ u T v)) volume :=
    ((integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT i i 1 0).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)).const_mul _
  have h3 : ∫ v, (v i - u i) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v = 0 := by
    simpa only [pow_one, mul_assoc] using
      integral_sub_coord_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT i 1
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦
      (v i - u i) * (‖v - u‖ ^ 2 - (d : ℝ) * R * T) * maxwellianRT R ρ u T v) =
      fun v ↦ (v i - u i) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v -
        ((d : ℝ) * R * T) * ((v i - u i) * maxwellianRT R ρ u T v) by ext v; ring,
    integral_sub h1 h2, integral_const_mul, h3,
    integral_sub_coord_mul_maxwellianRT ρ u hR hT i]; ring

/-- Squared `L²(M⁻¹ dv)` norm of `maxwellianCenteredEnergyOrthogLp`. -/
theorem norm_sq_maxwellianCenteredEnergyOrthogLp {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ‖maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT‖ ^ 2 = 2 * (d : ℝ) * ρ * (R * T) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, maxwellianCenteredEnergyOrthogLp_def,
    inner_maxwellianMulLp_maxwellianMulLp]
  have h1 := integrable_norm_sub_pow_mul_maxwellianRT ρ u hR hT 4
  have h2 := (integrable_norm_sub_pow_mul_maxwellianRT ρ u hR hT 2).const_mul
    (2 * ((d : ℝ) * R * T))
  have h3 := (integrable_maxwellianRT ρ u hR hT).const_mul (((d : ℝ) * R * T) ^ 2)
  have h12 : Integrable (fun v ↦ ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v -
      2 * ((d : ℝ) * R * T) * (‖v - u‖ ^ 2 * maxwellianRT R ρ u T v)) volume := h1.sub h2
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦
      (‖v - u‖ ^ 2 - (d : ℝ) * R * T) * (‖v - u‖ ^ 2 - (d : ℝ) * R * T) *
        maxwellianRT R ρ u T v) =
      fun v ↦ (‖v - u‖ ^ 4 * maxwellianRT R ρ u T v -
        2 * ((d : ℝ) * R * T) * (‖v - u‖ ^ 2 * maxwellianRT R ρ u T v)) +
        ((d : ℝ) * R * T) ^ 2 * maxwellianRT R ρ u T v by ext v; ring,
    integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_norm_sub_pow_four_mul_maxwellianRT ρ u hR hT,
    integral_norm_sub_sq_mul_maxwellianRT ρ u hR hT, integral_maxwellianRT ρ u hR hT]; ring

/-- Collision-invariant subspace `N(L) = span {M, v_i M, ‖v‖² M}` inside `WeightedVelL2`. -/
def collisionInvariantSubspace {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    Submodule ℝ (WeightedVelL2 R ρ u T) :=
  Submodule.span ℝ {g : WeightedVelL2 R ρ u T | (g =ᵐ[volume] maxwellianRT R ρ u T) ∨
    (∃ i : Fin d, g =ᵐ[volume] fun v ↦ v i * maxwellianRT R ρ u T v) ∨
    (g =ᵐ[volume] fun v ↦ ‖v‖ ^ 2 * maxwellianRT R ρ u T v)}

/-- Defining formula for `collisionInvariantSubspace`. -/
theorem collisionInvariantSubspace_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    collisionInvariantSubspace R ρ u T = Submodule.span ℝ {g : WeightedVelL2 R ρ u T |
      (g =ᵐ[volume] maxwellianRT R ρ u T) ∨
      (∃ i : Fin d, g =ᵐ[volume] fun v ↦ v i * maxwellianRT R ρ u T v) ∨
      (g =ᵐ[volume] fun v ↦ ‖v‖ ^ 2 * maxwellianRT R ρ u T v)} := by rfl

/-- `collisionInvariantSubspace` equals `span {maxwellianLp, maxwellianCoordLp i,
maxwellianEnergyLp}`. -/
theorem collisionInvariantSubspace_eq_span {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    collisionInvariantSubspace R ρ u T =
      Submodule.span ℝ (insert (maxwellianLp R ρ u T hR hρ hT)
        (insert (maxwellianEnergyLp R ρ u T hR hρ hT)
          (Set.range (maxwellianCoordLp R ρ u T hR hρ hT)))) := by
  rw [collisionInvariantSubspace_def]; congr 1; ext g
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro (hg | ⟨i, hg⟩ | hg)
    · exact Or.inl (Lp.ext ((ae_eq_velWeightMeasure_iff hR hρ hT).mpr
        (hg.trans (coeFn_maxwellianLp R ρ u T hR hρ hT).symm)))
    · exact Or.inr (Or.inr ⟨i, Lp.ext ((ae_eq_velWeightMeasure_iff hR hρ hT).mpr
        ((coeFn_maxwellianCoordLp R ρ u T hR hρ hT i).trans hg.symm))⟩)
    · exact Or.inr (Or.inl (Lp.ext ((ae_eq_velWeightMeasure_iff hR hρ hT).mpr
        (hg.trans (coeFn_maxwellianEnergyLp R ρ u T hR hρ hT).symm))))
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · exact Or.inl (coeFn_maxwellianLp R ρ u T hR hρ hT)
    · exact Or.inr (Or.inr (coeFn_maxwellianEnergyLp R ρ u T hR hρ hT))
    · exact Or.inr (Or.inl ⟨i, coeFn_maxwellianCoordLp R ρ u T hR hρ hT i⟩)

/-- Membership of `maxwellianLp` in `collisionInvariantSubspace`. -/
theorem maxwellianLp_mem_collisionInvariantSubspace {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    maxwellianLp R ρ u T hR hρ hT ∈ collisionInvariantSubspace R ρ u T := by
  rw [collisionInvariantSubspace_eq_span R ρ u T hR hρ hT]
  exact Submodule.subset_span (Set.mem_insert _ _)

/-- Membership of `maxwellianCoordLp i` in `collisionInvariantSubspace`. -/
theorem maxwellianCoordLp_mem_collisionInvariantSubspace {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i : Fin d) :
    maxwellianCoordLp R ρ u T hR hρ hT i ∈ collisionInvariantSubspace R ρ u T := by
  rw [collisionInvariantSubspace_eq_span R ρ u T hR hρ hT]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

/-- Membership of `maxwellianEnergyLp` in `collisionInvariantSubspace`. -/
theorem maxwellianEnergyLp_mem_collisionInvariantSubspace {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    maxwellianEnergyLp R ρ u T hR hρ hT ∈ collisionInvariantSubspace R ρ u T := by
  rw [collisionInvariantSubspace_eq_span R ρ u T hR hρ hT]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

/-- Membership of `maxwellianCenteredCoordLp i` in `collisionInvariantSubspace`. -/
theorem maxwellianCenteredCoordLp_mem_collisionInvariantSubspace {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i : Fin d) :
    maxwellianCenteredCoordLp R ρ u T hR hρ hT i ∈ collisionInvariantSubspace R ρ u T := by
  rw [maxwellianCenteredCoordLp_eq]
  exact Submodule.sub_mem _ (maxwellianCoordLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT i)
    (Submodule.smul_mem _ _ (maxwellianLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT))

/-- Membership of `maxwellianCenteredEnergyOrthogLp` in `collisionInvariantSubspace`. -/
theorem maxwellianCenteredEnergyOrthogLp_mem_collisionInvariantSubspace {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT ∈ collisionInvariantSubspace R ρ u T := by
  rw [maxwellianCenteredEnergyOrthogLp_eq]
  exact Submodule.add_mem _ (Submodule.sub_mem _
    (maxwellianEnergyLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (maxwellianCoordLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT i))))
    (Submodule.smul_mem _ _ (maxwellianLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT))

/-- Bridge between `collisionInvariantSubspace` and `MeasureTheory.InCollisionInvariantSpan`:
`g ∈ collisionInvariantSubspace R ρ u T` iff `g =ᵐ[volume] ψ * M` for some quadratic collision
invariant `ψ` satisfying `InCollisionInvariantSpan ψ`. -/
theorem mem_collisionInvariantSubspace_iff_inCollisionInvariantSpan {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {g : WeightedVelL2 R ρ u T} :
    g ∈ collisionInvariantSubspace R ρ u T ↔
      ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, InCollisionInvariantSpan ψ ∧
        g =ᵐ[volume] fun v ↦ ψ v * maxwellianRT R ρ u T v := by
  simp_rw [inCollisionInvariantSpan_iff]
  constructor
  · intro hg
    rw [collisionInvariantSubspace_eq_span R ρ u T hR hρ hT] at hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro y (rfl | rfl | ⟨i, rfl⟩)
      · exact ⟨fun _ ↦ 1, ⟨1, 0, 0, funext fun _ ↦ by simp⟩,
          (coeFn_maxwellianLp R ρ u T hR hρ hT).mono fun v hv ↦ by simp [hv]⟩
      · exact ⟨fun v ↦ ‖v‖ ^ 2, ⟨0, 0, 1, funext fun _ ↦ by simp⟩,
          coeFn_maxwellianEnergyLp R ρ u T hR hρ hT⟩
      · exact ⟨fun v ↦ v i, ⟨0, EuclideanSpace.single i (1 : ℝ), 0, funext fun v ↦ by
            simp [EuclideanSpace.inner_single_left]⟩,
          coeFn_maxwellianCoordLp R ρ u T hR hρ hT i⟩
    · exact ⟨0, ⟨0, 0, 0, funext fun _ ↦ by simp⟩,
        ((ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_zero ℝ 2 _)).mono
          fun v hv ↦ by dsimp only at hv ⊢; rw [hv, Pi.zero_apply]; ring⟩
    · rintro x y _ _ ⟨ψ₁, ⟨a₁, b₁, c₁, rfl⟩, hx⟩ ⟨ψ₂, ⟨a₂, b₂, c₂, rfl⟩, hy⟩
      refine ⟨fun v ↦ (a₁ + a₂) + ⟪b₁ + b₂, v⟫_ℝ + (c₁ + c₂) * ‖v‖ ^ 2,
        ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, rfl⟩, ?_⟩
      filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_add x y), hx, hy]
        with v hadd hvx hvy
      rw [hadd, Pi.add_apply, hvx, hvy, inner_add_left]; ring
    · rintro r x _ ⟨ψ, ⟨a, b, c, rfl⟩, hx⟩
      refine ⟨fun v ↦ (r * a) + ⟪r • b, v⟫_ℝ + (r * c) * ‖v‖ ^ 2,
        ⟨r * a, r • b, r * c, rfl⟩, ?_⟩
      filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_smul r x), hx]
        with v hsmul hvx
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hvx, inner_smul_left, conj_trivial]; ring
  · rintro ⟨ψ, ⟨a, b, c, rfl⟩, hg⟩
    let w : WeightedVelL2 R ρ u T :=
      a • maxwellianLp R ρ u T hR hρ hT +
        (∑ i : Fin d, b i • maxwellianCoordLp R ρ u T hR hρ hT i) +
        c • maxwellianEnergyLp R ρ u T hR hρ hT
    have hw_mem : w ∈ collisionInvariantSubspace R ρ u T :=
      Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (maxwellianLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT))
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (maxwellianCoordLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT i)))
        (Submodule.smul_mem _ _
          (maxwellianEnergyLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT))
    have hsmul (i : Fin d) : b i • maxwellianCoordLp R ρ u T hR hρ hT i =ᵐ[volume]
        fun v ↦ b i * (v i * maxwellianRT R ρ u T v) := by
      filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp
          (Lp.coeFn_smul (b i) (maxwellianCoordLp R ρ u T hR hρ hT i)),
        coeFn_maxwellianCoordLp R ρ u T hR hρ hT i] with v h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have hsum : (∑ i : Fin d, b i • maxwellianCoordLp R ρ u T hR hρ hT i) =ᵐ[volume]
        fun v ↦ ∑ i : Fin d, b i * (v i * maxwellianRT R ρ u T v) := by
      filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp (coeFn_sum_weightedVelL2 Finset.univ
          (fun i ↦ b i • maxwellianCoordLp R ρ u T hR hρ hT i)),
        Filter.eventually_all.mpr hsmul] with v h1 h2
      rw [h1]; exact Finset.sum_congr rfl fun i _ ↦ h2 i
    have hgw : g = w := by
      refine Lp.ext ((ae_eq_velWeightMeasure_iff hR hρ hT).mpr ?_)
      filter_upwards [hg,
        (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_add _ _),
        (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_add _ _),
        (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_smul a _),
        (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_smul c _),
        coeFn_maxwellianLp R ρ u T hR hρ hT, coeFn_maxwellianEnergyLp R ρ u T hR hρ hT,
        hsum] with v hv ha1 ha2 hsa hsc hM hE hs
      have hinner : ⟪b, v⟫_ℝ = ∑ i : Fin d, b i * v i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
      have hsum_mul : ∑ i : Fin d, b i * (v i * maxwellianRT R ρ u T v) =
          (∑ i : Fin d, b i * v i) * maxwellianRT R ρ u T v := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hv, ha1, Pi.add_apply, ha2, Pi.add_apply, hsa, Pi.smul_apply, smul_eq_mul,
        hsc, Pi.smul_apply, smul_eq_mul, hM, hE, hs, hinner, hsum_mul]; ring
    exact hgw ▸ hw_mem

/-- `collisionInvariantSubspace` equals `span {M, (v_i - u_i) M, (‖v - u‖² - d R T) M}`. -/
theorem collisionInvariantSubspace_eq_centered_span {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    collisionInvariantSubspace R ρ u T =
      Submodule.span ℝ (insert (maxwellianLp R ρ u T hR hρ hT)
        (insert (maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT)
          (Set.range (maxwellianCenteredCoordLp R ρ u T hR hρ hT)))) := by
  refine le_antisymm ?_ ?_
  · rw [collisionInvariantSubspace_eq_span R ρ u T hR hρ hT, Submodule.span_le]
    rintro g (rfl | rfl | ⟨i, rfl⟩)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [show maxwellianEnergyLp R ρ u T hR hρ hT =
          maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT +
            (2 : ℝ) • ∑ i : Fin d, u i • (maxwellianCenteredCoordLp R ρ u T hR hρ hT i +
              u i • maxwellianLp R ρ u T hR hρ hT) -
            (‖u‖ ^ 2 - (d : ℝ) * R * T) • maxwellianLp R ρ u T hR hρ hT by
        simp_rw [maxwellianCenteredEnergyOrthogLp_eq, maxwellianCenteredCoordLp_eq]; abel_nf]
      refine Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (Submodule.add_mem _
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    · rw [show maxwellianCoordLp R ρ u T hR hρ hT i =
          maxwellianCenteredCoordLp R ρ u T hR hρ hT i + u i • maxwellianLp R ρ u T hR hρ hT by
        rw [maxwellianCenteredCoordLp_eq]; abel]
      exact Submodule.add_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · rw [Submodule.span_le]; rintro g (rfl | rfl | ⟨i, rfl⟩)
    · exact maxwellianLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT
    · exact maxwellianCenteredEnergyOrthogLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT
    · exact maxwellianCenteredCoordLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT i

/-- `collisionInvariantSubspace R ρ u T` is finite-dimensional when `R > 0`, `ρ > 0`, `T > 0`. -/
theorem finiteDimensional_collisionInvariantSubspace {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    FiniteDimensional ℝ (collisionInvariantSubspace R ρ u T) := by
  rw [collisionInvariantSubspace_eq_span R ρ u T hR hρ hT]
  exact FiniteDimensional.span_of_finite ℝ (((Set.finite_range _).insert _).insert _)

/-- `collisionInvariantSubspace R ρ u T` is closed in `WeightedVelL2 R ρ u T`. -/
theorem isClosed_collisionInvariantSubspace {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    IsClosed (collisionInvariantSubspace R ρ u T : Set (WeightedVelL2 R ρ u T)) :=
  have := finiteDimensional_collisionInvariantSubspace R ρ u T hR hρ hT
  Submodule.isClosed_of_finiteDimensional _

/-- Topological closure of `collisionInvariantSubspace R ρ u T` equals itself. -/
theorem topologicalClosure_collisionInvariantSubspace {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    (collisionInvariantSubspace R ρ u T).topologicalClosure =
      collisionInvariantSubspace R ρ u T :=
  have := finiteDimensional_collisionInvariantSubspace R ρ u T hR hρ hT
  Submodule.topologicalClosure_eq_self _

/-- Exact dimension of `collisionInvariantSubspace`: `d + 2` for `1 ≤ d`. -/
theorem finrank_collisionInvariantSubspace_eq {d : ℕ} (hd : 1 ≤ d) (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    Module.finrank ℝ (collisionInvariantSubspace R ρ u T) = d + 2 := by
  let e : Unit ⊕ Fin d ⊕ Unit → WeightedVelL2 R ρ u T :=
    Sum.elim (fun _ ↦ maxwellianLp R ρ u T hR hρ hT)
      (Sum.elim (maxwellianCenteredCoordLp R ρ u T hR hρ hT)
        (fun _ ↦ maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT))
  have hortho : Pairwise fun a b ↦ ⟪e a, e b⟫_ℝ = 0 := by
    rintro (⟨⟩ | i | ⟨⟩) (⟨⟩ | j | ⟨⟩) hab <;> simp only [e, Sum.elim_inl, Sum.elim_inr]
    · exact absurd rfl hab
    · exact inner_maxwellianLp_centeredCoord R ρ u T hR hρ hT j
    · exact inner_maxwellianLp_centeredEnergyOrthog R ρ u T hR hρ hT
    · rw [real_inner_comm]; exact inner_maxwellianLp_centeredCoord R ρ u T hR hρ hT i
    · have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
      rw [inner_centeredCoord_centeredCoord, ite_eq_right_iff]; exact fun h ↦ absurd h hij
    · exact inner_centeredCoord_centeredEnergyOrthog R ρ u T hR hρ hT i
    · rw [real_inner_comm]; exact inner_maxwellianLp_centeredEnergyOrthog R ρ u T hR hρ hT
    · rw [real_inner_comm]; exact inner_centeredCoord_centeredEnergyOrthog R ρ u T hR hρ hT j
    · exact absurd rfl hab
  have hnorm_pos : ∀ a, ‖e a‖ ^ 2 ≠ 0 := by
    rintro (⟨⟩ | i | ⟨⟩) <;> simp only [e, Sum.elim_inl, Sum.elim_inr]
    · rw [norm_sq_maxwellianLp]; exact hρ.ne'
    · rw [← real_inner_self_eq_norm_sq, inner_centeredCoord_centeredCoord]
      simp [hρ.ne', hR.ne', hT.ne']
    · rw [norm_sq_maxwellianCenteredEnergyOrthogLp]
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; positivity
  have hlin : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]; intro c hc b
    have hinner : ⟪∑ a, c a • e a, e b⟫_ℝ = 0 := by rw [hc, inner_zero_left]
    rw [sum_inner] at hinner
    have hsingle : (∑ a, ⟪c a • e a, e b⟫_ℝ) = c b * ‖e b‖ ^ 2 := by
      rw [Finset.sum_eq_single b]
      · rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp
      · intro a _ hab; rw [inner_smul_left, hortho hab, mul_zero]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hsingle, mul_eq_zero] at hinner; exact hinner.resolve_right (hnorm_pos b)
  have hspan : Submodule.span ℝ (Set.range e) = collisionInvariantSubspace R ρ u T := by
    rw [collisionInvariantSubspace_eq_centered_span R ρ u T hR hρ hT]; congr 1; ext x
    simp only [Set.mem_range, Sum.exists, e, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨i, rfl⟩ | ⟨_, rfl⟩)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rintro (rfl | rfl | ⟨i, rfl⟩)
      · exact Or.inl ⟨(), rfl⟩
      · exact Or.inr (Or.inr ⟨(), rfl⟩)
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
  rw [← hspan, finrank_span_eq_card hlin, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_fin]; omega

/-- Exact dimension of `collisionInvariantSubspace` in dimension `d = 0`: `1`. -/
theorem finrank_collisionInvariantSubspace_zero (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 0)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    Module.finrank ℝ (collisionInvariantSubspace (d := 0) R ρ u T) = 1 := by
  have hE0 : maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT = 0 := by
    rw [← norm_eq_zero]
    have h := norm_sq_maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT
    simp only [Nat.cast_zero, mul_zero, zero_mul] at h; exact sq_eq_zero_iff.mp h
  have hne : maxwellianLp R ρ u T hR hρ hT ≠ 0 := fun h0 ↦ by
    have hn := norm_sq_maxwellianLp R ρ u T hR hρ hT
    rw [h0, norm_zero, zero_pow two_ne_zero] at hn; exact hρ.ne' hn.symm
  rw [collisionInvariantSubspace_eq_centered_span R ρ u T hR hρ hT, Set.range_eq_empty, hE0,
    Set.insert_comm, Submodule.span_insert_zero, insert_empty_eq]
  exact finrank_span_singleton hne

/-- Orthogonal projection onto `N(L)` in `WeightedVelL2 R ρ u T`. -/
def collProj {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    WeightedVelL2 R ρ u T →L[ℝ] WeightedVelL2 R ρ u T :=
  (collisionInvariantSubspace R ρ u T).topologicalClosure.starProjection

/-- Defining formula for `collProj`. -/
theorem collProj_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    collProj R ρ u T = (collisionInvariantSubspace R ρ u T).topologicalClosure.starProjection := by
  rfl

/-- `collProj R ρ u T g` lies in `collisionInvariantSubspace R ρ u T`. -/
theorem collProj_apply_mem {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T) :
    collProj R ρ u T g ∈ collisionInvariantSubspace R ρ u T := by
  rw [collProj_def]
  simpa only [topologicalClosure_collisionInvariantSubspace R ρ u T hR hρ hT] using
    (collisionInvariantSubspace R ρ u T).topologicalClosure.starProjection_apply_mem g

/-- `g - collProj R ρ u T g` lies in `(collisionInvariantSubspace R ρ u T)ᗮ`. -/
theorem sub_collProj_mem_orthogonal {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (g : WeightedVelL2 R ρ u T) :
    g - collProj R ρ u T g ∈ (collisionInvariantSubspace R ρ u T)ᗮ := by
  rw [collProj_def, ← Submodule.orthogonal_closure (collisionInvariantSubspace R ρ u T)]
  exact (collisionInvariantSubspace R ρ u T).topologicalClosure.sub_starProjection_mem_orthogonal g

/-- `collProj` is idempotent: `Π(Π(g)) = Π(g)`. -/
@[simp] theorem collProj_idempotent {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (g : WeightedVelL2 R ρ u T) : collProj R ρ u T (collProj R ρ u T g) = collProj R ρ u T g :=
  ContinuousLinearMap.ext_iff.mp
    (collisionInvariantSubspace R ρ u T).topologicalClosure.isIdempotentElem_starProjection g

/-- `collProj` is an idempotent element in the operator ring. -/
theorem isIdempotentElem_collProj {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    IsIdempotentElem (collProj R ρ u T) :=
  (collisionInvariantSubspace R ρ u T).topologicalClosure.isIdempotentElem_starProjection

/-- `collProj` is self-adjoint in `WeightedVelL2 R ρ u T`. -/
theorem collProj_isSymmetric {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (g₁ g₂ : WeightedVelL2 R ρ u T) :
    ⟪collProj R ρ u T g₁, g₂⟫_ℝ = ⟪g₁, collProj R ρ u T g₂⟫_ℝ :=
  (collisionInvariantSubspace R ρ u T).topologicalClosure.inner_starProjection_left_eq_right g₁ g₂

/-- `collProj` is self-adjoint as a bounded linear operator. -/
theorem isSelfAdjoint_collProj {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    IsSelfAdjoint (collProj R ρ u T) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (collProj_isSymmetric R ρ u T)

/-- `collProj` is non-expansive pointwise: `‖Π(g)‖ ≤ ‖g‖`. -/
theorem collProj_norm_le {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (g : WeightedVelL2 R ρ u T) : ‖collProj R ρ u T g‖ ≤ ‖g‖ :=
  (collisionInvariantSubspace R ρ u T).topologicalClosure.norm_starProjection_apply_le g

/-- `collProj` has operator norm at most `1`. -/
theorem collProj_opNorm_le {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    ‖collProj R ρ u T‖ ≤ 1 :=
  (collisionInvariantSubspace R ρ u T).topologicalClosure.starProjection_norm_le

/-- Pythagoras identity: `‖g‖² = ‖Π(g)‖² + ‖g - Π(g)‖²`. -/
theorem norm_sq_eq_collProj_add_sub_collProj {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (g : WeightedVelL2 R ρ u T) :
    ‖g‖ ^ 2 = ‖collProj R ρ u T g‖ ^ 2 + ‖g - collProj R ρ u T g‖ ^ 2 := by
  have hpy :=
    (collisionInvariantSubspace R ρ u T).topologicalClosure.norm_sq_eq_add_norm_sq_starProjection g
  rwa [(collisionInvariantSubspace R ρ u T).topologicalClosure.starProjection_orthogonal,
    sub_apply, ContinuousLinearMap.id_apply, ← collProj_def] at hpy

/-- The complementary projection `I - Π` is non-expansive pointwise: `‖g - Π(g)‖ ≤ ‖g‖`. -/
theorem sub_collProj_norm_le {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (g : WeightedVelL2 R ρ u T) : ‖g - collProj R ρ u T g‖ ≤ ‖g‖ := by
  have hsq : ‖g - collProj R ρ u T g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    linarith [norm_sq_eq_collProj_add_sub_collProj R ρ u T g, sq_nonneg ‖collProj R ρ u T g‖]
  nlinarith [norm_nonneg (g - collProj R ρ u T g), norm_nonneg g]

/-- The complementary projection `I - Π` has operator norm at most `1`. -/
theorem id_sub_collProj_opNorm_le {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    ‖ContinuousLinearMap.id ℝ (WeightedVelL2 R ρ u T) - collProj R ρ u T‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
    simpa using sub_collProj_norm_le R ρ u T g

/-- Fixed points of `collProj`: `Π(g) = g ↔ g ∈ N(L)`. -/
theorem collProj_eq_self_iff {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {g : WeightedVelL2 R ρ u T} :
    collProj R ρ u T g = g ↔ g ∈ collisionInvariantSubspace R ρ u T := by
  rw [collProj_def, Submodule.starProjection_eq_self_iff,
    topologicalClosure_collisionInvariantSubspace R ρ u T hR hρ hT]

/-- `g - Π(g) = 0 ↔ g ∈ N(L)`. -/
theorem sub_collProj_eq_zero_iff {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {g : WeightedVelL2 R ρ u T} :
    g - collProj R ρ u T g = 0 ↔ g ∈ collisionInvariantSubspace R ρ u T := by
  rw [sub_eq_zero, eq_comm, collProj_eq_self_iff hR hρ hT]

/-- Kernel of `collProj`: `Π(g) = 0 ↔ g ∈ N(L)ᗮ`. -/
theorem collProj_eq_zero_iff {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    {g : WeightedVelL2 R ρ u T} :
    collProj R ρ u T g = 0 ↔ g ∈ (collisionInvariantSubspace R ρ u T)ᗮ := by
  rw [collProj_def, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_closure]

/-- `WeightedVelL2 R ρ u T` splits into complementary subspaces `N(L)` and `N(L)ᗮ`. -/
theorem isCompl_collisionInvariantSubspace_orthogonal {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    IsCompl (collisionInvariantSubspace R ρ u T) (collisionInvariantSubspace R ρ u T)ᗮ :=
  have := finiteDimensional_collisionInvariantSubspace R ρ u T hR hρ hT
  (collisionInvariantSubspace R ρ u T).isCompl_orthogonal

/-- Direct sum span `N(L) ⊔ N(L)ᗮ = ⊤` in `WeightedVelL2 R ρ u T`. -/
theorem sup_orthogonal_collisionInvariantSubspace_eq_top {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    collisionInvariantSubspace R ρ u T ⊔ (collisionInvariantSubspace R ρ u T)ᗮ = ⊤ :=
  (isCompl_collisionInvariantSubspace_orthogonal R ρ u T hR hρ hT).sup_eq_top

/-- `g ∈ N(L)ᗮ ↔ ∫ g = 0 ∧ (∀ i, ∫ v_i g = 0) ∧ ∫ ‖v‖² g = 0`. -/
theorem mem_collisionInvariantSubspace_orthogonal_iff {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {g : WeightedVelL2 R ρ u T} :
    g ∈ (collisionInvariantSubspace R ρ u T)ᗮ ↔
      (∫ v, g v = 0) ∧ (∀ i : Fin d, ∫ v, v i * g v = 0) ∧ (∫ v, ‖v‖ ^ 2 * g v = 0) := by
  rw [collisionInvariantSubspace_eq_span R ρ u T hR hρ hT, Submodule.mem_orthogonal]
  constructor
  · intro h; refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rw [← inner_maxwellianLp_right hR hρ hT g, real_inner_comm]
      exact h _ (Submodule.subset_span (Set.mem_insert _ _))
    · have hc := h _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
      rw [real_inner_comm, inner_maxwellianCoordLp_right hR hρ hT g i] at hc
      simpa only [mul_comm] using hc
    · have he := h _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      rw [real_inner_comm, inner_maxwellianEnergyLp_right hR hρ hT g] at he
      simpa only [mul_comm] using he
  · rintro ⟨hm, hc, he⟩ w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
    rintro y (rfl | rfl | ⟨i, rfl⟩)
    · rw [real_inner_comm, inner_maxwellianLp_right hR hρ hT g, hm]
    · rw [real_inner_comm, inner_maxwellianEnergyLp_right hR hρ hT g]
      simpa only [mul_comm] using he
    · rw [real_inner_comm, inner_maxwellianCoordLp_right hR hρ hT g i]
      simpa only [mul_comm] using hc i

/-- Moment characterization of `ker Π`: `Π(g) = 0 ↔ ∫ g = 0 ∧ (∀ i, ∫ v_i g = 0) ∧ ∫ ‖v‖² g = 0`. -/
theorem collProj_eq_zero_iff_moments {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {g : WeightedVelL2 R ρ u T} :
    collProj R ρ u T g = 0 ↔
      (∫ v, g v = 0) ∧ (∀ i : Fin d, ∫ v, v i * g v = 0) ∧ (∫ v, ‖v‖ ^ 2 * g v = 0) :=
  (collProj_eq_zero_iff R ρ u T).trans (mem_collisionInvariantSubspace_orthogonal_iff hR hρ hT)

/-- Centered moment characterization:
`collProj R ρ u T g = 0 ↔ ∫ g = 0 ∧ (∀ i, ∫ (v_i - u_i) g = 0) ∧ ∫ ‖v - u‖² g = 0`. -/
theorem collProj_eq_zero_iff_centered_moments {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {g : WeightedVelL2 R ρ u T} :
    collProj R ρ u T g = 0 ↔
      (∫ v, g v = 0) ∧ (∀ i : Fin d, ∫ v, (v i - u i) * g v = 0) ∧
        (∫ v, ‖v - u‖ ^ 2 * g v = 0) := by
  have hint1 : Integrable (fun v ↦ g v * ‖v - u‖ ^ 2) volume :=
    integrable_mul_of_weightedVelL2 hR hρ hT g (ψ := fun v ↦ ‖v - u‖ ^ 2) (by fun_prop)
      ((integrable_norm_sub_pow_mul_maxwellianRT ρ u hR hT 4).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring))
  have hint2 : Integrable (fun v ↦ ((d : ℝ) * R * T) * g v) volume :=
    ((integrable_mul_of_weightedVelL2 hR hρ hT g (ψ := fun _ ↦ 1) aestronglyMeasurable_const
      (by simpa using integrable_maxwellianRT ρ u hR hT)).const_mul ((d : ℝ) * R * T)).congr
        (Filter.Eventually.of_forall fun v ↦ by simp [mul_comm])
  have hsub : (fun v ↦ g v * (‖v - u‖ ^ 2 - (d : ℝ) * R * T)) =
      fun v ↦ g v * ‖v - u‖ ^ 2 - ((d : ℝ) * R * T) * g v := by ext v; ring
  rw [collProj_eq_zero_iff, collisionInvariantSubspace_eq_centered_span R ρ u T hR hρ hT,
    Submodule.mem_orthogonal]
  constructor
  · intro h; refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rw [← inner_maxwellianLp_right hR hρ hT g, real_inner_comm]
      exact h _ (Submodule.subset_span (Set.mem_insert _ _))
    · have hc := h _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
      rw [real_inner_comm, inner_maxwellianCenteredCoordLp_right hR hρ hT g i] at hc
      simpa only [mul_comm] using hc
    · have he := h _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      have hm := h _ (Submodule.subset_span (Set.mem_insert _ _))
      rw [real_inner_comm, inner_maxwellianCenteredEnergyOrthogLp_right hR hρ hT g] at he
      rw [real_inner_comm, inner_maxwellianLp_right hR hρ hT g] at hm
      rw [hsub, integral_sub hint1 hint2, integral_const_mul, hm, mul_zero, sub_zero] at he
      simpa only [mul_comm] using he
  · rintro ⟨hm, hc, he⟩ w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
    rintro y (rfl | rfl | ⟨i, rfl⟩)
    · rw [real_inner_comm, inner_maxwellianLp_right hR hρ hT g, hm]
    · rw [real_inner_comm, inner_maxwellianCenteredEnergyOrthogLp_right hR hρ hT g,
        hsub, integral_sub hint1 hint2, integral_const_mul, hm, mul_zero, sub_zero]
      simpa only [mul_comm] using he
    · rw [real_inner_comm, inner_maxwellianCenteredCoordLp_right hR hρ hT g i]
      simpa only [mul_comm] using hc i

/-- Explicit orthogonal expansion of `collProj R ρ u T g` in the centered basis for `1 ≤ d`. -/
theorem collProj_apply_eq {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T) :
    collProj R ρ u T g =
      ((∫ v, g v) / ρ) • maxwellianLp R ρ u T hR hρ hT +
      ∑ i : Fin d, ((∫ v, g v * (v i - u i)) / (ρ * R * T)) •
        maxwellianCenteredCoordLp R ρ u T hR hρ hT i +
      ((∫ v, g v * (‖v - u‖ ^ 2 - (d : ℝ) * R * T)) / (2 * (d : ℝ) * ρ * (R * T) ^ 2)) •
        maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT := by
  let M := maxwellianLp R ρ u T hR hρ hT
  let C := maxwellianCenteredCoordLp R ρ u T hR hρ hT
  let E := maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT
  let p : WeightedVelL2 R ρ u T := ((∫ v, g v) / ρ) • M +
    ∑ i : Fin d, ((∫ v, g v * (v i - u i)) / (ρ * R * T)) • C i +
    ((∫ v, g v * (‖v - u‖ ^ 2 - (d : ℝ) * R * T)) / (2 * (d : ℝ) * ρ * (R * T) ^ 2)) • E
  have hp_mem : p ∈ (collisionInvariantSubspace R ρ u T).topologicalClosure :=
    Submodule.le_topologicalClosure _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (maxwellianLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT))
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (maxwellianCenteredCoordLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT i)))
      (Submodule.smul_mem _ _
        (maxwellianCenteredEnergyOrthogLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT)))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hM_eq : ⟪p, M⟫_ℝ = ⟪g, M⟫_ℝ := by
    simp only [p, inner_add_left, inner_smul_left, sum_inner, conj_trivial]
    rw [real_inner_self_eq_norm_sq, norm_sq_maxwellianLp, inner_maxwellianLp_right hR hρ hT g,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_comm, inner_maxwellianLp_centeredCoord, mul_zero],
      real_inner_comm M E, inner_maxwellianLp_centeredEnergyOrthog, mul_zero, add_zero, add_zero,
      div_mul_cancel₀ _ hρ.ne']
  have hC_eq (j : Fin d) : ⟪p, C j⟫_ℝ = ⟪g, C j⟫_ℝ := by
    simp only [p, inner_add_left, inner_smul_left, sum_inner, conj_trivial]
    rw [inner_maxwellianLp_centeredCoord, mul_zero, zero_add, real_inner_comm (C j) E,
      inner_centeredCoord_centeredEnergyOrthog, mul_zero, add_zero,
      inner_maxwellianCenteredCoordLp_right hR hρ hT g j, Finset.sum_eq_single j]
    · rw [inner_centeredCoord_centeredCoord, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        div_mul_cancel₀ _ (by positivity)]
    · intro i _ hij
      rw [inner_centeredCoord_centeredCoord, ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hE_eq : ⟪p, E⟫_ℝ = ⟪g, E⟫_ℝ := by
    simp only [p, inner_add_left, inner_smul_left, sum_inner, conj_trivial]
    rw [inner_maxwellianLp_centeredEnergyOrthog, mul_zero, zero_add, real_inner_self_eq_norm_sq,
      norm_sq_maxwellianCenteredEnergyOrthogLp,
      inner_maxwellianCenteredEnergyOrthogLp_right hR hρ hT g,
      Finset.sum_eq_zero fun i _ ↦ by rw [inner_centeredCoord_centeredEnergyOrthog, mul_zero],
      zero_add, div_mul_cancel₀ _ (by positivity)]
  have horth : ∀ w ∈ (collisionInvariantSubspace R ρ u T).topologicalClosure, ⟪g - p, w⟫_ℝ = 0 := by
    intro w hw
    rw [topologicalClosure_collisionInvariantSubspace R ρ u T hR hρ hT,
      collisionInvariantSubspace_eq_centered_span R ρ u T hR hρ hT] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
    rintro y (rfl | rfl | ⟨j, rfl⟩)
    · rw [inner_sub_left, hM_eq, sub_self]
    · rw [inner_sub_left, hE_eq, sub_self]
    · rw [inner_sub_left, hC_eq j, sub_self]
  rw [collProj_def]
  exact (collisionInvariantSubspace R ρ u T).topologicalClosure
    |>.eq_starProjection_of_mem_of_inner_eq_zero hp_mem horth

/-- **Non-trivial shear-stress witness in `N(L)ᗮ`** (for `2 ≤ d`):
`(v₀ - u₀)(v₁ - u₁) M(v)` lies in `N(L)ᗮ` with `(0,1)` shear moment `ρ * (R * T)^2`. -/
theorem exists_nonzero_deviatoric_mem_collisionInvariantSubspace_orthogonal {d : ℕ} (hd : 2 ≤ d)
    {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ∃ g : WeightedVelL2 R ρ u T, g ∈ (collisionInvariantSubspace R ρ u T)ᗮ ∧
      ∫ v, (v ⟨0, by omega⟩ - u ⟨0, by omega⟩) * (v ⟨1, by omega⟩ - u ⟨1, by omega⟩) * g v =
        ρ * (R * T) ^ 2 := by
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by intro h; exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ (v i₀ - u i₀) * (v i₁ - u i₁)
  have hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume :=
    (integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT i₀ i₁ 2 2).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp [ψ]; ring)
  let g := maxwellianMulLp hR hρ hT (by fun_prop : Continuous ψ).aestronglyMeasurable hψ2
  have hcoe : g =ᵐ[volume] fun v ↦ ψ v * maxwellianRT R ρ u T v :=
    coeFn_maxwellianMulLp hR hρ hT (by fun_prop : Continuous ψ).aestronglyMeasurable hψ2
  have hint_g (w trg : EuclideanSpace ℝ (Fin d) → ℝ)
      (hw : ∀ v, w v * (ψ v * maxwellianRT R ρ u T v) = trg v) : ∫ v, w v * g v = ∫ v, trg v :=
    integral_congr_ae (hcoe.mono fun v hv ↦ by dsimp only at hv ⊢; rw [hv, hw])
  have hm : ∫ v, g v = 0 := by
    rw [integral_congr_ae hcoe]
    change ∫ v, (v i₀ - u i₀) * (v i₁ - u i₁) * maxwellianRT R ρ u T v = 0
    rw [integral_sub_coord_mul_sub_coord_mul_maxwellianRT ρ u hR hT i₀ i₁]; simp [hne]
  have hc (j : Fin d) : ∫ v, (v j - u j) * g v = 0 := by
    rw [hint_g (fun v ↦ v j - u j)
        (fun v ↦ (v j - u j) * (v i₀ - u i₀) * (v i₁ - u i₁) * maxwellianRT R ρ u T v)
        (fun v ↦ by dsimp [ψ]; ring)]
    exact integral_sub_coord_mul_three_maxwellianRT ρ u hR hT j i₀ i₁
  have he : ∫ v, ‖v - u‖ ^ 2 * g v = 0 := by
    rw [hint_g (fun v ↦ ‖v - u‖ ^ 2)
        (fun v ↦ ‖v - u‖ ^ 2 * (v i₀ - u i₀) * (v i₁ - u i₁) * maxwellianRT R ρ u T v)
        (fun v ↦ by dsimp [ψ]; ring),
      integral_norm_sub_sq_mul_sub_coord_sq_mul_maxwellianRT ρ u hR hT]; simp [hne]
  have hmom : ∫ v, (v i₀ - u i₀) * (v i₁ - u i₁) * g v = ρ * (R * T) ^ 2 := by
    rw [hint_g (fun v ↦ (v i₀ - u i₀) * (v i₁ - u i₁))
        (fun v ↦ (v i₀ - u i₀) * (v i₀ - u i₀) * (v i₁ - u i₁) * (v i₁ - u i₁) *
          maxwellianRT R ρ u T v)
        (fun v ↦ by dsimp [ψ]; ring),
      integral_sub_coord_four_mul_maxwellianRT ρ u hR hT i₀ i₀ i₁ i₁]; simp [hne]
  exact ⟨g, (collProj_eq_zero_iff R ρ u T).mp
    ((collProj_eq_zero_iff_centered_moments hR hρ hT).mpr ⟨hm, hc, he⟩), hmom⟩

/-- **Non-triviality of `N(L)ᗮ`** (for `1 ≤ d`): `N(L)ᗮ` is nontrivial. -/
theorem exists_nonzero_mem_collisionInvariantSubspace_orthogonal {d : ℕ} (hd : 1 ≤ d)
    {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ∃ g : WeightedVelL2 R ρ u T, g ≠ 0 ∧ g ∈ (collisionInvariantSubspace R ρ u T)ᗮ := by
  by_cases hd2 : 2 ≤ d
  · obtain ⟨g, hg_mem, hmom⟩ :=
      exists_nonzero_deviatoric_mem_collisionInvariantSubspace_orthogonal hd2 hR hρ hT
    refine ⟨g, fun h0 ↦ ?_, hg_mem⟩
    have h0_ae : (g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 :=
      (ae_eq_velWeightMeasure_iff hR hρ hT).mp (h0 ▸ Lp.coeFn_zero ℝ 2 _)
    have h1 : (fun v ↦ (v ⟨0, by omega⟩ - u ⟨0, by omega⟩) *
        (v ⟨1, by omega⟩ - u ⟨1, by omega⟩) * g v) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h0_ae] with v hv; simp [hv]
    rw [integral_congr_ae h1, integral_zero] at hmom
    have hpos : 0 < ρ * (R * T) ^ 2 := by positivity
    linarith
  · have hd1 : d = 1 := by omega
    subst hd1
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ (v 0 - u 0) ^ 3 - 3 * R * T * (v 0 - u 0)
    have hint_pow (k : ℕ) : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦
        (v 0 - u 0) ^ k * maxwellianRT R ρ u T v) volume := by
      simpa using integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT 0 0 k 0
    have hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume :=
      (((hint_pow 6).sub ((hint_pow 4).const_mul (6 * R * T))).add
        ((hint_pow 2).const_mul (9 * (R * T) ^ 2))).congr
          (Filter.Eventually.of_forall fun v ↦ by dsimp [ψ]; ring)
    let g := maxwellianMulLp hR hρ hT (by fun_prop : Continuous ψ).aestronglyMeasurable hψ2
    have hcoe : g =ᵐ[volume] fun v ↦ ψ v * maxwellianRT R ρ u T v :=
      coeFn_maxwellianMulLp hR hρ hT (by fun_prop : Continuous ψ).aestronglyMeasurable hψ2
    have hg_ne : g ≠ 0 := by
      intro h0
      have hsq : ‖g‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
      have h6 : ∫ v : EuclideanSpace ℝ (Fin 1), (v 0 - u 0) ^ 6 * maxwellianRT R ρ u T v =
          15 * ρ * (R * T) ^ 3 := by
        rw [show (fun v : EuclideanSpace ℝ (Fin 1) ↦ (v 0 - u 0) ^ 6 * maxwellianRT R ρ u T v) =
            fun v ↦ ‖v - u‖ ^ 6 * maxwellianRT R ρ u T v by
          ext v; rw [show ‖v - u‖ ^ 6 = (‖v - u‖ ^ 2) ^ 3 by ring,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp only [PiLp.sub_apply]; ring,
          integral_norm_sub_pow_six_mul_maxwellianRT ρ u hR hT]; norm_num
      have h4 : ∫ v : EuclideanSpace ℝ (Fin 1), (v 0 - u 0) ^ 4 * maxwellianRT R ρ u T v =
          3 * ρ * (R * T) ^ 2 := by
        rw [show (fun v : EuclideanSpace ℝ (Fin 1) ↦ (v 0 - u 0) ^ 4 * maxwellianRT R ρ u T v) =
            fun v ↦ ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v by
          ext v; rw [show ‖v - u‖ ^ 4 = (‖v - u‖ ^ 2) ^ 2 by ring,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp only [PiLp.sub_apply]; ring,
          integral_norm_sub_pow_four_mul_maxwellianRT ρ u hR hT]; norm_num
      have h2 : ∫ v : EuclideanSpace ℝ (Fin 1), (v 0 - u 0) ^ 2 * maxwellianRT R ρ u T v =
          ρ * R * T := by
        simpa [sq] using integral_sub_coord_mul_sub_coord_mul_maxwellianRT ρ u hR hT 0 0
      have h12 : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦
          (v 0 - u 0) ^ 6 * maxwellianRT R ρ u T v -
            6 * R * T * ((v 0 - u 0) ^ 4 * maxwellianRT R ρ u T v)) volume :=
        (hint_pow 6).sub ((hint_pow 4).const_mul (6 * R * T))
      rw [norm_sq_maxwellianMulLp, show (fun v : EuclideanSpace ℝ (Fin 1) ↦
            ψ v ^ 2 * maxwellianRT R ρ u T v) =
          fun v ↦ ((v 0 - u 0) ^ 6 * maxwellianRT R ρ u T v -
            6 * R * T * ((v 0 - u 0) ^ 4 * maxwellianRT R ρ u T v)) +
            9 * (R * T) ^ 2 * ((v 0 - u 0) ^ 2 * maxwellianRT R ρ u T v) by
          ext v; dsimp [ψ]; ring,
        integral_add h12 ((hint_pow 2).const_mul (9 * (R * T) ^ 2)),
        integral_sub (hint_pow 6) ((hint_pow 4).const_mul (6 * R * T)),
        integral_const_mul, integral_const_mul, h6, h4, h2] at hsq
      have hpos : 0 < 6 * ρ * (R * T) ^ 3 := by positivity
      linarith
    have hodd (k : ℕ) (hk : Odd k) :
        ∫ v : EuclideanSpace ℝ (Fin 1), (v 0 - u 0) ^ k * maxwellianRT R ρ u T v = 0 := by
      simpa using integral_prod_pow_sub_mul_maxwellianRT_eq_zero_of_odd ρ u hR hT
        (fun _ ↦ k) (by simpa using hk)
    have hint_g (w trg : EuclideanSpace ℝ (Fin 1) → ℝ)
        (hw : ∀ v, w v * (ψ v * maxwellianRT R ρ u T v) = trg v) : ∫ v, w v * g v = ∫ v, trg v :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by dsimp only at hv ⊢; rw [hv, hw])
    have hm : ∫ v, g v = 0 := by
      have hi1 : Integrable (fun v ↦ (v 0 - u 0) * maxwellianRT R ρ u T v) volume := by
        simpa using hint_pow 1
      rw [integral_congr_ae hcoe, show (fun v ↦ ψ v * maxwellianRT R ρ u T v) =
          fun v ↦ (v 0 - u 0) ^ 3 * maxwellianRT R ρ u T v -
            (3 * R * T) * ((v 0 - u 0) * maxwellianRT R ρ u T v) by ext v; dsimp [ψ]; ring,
        integral_sub (hint_pow 3) (hi1.const_mul (3 * R * T)), integral_const_mul,
        hodd 3 ⟨1, rfl⟩, integral_sub_coord_mul_maxwellianRT ρ u hR hT 0]; ring
    have hc (j : Fin 1) : ∫ v, (v j - u j) * g v = 0 := by
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      have hsub : (fun v : EuclideanSpace ℝ (Fin 1) ↦
          (v 0 - u 0) * (ψ v * maxwellianRT R ρ u T v)) =
          fun v ↦ (v 0 - u 0) * (v 0 - u 0) * (v 0 - u 0) * (v 0 - u 0) * maxwellianRT R ρ u T v -
            (3 * R * T) * ((v 0 - u 0) * (v 0 - u 0) * maxwellianRT R ρ u T v) := by
        ext v; dsimp [ψ]; ring
      rw [hint_g (fun v ↦ v 0 - u 0)
          (fun v ↦ (v 0 - u 0) * (v 0 - u 0) * (v 0 - u 0) * (v 0 - u 0) * maxwellianRT R ρ u T v -
            (3 * R * T) * ((v 0 - u 0) * (v 0 - u 0) * maxwellianRT R ρ u T v))
          (fun v ↦ congrFun hsub v),
        integral_sub
          ((hint_pow 4).congr (Filter.Eventually.of_forall fun v ↦ by dsimp; ring))
          (((hint_pow 2).const_mul (3 * R * T)).congr
            (Filter.Eventually.of_forall fun v ↦ by dsimp; ring)),
        integral_const_mul, integral_sub_coord_four_mul_maxwellianRT ρ u hR hT 0 0 0 0,
        integral_sub_coord_mul_sub_coord_mul_maxwellianRT ρ u hR hT 0 0]; simp; ring
    have he : ∫ v, ‖v - u‖ ^ 2 * g v = 0 := by
      have hsub : (fun v : EuclideanSpace ℝ (Fin 1) ↦
          ‖v - u‖ ^ 2 * (ψ v * maxwellianRT R ρ u T v)) =
          fun v ↦ (v 0 - u 0) ^ 5 * maxwellianRT R ρ u T v -
            (3 * R * T) * ((v 0 - u 0) ^ 3 * maxwellianRT R ρ u T v) := by
        ext v; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        simp only [PiLp.sub_apply, ψ]; ring
      rw [hint_g (fun v ↦ ‖v - u‖ ^ 2)
          (fun v ↦ (v 0 - u 0) ^ 5 * maxwellianRT R ρ u T v -
            (3 * R * T) * ((v 0 - u 0) ^ 3 * maxwellianRT R ρ u T v))
          (fun v ↦ congrFun hsub v),
        integral_sub (hint_pow 5) ((hint_pow 3).const_mul (3 * R * T)),
        integral_const_mul, hodd 5 ⟨2, rfl⟩, hodd 3 ⟨1, rfl⟩]; ring
    exact ⟨g, hg_ne, (collProj_eq_zero_iff R ρ u T).mp
      ((collProj_eq_zero_iff_centered_moments hR hρ hT).mpr ⟨hm, hc, he⟩)⟩

end CollisionInvariants

end Papers.arxiv_2511_05514
