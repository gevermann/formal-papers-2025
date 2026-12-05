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

public import Papers.arxiv_2511_05514.CollisionPseudoinverse
public import Papers.arxiv_2511_05514.StreamingProjection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Conditional Chapman--Enskog Remainder Estimate and Grönwall Energy Closure

Orthogonal parallel/non-hydrodynamic remainder decomposition
$R_\varepsilon = R_\varepsilon^\parallel + R_\varepsilon^\perp$, spectral-gap coercivity and
spatial $L^2_x L^2_v(M^{-1})$ dissipation estimates, Hilbert-space PDE-to-energy inequalities
via Young's inequality, and conditional $O(\varepsilon^2)$ Chapman--Enskog remainder closure
(`arXiv:2511.05514`), under standard Lean axioms.

## Source correspondence (`Molecular_Seeds_of_Shear_final.tex`)

* `\label{lem:projection}` (lines 549--550): `parallel_euler_commutator_bound`.
* `\label{sec:remainder}`, `\label{eq:remainder-pde}` (lines 757--783):
  `orthog_energy_ineq_of_remainder_pde`, `parallel_energy_ineq_of_remainder_pde`,
  `hilbert_remainder_pde_closure`, `conditional_chapman_enskog_remainder_estimate`,
  `conditional_chapman_enskog_ansatz_remainder_estimate`.
* `\label{app:conditional-remainder}` (Appendix B, lines 875--896): `remainderParallel`,
  `remainderOrthog`, `norm_sq_eq_remainderParallel_add_remainderOrthog`,
  `integral_norm_sq_eq_remainderParallel_add_remainderOrthog`,
  `conditional_remainder_energy_closure`, `conditional_remainder_energy_closure_dissipation`.
* Joint non-vacuity trajectory witness: `exists_remainder_trajectory_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2511_05514

open MeasureTheory Real Set
open scoped InnerProductSpace

/-! ### 1. Parallel–Orthogonal Energy Decomposition -/
section ParallelOrthogDecomp
variable {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}

private lemma collProj_apply_mem_any (g : WeightedVelL2 R ρ u T) :
    collProj R ρ u T g ∈ collisionInvariantSubspace R ρ u T := by
  have sub (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
      {f : WeightedVelL2 R ρ u T | f =ᵐ[volume] ψ}.Subsingleton := fun _ h₁ _ h₂ ↦
    Lp.ext ((h₁.trans h₂.symm).filter_mono
      (velWeightMeasure_absolutelyContinuous_volume R ρ u T).ae_le)
  have h1 : {f : WeightedVelL2 R ρ u T |
      ∃ i : Fin d, f =ᵐ[volume] fun v ↦ v i * maxwellianRT R ρ u T v}.Finite :=
    (Set.finite_iUnion fun i : Fin d ↦ (sub fun v ↦ v i * maxwellianRT R ρ u T v).finite).subset
      fun _ ⟨i, hi⟩ ↦ Set.mem_iUnion.mpr ⟨i, hi⟩
  have hfin : FiniteDimensional ℝ (collisionInvariantSubspace R ρ u T) := by
    rw [collisionInvariantSubspace_def]
    exact FiniteDimensional.span_of_finite ℝ ((sub _).finite.union (h1.union (sub _).finite))
  rw [collProj_def]
  simpa only [Submodule.topologicalClosure_eq_self (collisionInvariantSubspace R ρ u T)] using
    (collisionInvariantSubspace R ρ u T).topologicalClosure.starProjection_apply_mem g

/-- Parallel (hydrodynamic) remainder component `R_ε^‖ = Π R_ε` in `WeightedVelL2 R ρ u T`. -/
def remainderParallel (r : WeightedVelL2 R ρ u T) : WeightedVelL2 R ρ u T := collProj R ρ u T r
/-- Defining formula for `remainderParallel`. -/
theorem remainderParallel_def (r : WeightedVelL2 R ρ u T) :
    remainderParallel r = collProj R ρ u T r := by rfl
/-- Orthogonal (non-hydrodynamic) remainder component `R_ε^⊥ = (I - Π) R_ε`. -/
def remainderOrthog (r : WeightedVelL2 R ρ u T) : WeightedVelL2 R ρ u T := r - collProj R ρ u T r
/-- Defining formula for `remainderOrthog`. -/
theorem remainderOrthog_def (r : WeightedVelL2 R ρ u T) :
    remainderOrthog r = r - collProj R ρ u T r := by rfl
/-- `remainderParallel r` lies in `collisionInvariantSubspace R ρ u T`. -/
theorem remainderParallel_mem_collisionInvariantSubspace (r : WeightedVelL2 R ρ u T) :
    remainderParallel r ∈ collisionInvariantSubspace R ρ u T := collProj_apply_mem_any r
/-- `remainderOrthog r` lies in `(collisionInvariantSubspace R ρ u T)ᗮ`. -/
theorem remainderOrthog_mem_orthogonal (r : WeightedVelL2 R ρ u T) :
    remainderOrthog r ∈ (collisionInvariantSubspace R ρ u T)ᗮ :=
  sub_collProj_mem_orthogonal R ρ u T r
/-- Remainder decomposition `R_ε^‖ + R_ε^⊥ = R_ε`. -/
@[simp] theorem remainderParallel_add_remainderOrthog (r : WeightedVelL2 R ρ u T) :
    remainderParallel r + remainderOrthog r = r := add_sub_cancel (collProj R ρ u T r) r
/-- Applying `collProj` to `remainderParallel r` leaves it unchanged. -/
@[simp] theorem collProj_remainderParallel (r : WeightedVelL2 R ρ u T) :
    collProj R ρ u T (remainderParallel r) = remainderParallel r := collProj_idempotent R ρ u T r
/-- Applying `collProj` to `remainderOrthog r` gives `0`. -/
@[simp] theorem collProj_remainderOrthog (r : WeightedVelL2 R ρ u T) :
    collProj R ρ u T (remainderOrthog r) = 0 :=
  (collProj_eq_zero_iff R ρ u T).mpr (remainderOrthog_mem_orthogonal r)
/-- Orthogonality of parallel and orthogonal remainder components: `⟪r^‖, r^⊥⟫_ℝ = 0`. -/
@[simp] theorem inner_remainderParallel_remainderOrthog (r : WeightedVelL2 R ρ u T) :
    ⟪remainderParallel r, remainderOrthog r⟫_ℝ = 0 := by
  rw [remainderParallel_def, remainderOrthog_def, inner_sub_right,
    ← collProj_isSymmetric R ρ u T (collProj R ρ u T r) r, collProj_idempotent, sub_self]
/-- Pointwise velocity-space Pythagoras identity `‖r‖² = ‖r^‖‖² + ‖r^⊥‖²`. -/
theorem norm_sq_eq_remainderParallel_add_remainderOrthog (r : WeightedVelL2 R ρ u T) :
    ‖r‖ ^ 2 = ‖remainderParallel r‖ ^ 2 + ‖remainderOrthog r‖ ^ 2 :=
  norm_sq_eq_collProj_add_sub_collProj R ρ u T r
/-- Non-expansiveness of `remainderParallel`: `‖r^‖‖ ≤ ‖r‖`. -/
theorem norm_remainderParallel_le (r : WeightedVelL2 R ρ u T) : ‖remainderParallel r‖ ≤ ‖r‖ :=
  collProj_norm_le R ρ u T r
/-- Non-expansiveness of `remainderOrthog`: `‖r^⊥‖ ≤ ‖r‖`. -/
theorem norm_remainderOrthog_le (r : WeightedVelL2 R ρ u T) : ‖remainderOrthog r‖ ≤ ‖r‖ :=
  sub_collProj_norm_le R ρ u T r
end ParallelOrthogDecomp

section SpatialEnergySplitting
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R ρ : Ω → ℝ} {u : Ω → EuclideanSpace ℝ (Fin d)} {T : Ω → ℝ}
  {r : (x : Ω) → WeightedVelL2 (R x) (ρ x) (u x) (T x)}

/-- Spatial `L²_x(Ω, μ; L²_v(M⁻¹))` energy splitting into parallel and orthogonal parts. -/
theorem integral_norm_sq_eq_remainderParallel_add_remainderOrthog
    (hpar : Integrable (fun x ↦ ‖remainderParallel (r x)‖ ^ 2) μ)
    (horth : Integrable (fun x ↦ ‖remainderOrthog (r x)‖ ^ 2) μ) : ∫ x, ‖r x‖ ^ 2 ∂μ =
    (∫ x, ‖remainderParallel (r x)‖ ^ 2 ∂μ) + ∫ x, ‖remainderOrthog (r x)‖ ^ 2 ∂μ :=
  (integral_congr_ae <| Filter.Eventually.of_forall fun x ↦
    norm_sq_eq_remainderParallel_add_remainderOrthog (r x)).trans (integral_add hpar horth)
/-- Integrability of `x ↦ ‖remainderParallel (r x)‖²` from `‖r x‖²` integrability. -/
theorem integrable_remainderParallel_norm_sq (hr : Integrable (fun x ↦ ‖r x‖ ^ 2) μ)
    (hm : AEStronglyMeasurable (fun x ↦ ‖remainderParallel (r x)‖ ^ 2) μ) :
    Integrable (fun x ↦ ‖remainderParallel (r x)‖ ^ 2) μ :=
  hr.mono' hm <| Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_remainderParallel_le (r x)) 2)
/-- Integrability of `x ↦ ‖remainderOrthog (r x)‖²` from `‖r x‖²` integrability. -/
theorem integrable_remainderOrthog_norm_sq (hr : Integrable (fun x ↦ ‖r x‖ ^ 2) μ)
    (hm : AEStronglyMeasurable (fun x ↦ ‖remainderOrthog (r x)‖ ^ 2) μ) :
    Integrable (fun x ↦ ‖remainderOrthog (r x)‖ ^ 2) μ :=
  hr.mono' hm <| Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_remainderOrthog_le (r x)) 2)
end SpatialEnergySplitting

/-! ### 2. Spectral-Gap Dissipation, Hilbert-Space PDE Inequality, and Spatial Coercivity -/
section CollisionDissipation
variable {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
  {L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T} {lam₀ : ℝ}

/-- Under `IsCollisionInvariantNullOn`, `remainderParallel r ∈ L.domain`. -/
theorem remainderParallel_mem_domain_of_null (hNull : IsCollisionInvariantNullOn R ρ u T L)
    (r : WeightedVelL2 R ρ u T) : remainderParallel r ∈ L.domain :=
  hNull.le_domain (remainderParallel_mem_collisionInvariantSubspace r)
/-- Under `IsCollisionInvariantNullOn`, `remainderOrthog r ∈ L.domain` for `r ∈ L.domain`. -/
theorem remainderOrthog_mem_domain_of_null (hNull : IsCollisionInvariantNullOn R ρ u T L)
    {r : WeightedVelL2 R ρ u T} (hr : r ∈ L.domain) : remainderOrthog r ∈ L.domain :=
  L.domain.sub_mem hr (hNull.le_domain (collProj_apply_mem_any r))
/-- Under `IsCollisionInvariantNullOn`, `L (remainderOrthog r) = L r`. -/
theorem apply_remainderOrthog_eq (hNull : IsCollisionInvariantNullOn R ρ u T L) (r : L.domain) :
    L ⟨remainderOrthog (r : WeightedVelL2 R ρ u T),
      remainderOrthog_mem_domain_of_null hNull r.2⟩ = L r := by
  rw [show (⟨remainderOrthog _, remainderOrthog_mem_domain_of_null hNull r.2⟩ : L.domain) =
      r - ⟨collProj R ρ u T r, hNull.le_domain (collProj_apply_mem_any r.1)⟩ from Subtype.ext rfl,
    LinearPMap.map_sub, hNull.apply_eq_zero (collProj_apply_mem_any r.1), sub_zero]
/-- **Orthogonal dissipation from spectral gap**: `⟪L r, r^⊥⟫_ℝ ≤ -lam₀ * ‖r^⊥‖²`. -/
theorem inner_apply_remainderOrthog_le (hNull : IsCollisionInvariantNullOn R ρ u T L)
    (hGap : IsSpectralGapCoercive R ρ u T L lam₀) (r : L.domain) :
    ⟪L r, remainderOrthog (r : WeightedVelL2 R ρ u T)⟫_ℝ ≤
      -lam₀ * ‖remainderOrthog (r : WeightedVelL2 R ρ u T)‖ ^ 2 := by
  have hcoerc := ((isSpectralGapCoercive_iff R ρ u T L lam₀).mp hGap).2
    ⟨remainderOrthog (r : WeightedVelL2 R ρ u T), remainderOrthog_mem_domain_of_null hNull r.2⟩
    (remainderOrthog_mem_orthogonal r.1)
  rw [apply_remainderOrthog_eq hNull r, inner_neg_left] at hcoerc; linarith
/-- For a formally symmetric collision operator, `lam₀ * ‖r^⊥‖² ≤ ⟪-L r, r⟫_ℝ`. -/
theorem inner_neg_apply_self_ge_of_formalAdjoint (hSym : L.IsFormalAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L)
    (hGap : IsSpectralGapCoercive R ρ u T L lam₀) (r : L.domain) :
    lam₀ * ‖remainderOrthog (r : WeightedVelL2 R ρ u T)‖ ^ 2 ≤
      ⟪-L r, (r : WeightedVelL2 R ρ u T)⟫_ℝ := by
  have hdecomp : ⟪L r, (r : WeightedVelL2 R ρ u T)⟫_ℝ =
      ⟪L r, remainderOrthog (r : WeightedVelL2 R ρ u T)⟫_ℝ := by
    conv_lhs => rw [← remainderParallel_add_remainderOrthog r.1]
    rw [inner_add_right, inner_apply_eq_zero_of_mem_collisionInvariantSubspace hSym hNull r
      (remainderParallel_mem_collisionInvariantSubspace r.1), zero_add]
  rw [inner_neg_left, hdecomp]; linarith [inner_apply_remainderOrthog_le hNull hGap r]
end CollisionDissipation

section SpatialDissipation
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R ρ : Ω → ℝ} {u : Ω → EuclideanSpace ℝ (Fin d)} {T : Ω → ℝ}
  {L_op : (x : Ω) → WeightedVelL2 (R x) (ρ x) (u x) (T x) →ₗ.[ℝ]
    WeightedVelL2 (R x) (ρ x) (u x) (T x)} {lam₀ ε : ℝ}

/-- **Spatial `L²_x L²_v(M⁻¹)` dissipation inequality**:
`(lam₀ / ε) * ∫ x, ‖r^⊥(x)‖² ∂μ ≤ -ε⁻¹ * ∫ x, ⟪L_x r(x), r^⊥(x)⟫_ℝ ∂μ`. -/
theorem integral_remainder_dissipation_le (hε : 0 < ε)
    (hNull : ∀ x, IsCollisionInvariantNullOn (R x) (ρ x) (u x) (T x) (L_op x))
    (hGap : ∀ x, IsSpectralGapCoercive (R x) (ρ x) (u x) (T x) (L_op x) lam₀)
    {r : (x : Ω) → WeightedVelL2 (R x) (ρ x) (u x) (T x)} (hr_dom : ∀ x, r x ∈ (L_op x).domain)
    (hL_int : Integrable (fun x ↦ ⟪L_op x ⟨r x, hr_dom x⟩, remainderOrthog (r x)⟫_ℝ) μ)
    (horth_int : Integrable (fun x ↦ ‖remainderOrthog (r x)‖ ^ 2) μ) :
    (lam₀ / ε) * ∫ x, ‖remainderOrthog (r x)‖ ^ 2 ∂μ ≤
      -(ε⁻¹ * ∫ x, ⟪L_op x ⟨r x, hr_dom x⟩, remainderOrthog (r x)⟫_ℝ ∂μ) := by
  have hmono := integral_mono (hL_int.const_mul ε⁻¹) (horth_int.const_mul (-(lam₀ / ε))) fun x ↦
    (mul_le_mul_of_nonneg_left (inner_apply_remainderOrthog_le (hNull x) (hGap x)
      ⟨r x, hr_dom x⟩) (inv_nonneg.mpr hε.le)).trans_eq (by ring)
  rw [integral_const_mul, integral_const_mul] at hmono; linarith
/-- Symmetric-operator spatial `L²_x L²_v(M⁻¹)` dissipation via `⟪L_x r(x), r(x)⟫_ℝ`. -/
theorem integral_remainder_dissipation_le_of_formalAdjoint (hε : 0 < ε)
    (hSym : ∀ x, (L_op x).IsFormalAdjoint (L_op x))
    (hNull : ∀ x, IsCollisionInvariantNullOn (R x) (ρ x) (u x) (T x) (L_op x))
    (hGap : ∀ x, IsSpectralGapCoercive (R x) (ρ x) (u x) (T x) (L_op x) lam₀)
    {r : (x : Ω) → WeightedVelL2 (R x) (ρ x) (u x) (T x)} (hr_dom : ∀ x, r x ∈ (L_op x).domain)
    (hL_int : Integrable (fun x ↦ ⟪L_op x ⟨r x, hr_dom x⟩, r x⟫_ℝ) μ)
    (horth_int : Integrable (fun x ↦ ‖remainderOrthog (r x)‖ ^ 2) μ) :
    (lam₀ / ε) * ∫ x, ‖remainderOrthog (r x)‖ ^ 2 ∂μ ≤
      -(ε⁻¹ * ∫ x, ⟪L_op x ⟨r x, hr_dom x⟩, r x⟫_ℝ ∂μ) := by
  have hmono := integral_mono (horth_int.const_mul (lam₀ / ε)) (hL_int.const_mul ε⁻¹).neg
    fun x ↦ by
      have hx := inner_neg_apply_self_ge_of_formalAdjoint (hSym x) (hNull x) (hGap x)
        ⟨r x, hr_dom x⟩
      rw [inner_neg_left] at hx
      exact (by ring : (lam₀ / ε) * ‖remainderOrthog (r x)‖ ^ 2 =
        ε⁻¹ * (lam₀ * ‖remainderOrthog (r x)‖ ^ 2)).le.trans
        ((mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hε.le)).trans_eq <| by
          rw [Pi.neg_apply]; ring)
  rwa [integral_const_mul, show (∫ x, (-fun x ↦ ε⁻¹ * ⟪L_op x ⟨r x, hr_dom x⟩, r x⟫_ℝ) x ∂μ) =
    -∫ x, ε⁻¹ * ⟪L_op x ⟨r x, hr_dom x⟩, r x⟫_ℝ ∂μ from integral_neg _,
    integral_const_mul] at hmono
end SpatialDissipation

section HilbertPDEEnergy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma young_mul_le {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    a * b ≤ (δ / 2) * a ^ 2 + (1 / (2 * δ)) * b ^ 2 := by
  linarith [div_nonneg (sq_nonneg (δ * a - b)) (by positivity : 0 ≤ 2 * δ), show (δ * a - b) ^ 2 /
    (2 * δ) = (δ / 2) * a ^ 2 + (1 / (2 * δ)) * b ^ 2 - a * b by field_simp [hδ.ne']; ring]
private lemma proj_idem {P : H →L[ℝ] H} (hP : IsIdempotentElem P) (x : H) : P (P x) = P x :=
  ContinuousLinearMap.ext_iff.mp hP x
private lemma proj_symm [CompleteSpace H] {P : H →L[ℝ] H} (hP : IsSelfAdjoint P) (x y : H) :
    ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP x y
private lemma orthogProj_pde_inner_split [CompleteSpace H] {P : H →L[ℝ] H}
    (hP_idem : IsIdempotentElem P) (hP_sa : IsSelfAdjoint P) {A : H →ₗ.[ℝ] H}
    {r_dot res x : H} {ε : ℝ} (hx : x ∈ A.domain) (hr_pde : r_dot = ε⁻¹ • A ⟨x, hx⟩ + res) :
    ⟪(ContinuousLinearMap.id ℝ H - P) r_dot, (ContinuousLinearMap.id ℝ H - P) x⟫_ℝ =
      ε⁻¹ * ⟪A ⟨x, hx⟩, (ContinuousLinearMap.id ℝ H - P) x⟫_ℝ +
        ⟪(ContinuousLinearMap.id ℝ H - P) res, (ContinuousLinearMap.id ℝ H - P) x⟫_ℝ := by
  rw [hr_pde, map_add, map_smul, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
  simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right,
    proj_symm hP_sa, proj_idem hP_idem, sub_self, sub_zero]
/-- Hilbert-space Pythagoras identity: `‖x‖² = ‖P x‖² + ‖(I - P) x‖²`. -/
theorem norm_sq_eq_proj_add_orthog [CompleteSpace H] {P : H →L[ℝ] H}
    (hP_idem : IsIdempotentElem P) (hP_sa : IsSelfAdjoint P) (x : H) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖(ContinuousLinearMap.id ℝ H - P) x‖ ^ 2 := by
  have hinner : ⟪P x, (ContinuousLinearMap.id ℝ H - P) x⟫_ℝ = 0 := by
    rw [proj_symm hP_sa]
    simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, proj_idem hP_idem, sub_self,
      inner_zero_right]
  have hpy := norm_add_sq_real (P x) ((ContinuousLinearMap.id ℝ H - P) x)
  rwa [show P x + (ContinuousLinearMap.id ℝ H - P) x = x by
    simp only [sub_apply, ContinuousLinearMap.id_apply]; abel, hinner, mul_zero, add_zero] at hpy
/-- Norm of an orthogonal projection: `‖P x‖ ≤ ‖x‖`. -/
theorem norm_proj_le_of_orthog [CompleteSpace H] {P : H →L[ℝ] H}
    (hP_idem : IsIdempotentElem P) (hP_sa : IsSelfAdjoint P) (x : H) : ‖P x‖ ≤ ‖x‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) <| by
    linarith [norm_sq_eq_proj_add_orthog hP_idem hP_sa x,
      sq_nonneg ‖(ContinuousLinearMap.id ℝ H - P) x‖]
/-- Derivative of `s ↦ ‖P (r s)‖²` via `HasDerivAt.inner`. -/
theorem hasDerivAt_norm_sq_proj (P : H →L[ℝ] H) {r : ℝ → H} {r_dot : H} {t : ℝ}
    (hr : HasDerivAt r r_dot t) :
    HasDerivAt (fun s ↦ ‖P (r s)‖ ^ 2) (2 * ⟪P r_dot, P (r t)⟫_ℝ) t := by
  have hP := P.hasFDerivAt.comp_hasDerivAt t hr
  simpa only [Function.comp_def, real_inner_self_eq_norm_sq, real_inner_comm (P (r t)) (P r_dot),
    ← two_mul] using hP.inner ℝ hP
/-- Derivative of `s ↦ ‖(I - P) (r s)‖²` via `HasDerivAt.inner`. -/
theorem hasDerivAt_norm_sq_orthogProj (P : H →L[ℝ] H) {r : ℝ → H} {r_dot : H} {t : ℝ}
    (hr : HasDerivAt r r_dot t) :
    HasDerivAt (fun s ↦ ‖(ContinuousLinearMap.id ℝ H - P) (r s)‖ ^ 2)
      (2 * ⟪(ContinuousLinearMap.id ℝ H - P) r_dot,
        (ContinuousLinearMap.id ℝ H - P) (r t)⟫_ℝ) t :=
  hasDerivAt_norm_sq_proj (ContinuousLinearMap.id ℝ H - P) hr
/-- From `A (P x) = 0` and `ker P` coercivity: `⟪A x, (I - P) x⟫_ℝ ≤ -lam₀ * ‖(I - P) x‖²`. -/
theorem inner_linearPMap_orthogProj_le_of_coercive {P : H →L[ℝ] H}
    (hP_idem : IsIdempotentElem P) {A : H →ₗ.[ℝ] H} {lam₀ : ℝ} {x : H} (hx : x ∈ A.domain)
    (hPx : P x ∈ A.domain) (hAP : A ⟨P x, hPx⟩ = 0)
    (hcoerc : ∀ g : A.domain, P (g : H) = 0 → ⟪A g, (g : H)⟫_ℝ ≤ -lam₀ * ‖(g : H)‖ ^ 2) :
    ⟪A ⟨x, hx⟩, (ContinuousLinearMap.id ℝ H - P) x⟫_ℝ ≤
      -lam₀ * ‖(ContinuousLinearMap.id ℝ H - P) x‖ ^ 2 := by
  let x_orth : A.domain := ⟨(ContinuousLinearMap.id ℝ H - P) x, A.domain.sub_mem hx hPx⟩
  have hAx : A x_orth = A ⟨x, hx⟩ := by
    rw [show x_orth = ⟨x, hx⟩ - ⟨P x, hPx⟩ from Subtype.ext rfl,
      LinearPMap.map_sub, hAP, sub_zero]
  simpa only [hAx] using hcoerc x_orth <| by
    change P (x - P x) = 0; rw [map_sub, proj_idem hP_idem, sub_self]
/-- Vanishing of `P w` from orthogonality `∀ y, ⟪w, P y⟫_ℝ = 0`. -/
theorem proj_apply_eq_zero_of_inner_proj_eq_zero [CompleteSpace H] {P : H →L[ℝ] H}
    (hP_idem : IsIdempotentElem P) (hP_sa : IsSelfAdjoint P) {w : H}
    (hw : ∀ y : H, ⟪w, P y⟫_ℝ = 0) : P w = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
  rw [← real_inner_self_eq_norm_sq, proj_symm hP_sa, proj_idem hP_idem]; exact hw w
/-- **Orthogonal PDE-to-energy inequality via Young's inequality** (`\eqref{eq:remainder-pde}`):
for `0 < lam₀` and `0 < ε ≤ ε₀`, `(lam₀ / (2 * ε))` absorbs
`‖(I - P)(res t)‖ * ‖(I - P)(r t)‖`. -/
theorem orthog_energy_ineq_of_remainder_pde [CompleteSpace H] {P : H →L[ℝ] H}
    (hP_idem : IsIdempotentElem P) (hP_sa : IsSelfAdjoint P) {L_op : ℝ → H →ₗ.[ℝ] H}
    {r r_dot res : ℝ → H} {lam₀ ε ε₀ c_a c_b t : ℝ} (hlam₀ : 0 < lam₀) (hε : 0 < ε)
    (hε_le : ε ≤ ε₀) (hr : HasDerivAt r (r_dot t) t) (hr_dom : r t ∈ (L_op t).domain)
    (hr_pde : r_dot t = ε⁻¹ • (L_op t) ⟨r t, hr_dom⟩ + res t)
    (hcoerc : ⟪(L_op t) ⟨r t, hr_dom⟩, (ContinuousLinearMap.id ℝ H - P) (r t)⟫_ℝ ≤
      -lam₀ * ‖(ContinuousLinearMap.id ℝ H - P) (r t)‖ ^ 2)
    (hres : ‖(ContinuousLinearMap.id ℝ H - P) (res t)‖ ≤ c_a * ‖r t‖ + c_b * ε ^ 2) :
    (1 / 2 : ℝ) * deriv (fun s ↦ ‖(ContinuousLinearMap.id ℝ H - P) (r s)‖ ^ 2) t +
        (lam₀ / (2 * ε)) * ‖(ContinuousLinearMap.id ℝ H - P) (r t)‖ ^ 2 ≤
      ((ε₀ / lam₀) * c_a ^ 2) * ‖r t‖ ^ 2 + ((ε₀ / lam₀) * c_b ^ 2) * ε ^ 4 := by
  let Q := ContinuousLinearMap.id ℝ H - P
  rw [(hasDerivAt_norm_sq_orthogProj P hr).deriv,
    show (1 / 2 : ℝ) * (2 * ⟪Q (r_dot t), Q (r t)⟫_ℝ) = ⟪Q (r_dot t), Q (r t)⟫_ℝ by ring,
    orthogProj_pde_inner_split hP_idem hP_sa hr_dom hr_pde]
  have hres_quad : (1 / (2 * (lam₀ / ε))) * (c_a * ‖r t‖ + c_b * ε ^ 2) ^ 2 ≤
      ((ε₀ / lam₀) * c_a ^ 2) * ‖r t‖ ^ 2 + ((ε₀ / lam₀) * c_b ^ 2) * ε ^ 4 :=
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c_a * ‖r t‖ - c_b * ε ^ 2)] :
        (c_a * ‖r t‖ + c_b * ε ^ 2) ^ 2 ≤ 2 * (c_a ^ 2 * ‖r t‖ ^ 2 + c_b ^ 2 * ε ^ 4))
      (by positivity)).trans <| (by field_simp [hlam₀.ne', hε.ne'] :
        (1 / (2 * (lam₀ / ε))) * (2 * (c_a ^ 2 * ‖r t‖ ^ 2 + c_b ^ 2 * ε ^ 4)) =
          (ε / lam₀) * (c_a ^ 2 * ‖r t‖ ^ 2 + c_b ^ 2 * ε ^ 4)).le.trans <|
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hε_le hlam₀.le)
        (by positivity)).trans_eq (by ring)
  linarith [(mul_le_mul_of_nonneg_left hcoerc (inv_nonneg.mpr hε.le)).trans_eq (by ring :
      ε⁻¹ * (-lam₀ * ‖Q (r t)‖ ^ 2) = -(lam₀ / ε) * ‖Q (r t)‖ ^ 2),
    (real_inner_le_norm (Q (res t)) (Q (r t))).trans
      ((mul_le_mul_of_nonneg_right hres (norm_nonneg _)).trans_eq (mul_comm _ _)),
    young_mul_le (div_pos hlam₀ hε) ‖Q (r t)‖ (c_a * ‖r t‖ + c_b * ε ^ 2),
    show lam₀ / ε / 2 = lam₀ / (2 * ε) by ring,
    show -(lam₀ / ε) * ‖Q (r t)‖ ^ 2 + (lam₀ / (2 * ε)) * ‖Q (r t)‖ ^ 2 =
      -((lam₀ / (2 * ε)) * ‖Q (r t)‖ ^ 2) by ring]
/-- Orthogonal PDE inequality under inner residual bound (`2 * c_orth * ε₀ ≤ lam₀`). -/
theorem orthog_energy_ineq_of_inner_residual [CompleteSpace H] {P : H →L[ℝ] H}
    (hP_idem : IsIdempotentElem P) (hP_sa : IsSelfAdjoint P) {L_op : ℝ → H →ₗ.[ℝ] H}
    {r r_dot res : ℝ → H} {lam₀ ε ε₀ c₁ c₂ c_orth t : ℝ} (hε : 0 < ε) (hε_le : ε ≤ ε₀)
    (h_abs : 2 * c_orth * ε₀ ≤ lam₀) (hc_orth : 0 ≤ c_orth)
    (hr : HasDerivAt r (r_dot t) t) (hr_dom : r t ∈ (L_op t).domain)
    (hr_pde : r_dot t = ε⁻¹ • (L_op t) ⟨r t, hr_dom⟩ + res t)
    (hcoerc : ⟪(L_op t) ⟨r t, hr_dom⟩, (ContinuousLinearMap.id ℝ H - P) (r t)⟫_ℝ ≤
      -lam₀ * ‖(ContinuousLinearMap.id ℝ H - P) (r t)‖ ^ 2)
    (hres : ⟪(ContinuousLinearMap.id ℝ H - P) (res t),
        (ContinuousLinearMap.id ℝ H - P) (r t)⟫_ℝ ≤
      c₁ * ‖r t‖ ^ 2 + c₂ * ε ^ 4 + c_orth * ‖(ContinuousLinearMap.id ℝ H - P) (r t)‖ ^ 2) :
    (1 / 2 : ℝ) * deriv (fun s ↦ ‖(ContinuousLinearMap.id ℝ H - P) (r s)‖ ^ 2) t +
        (lam₀ / (2 * ε)) * ‖(ContinuousLinearMap.id ℝ H - P) (r t)‖ ^ 2 ≤
      c₁ * ‖r t‖ ^ 2 + c₂ * ε ^ 4 := by
  let Q := ContinuousLinearMap.id ℝ H - P
  rw [(hasDerivAt_norm_sq_orthogProj P hr).deriv,
    show (1 / 2 : ℝ) * (2 * ⟪Q (r_dot t), Q (r t)⟫_ℝ) = ⟪Q (r_dot t), Q (r t)⟫_ℝ by ring,
    orthogProj_pde_inner_split hP_idem hP_sa hr_dom hr_pde]
  have hc_le : c_orth ≤ lam₀ / (2 * ε) := (le_div_iff₀ (by positivity)).mpr <|
    (by ring : c_orth * (2 * ε) = (2 * c_orth) * ε).le.trans
      ((mul_le_mul_of_nonneg_left hε_le (by positivity)).trans h_abs)
  linarith [(mul_le_mul_of_nonneg_left hcoerc (inv_nonneg.mpr hε.le)).trans_eq (by ring :
      ε⁻¹ * (-lam₀ * ‖Q (r t)‖ ^ 2) = -(lam₀ / ε) * ‖Q (r t)‖ ^ 2),
    mul_le_mul_of_nonneg_right hc_le (sq_nonneg ‖Q (r t)‖),
    show -(lam₀ / ε) * ‖Q (r t)‖ ^ 2 + (lam₀ / (2 * ε)) * ‖Q (r t)‖ ^ 2 =
      -((lam₀ / (2 * ε)) * ‖Q (r t)‖ ^ 2) by ring]
/-- Parallel energy inequality: `⟪L_op t r, P y⟫_ℝ = 0` cancels the `ε⁻¹` collision term. -/
theorem parallel_energy_ineq_of_remainder_pde [CompleteSpace H] {P : H →L[ℝ] H}
    (hP_idem : IsIdempotentElem P) (hP_sa : IsSelfAdjoint P) {L_op : ℝ → H →ₗ.[ℝ] H}
    {r r_dot res : ℝ → H} {ε c_p c_q t : ℝ} (hr : HasDerivAt r (r_dot t) t)
    (hr_dom : r t ∈ (L_op t).domain) (hr_pde : r_dot t = ε⁻¹ • (L_op t) ⟨r t, hr_dom⟩ + res t)
    (hcons : ∀ y : H, ⟪(L_op t) ⟨r t, hr_dom⟩, P y⟫_ℝ = 0)
    (hres : ‖P (res t)‖ ≤ c_p * ‖r t‖ + c_q * ε ^ 2) :
    (1 / 2 : ℝ) * deriv (fun s ↦ ‖P (r s)‖ ^ 2) t ≤
      (c_p + 1 / 2 : ℝ) * ‖r t‖ ^ 2 + (1 / 2 : ℝ) * c_q ^ 2 * ε ^ 4 := by
  rw [(hasDerivAt_norm_sq_proj P hr).deriv,
    show (1 / 2 : ℝ) * (2 * ⟪P (r_dot t), P (r t)⟫_ℝ) = ⟪P (r_dot t), P (r t)⟫_ℝ by ring,
    show P (r_dot t) = P (res t) by
      rw [hr_pde, map_add, map_smul, proj_apply_eq_zero_of_inner_proj_eq_zero hP_idem hP_sa hcons,
        smul_zero, zero_add]]
  linarith [(real_inner_le_norm (P (res t)) (P (r t))).trans
      ((mul_le_mul_of_nonneg_right hres (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (norm_proj_le_of_orthog hP_idem hP_sa (r t))
          ((norm_nonneg _).trans hres))), young_mul_le one_pos ‖r t‖ (c_q * ε ^ 2),
    show (c_p * ‖r t‖ + c_q * ε ^ 2) * ‖r t‖ = c_p * ‖r t‖ ^ 2 + ‖r t‖ * (c_q * ε ^ 2) by ring,
    show (1 / 2 : ℝ) * ‖r t‖ ^ 2 + (1 / (2 * 1)) * (c_q * ε ^ 2) ^ 2 =
      (1 / 2 : ℝ) * ‖r t‖ ^ 2 + (1 / 2 : ℝ) * c_q ^ 2 * ε ^ 4 by ring]
/-- Euler-compatibility commutator bound (`\label{lem:projection}` lines 549--550). -/
theorem parallel_euler_commutator_bound {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {dt_ρ : ℝ} {dt_u : EuclideanSpace ℝ (Fin d)} {dt_T : ℝ}
    {dρ du_d : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {C₁ C₂ C₃ δ : ℝ} (hδ : 0 ≤ δ) (hr_ρ : |eulerMassResidual ρ u dt_ρ dρ du| ≤ C₁ * δ)
    (hr_u : ‖eulerMomentumResidual R ρ u T dt_u dρ du_d du‖ ≤ C₂ * δ)
    (hr_T : |eulerTempResidual u T dt_T du_d du| ≤ C₃ * δ) :
    ‖remainderParallel (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du du_d)‖ ≤
      √(C₁ ^ 2 / ρ + C₂ ^ 2 / (ρ * R * T) + ((d : ℝ) / (2 * T ^ 2)) * ρ * C₃ ^ 2) * δ :=
  norm_collProj_streamingMaxwellianLp_le hd hR hρ hT hδ hr_ρ hr_u hr_T
end HilbertPDEEnergy

/-! ### 3. Grönwall Energy Closure and Conditional Chapman--Enskog Remainder Estimate -/
section GronwallClosure

private lemma continuousOn_intervalIntegrable_Icc {f : ℝ → ℝ} {a b T : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc 0 T) (hf : ContinuousOn f (Icc 0 T)) :
    IntervalIntegrable f volume a b := (by
  rw [uIcc_of_le hab]; exact (hf.mono hsub).integrableOn_Icc :
    IntegrableOn f (uIcc a b)).intervalIntegrable

/-- **Conditional ODE energy closure (`app:conditional-remainder`)** via
`TauCeti.le_mul_exp_of_le_add_mul_integral`: under the parallel/orthogonal energy differential
inequalities and `O(ε⁴)` initial energy on `[0, T]`, both `e_par t + e_perp t` and its square root
satisfy uniform `O(ε⁴)` and `O(ε²)` bounds. -/
theorem conditional_remainder_energy_closure {T lam₀ ε C₀ C₁ C₂ C₃ C₄ : ℝ}
    {e_par e_perp de_par de_perp : ℝ → ℝ} (hT : 0 ≤ T) (hlam₀ : 0 ≤ lam₀) (hε : 0 < ε)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ e_par t ∧ 0 ≤ e_perp t)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt e_par (de_par t) t ∧ HasDerivAt e_perp (de_perp t) t)
    (hcont_dpar : ContinuousOn de_par (Icc 0 T)) (hcont_dperp : ContinuousOn de_perp (Icc 0 T))
    (hineq_perp : ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * de_perp t + (lam₀ / ε) * e_perp t ≤ C₁ * (e_par t + e_perp t) + C₂ * ε ^ 4)
    (hineq_par : ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) * de_par t ≤ C₃ * (e_par t + e_perp t) + C₄ * ε ^ 4)
    (hinit : e_par 0 + e_perp 0 ≤ C₀ * ε ^ 4) : ∀ t ∈ Icc 0 T,
      e_par t + e_perp t ≤ (C₀ + 2 * (C₂ + C₄) * T) * Real.exp (2 * (C₁ + C₃) * T) * ε ^ 4 ∧
      √(e_par t + e_perp t) ≤
        √((C₀ + 2 * (C₂ + C₄) * T) * Real.exp (2 * (C₁ + C₃) * T)) * ε ^ 2 := by
  let E := fun s ↦ e_par s + e_perp s; let dE := fun s ↦ de_par s + de_perp s
  have hE_deriv : ∀ s ∈ Icc 0 T, HasDerivAt E (dE s) s :=
    fun s hs ↦ (hderiv s hs).1.add (hderiv s hs).2
  have hE_cont := HasDerivAt.continuousOn hE_deriv
  have hdE_cont : ContinuousOn dE (Icc 0 T) := hcont_dpar.add hcont_dperp
  have hint_bound : ∀ t ∈ Icc 0 T,
      E t ≤ (C₀ + 2 * (C₂ + C₄) * T) * ε ^ 4 + 2 * (C₁ + C₃) * ∫ s in 0..t, E s := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hdE_int := continuousOn_intervalIntegrable_Icc ht.1 hsub hdE_cont
    have hE_int := continuousOn_intervalIntegrable_Icc ht.1 hsub hE_cont
    have hmono := intervalIntegral.integral_mono_on ht.1 hdE_int
      ((hE_int.const_mul (2 * (C₁ + C₃))).add
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ 2 * (C₂ + C₄) * ε ^ 4) _ _ _))
      fun s hs ↦ by
        have hdiss := mul_nonneg (div_nonneg hlam₀ hε.le) (hnn s (hsub hs)).2
        linarith [hineq_perp s (hsub hs), hineq_par s (hsub hs)]
    rw [intervalIntegral.integral_add (hE_int.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hE_deriv s (hsub (by rwa [uIcc_of_le ht.1] at hs))) hdE_int] at hmono
    linarith [mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ 2 * (C₂ + C₄) * ε ^ 4),
      show E 0 ≤ C₀ * ε ^ 4 from hinit]
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hE_cont
    (by positivity : 0 ≤ 2 * (C₁ + C₃)) hint_bound
  have hC0' := nonneg_of_mul_nonneg_left
    ((add_nonneg (hnn 0 ⟨le_rfl, hT⟩).1 (hnn 0 ⟨le_rfl, hT⟩).2).trans hinit) (pow_pos hε 4)
  refine fun t ht ↦ ?_
  have hexp : Real.exp (2 * (C₁ + C₃) * (t - 0)) ≤ Real.exp (2 * (C₁ + C₃) * T) :=
    Real.exp_le_exp.mpr (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hbound : E t ≤ (C₀ + 2 * (C₂ + C₄) * T) * Real.exp (2 * (C₁ + C₃) * T) * ε ^ 4 :=
    (hgron t ht).trans <| (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
  refine ⟨hbound, (Real.sqrt_le_sqrt hbound).trans_eq ?_⟩
  rw [Real.sqrt_mul (by positivity), show ε ^ 4 = (ε ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg ε)]
/-- **Dissipation absorption sharpening and integrated orthogonal dissipation**: when `0 < lam₀`,
`0 ≤ C_par`, `0 ≤ C_orth`, `2 * C_orth * ε₀ ≤ lam₀`, and `0 < ε ≤ ε₀`, `(lam₀ / ε - C_orth)`
retains `(lam₀ / (2 * ε))`, removing `C_orth` from `(C_par + C₃)` and bounding
`(lam₀ / ε) * ∫ s in 0..T, e_perp s`. -/
theorem conditional_remainder_energy_closure_dissipation
    {T lam₀ ε ε₀ C₀ C_par C_orth C₂ C₃ C₄ : ℝ} {e_par e_perp de_par de_perp : ℝ → ℝ}
    (hT : 0 ≤ T) (hlam₀ : 0 < lam₀) (hε : 0 < ε) (hε_le : ε ≤ ε₀)
    (h_abs : 2 * C_orth * ε₀ ≤ lam₀) (hC_par : 0 ≤ C_par) (hC_orth : 0 ≤ C_orth)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ e_par t ∧ 0 ≤ e_perp t)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt e_par (de_par t) t ∧ HasDerivAt e_perp (de_perp t) t)
    (hcont_dpar : ContinuousOn de_par (Icc 0 T)) (hcont_dperp : ContinuousOn de_perp (Icc 0 T))
    (hineq_perp : ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) * de_perp t + (lam₀ / ε) * e_perp t ≤
      C_par * e_par t + C_orth * e_perp t + C₂ * ε ^ 4)
    (hineq_par : ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) * de_par t ≤ C₃ * (e_par t + e_perp t) + C₄ * ε ^ 4)
    (hinit : e_par 0 + e_perp 0 ≤ C₀ * ε ^ 4) : (∀ t ∈ Icc 0 T,
      e_par t + e_perp t ≤ (C₀ + 2 * (C₂ + C₄) * T) * Real.exp (2 * (C_par + C₃) * T) * ε ^ 4 ∧
      √(e_par t + e_perp t) ≤
        √((C₀ + 2 * (C₂ + C₄) * T) * Real.exp (2 * (C_par + C₃) * T)) * ε ^ 2) ∧
    (lam₀ / ε) * ∫ s in 0..T, e_perp s ≤ (C₀ + 2 * (C₂ + C₄) * T) *
      (1 + 2 * (C_par + C₃) * T * Real.exp (2 * (C_par + C₃) * T)) * ε ^ 4 := by
  have hc_le : C_orth ≤ lam₀ / (2 * ε) := (le_div_iff₀ (by positivity)).mpr <|
    (by ring : C_orth * (2 * ε) = (2 * C_orth) * ε).le.trans
      ((mul_le_mul_of_nonneg_left hε_le (by positivity)).trans h_abs)
  have hineq_perp' : ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) * de_perp t + ((lam₀ / 2) / ε) * e_perp t ≤
      C_par * (e_par t + e_perp t) + C₂ * ε ^ 4 := fun t ht ↦ by
    linarith [hineq_perp t ht, mul_le_mul_of_nonneg_right hc_le (hnn t ht).2,
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hnn t ht).2 :
        e_par t ≤ e_par t + e_perp t) hC_par,
      show (lam₀ / 2) / ε * e_perp t = lam₀ / ε * e_perp t - lam₀ / (2 * ε) * e_perp t by ring]
  have hclosure := conditional_remainder_energy_closure hT (by positivity : 0 ≤ lam₀ / 2) hε
    hC_par hC₂ hC₃ hC₄ hnn hderiv hcont_dpar hcont_dperp hineq_perp' hineq_par hinit
  refine ⟨hclosure, ?_⟩
  let E := fun s ↦ e_par s + e_perp s; let dE := fun s ↦ de_par s + de_perp s
  have hE_deriv : ∀ s ∈ Icc 0 T, HasDerivAt E (dE s) s :=
    fun s hs ↦ (hderiv s hs).1.add (hderiv s hs).2
  have hdE_cont : ContinuousOn dE (Icc 0 T) := hcont_dpar.add hcont_dperp
  have hdE_int := continuousOn_intervalIntegrable_Icc hT Subset.rfl hdE_cont
  have hE_int := continuousOn_intervalIntegrable_Icc hT Subset.rfl
    (HasDerivAt.continuousOn hE_deriv)
  have hep_int := continuousOn_intervalIntegrable_Icc hT Subset.rfl
    (HasDerivAt.continuousOn fun s hs ↦ (hderiv s hs).2)
  have h1 : IntervalIntegrable (fun s ↦ (C_par + C₃) * E s + (C₂ + C₄) * ε ^ 4) volume 0 T :=
    (hE_int.const_mul _).add intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hT (hep_int.const_mul (lam₀ / (2 * ε)))
    (h1.sub (hdE_int.const_mul (1 / 2 : ℝ))) fun s hs ↦ by
      linarith [hineq_perp' s hs, hineq_par s hs,
        show (lam₀ / 2) / ε * e_perp s = (lam₀ / (2 * ε)) * e_perp s by ring]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub h1 (hdE_int.const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_add (hE_int.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hE_deriv s (by rwa [uIcc_of_le hT] at hs)) hdE_int] at hmono
  have hE_int_le : ∫ s in 0..T, E s ≤
      T * ((C₀ + 2 * (C₂ + C₄) * T) * Real.exp (2 * (C_par + C₃) * T) * ε ^ 4) := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_on hT hE_int intervalIntegrable_const
        fun s hs ↦ (hclosure s hs).1
  linarith [add_nonneg (hnn T ⟨hT, le_rfl⟩).1 (hnn T ⟨hT, le_rfl⟩).2, show E 0 ≤ C₀ * ε ^ 4 from
    hinit, mul_le_mul_of_nonneg_left hE_int_le (by positivity : 0 ≤ 2 * (C_par + C₃)),
    show (lam₀ / ε) * ∫ s in 0..T, e_perp s = 2 * ((lam₀ / (2 * ε)) * ∫ s in 0..T, e_perp s) by
      ring,
    show (C₀ + 2 * (C₂ + C₄) * T) * (1 + 2 * (C_par + C₃) * T *
        Real.exp (2 * (C_par + C₃) * T)) * ε ^ 4 = C₀ * ε ^ 4 + 2 * T * ((C₂ + C₄) * ε ^ 4) +
      2 * (C_par + C₃) * (T * ((C₀ + 2 * (C₂ + C₄) * T) * Real.exp (2 * (C_par + C₃) * T) *
        ε ^ 4)) by ring]
/-- **Full Hilbert-space remainder PDE-to-Grönwall closure**: derives energy differential
inequalities directly from `r_dot t = ε⁻¹ • (L_op t) (r t) + res t`, spectral-gap coercivity,
conservation on `P`, and `O(ε²)` residual/initial estimates. -/
theorem hilbert_remainder_pde_closure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H}
    (hP_idem : IsIdempotentElem P) (hP_sa : IsSelfAdjoint P) {L_op : ℝ → H →ₗ.[ℝ] H}
    {r r_dot res : ℝ → H} {T_end lam₀ ε ε₀ c₀ c_a c_b c_p c_q : ℝ}
    (hTend : 0 ≤ T_end) (hlam₀ : 0 < lam₀) (hε : 0 < ε) (hε_le : ε ≤ ε₀) (hc_p : 0 ≤ c_p)
    (hr_deriv : ∀ t ∈ Icc 0 T_end, HasDerivAt r (r_dot t) t)
    (hr_dot_cont : ContinuousOn r_dot (Icc 0 T_end))
    (hr_dom : ∀ t ∈ Icc 0 T_end, r t ∈ (L_op t).domain)
    (hr_pde : ∀ t (ht : t ∈ Icc 0 T_end), r_dot t = ε⁻¹ • (L_op t) ⟨r t, hr_dom t ht⟩ + res t)
    (hcoerc : ∀ t (ht : t ∈ Icc 0 T_end),
      ⟪(L_op t) ⟨r t, hr_dom t ht⟩, (ContinuousLinearMap.id ℝ H - P) (r t)⟫_ℝ ≤
        -lam₀ * ‖(ContinuousLinearMap.id ℝ H - P) (r t)‖ ^ 2)
    (hcons : ∀ t (ht : t ∈ Icc 0 T_end), ∀ y : H, ⟪(L_op t) ⟨r t, hr_dom t ht⟩, P y⟫_ℝ = 0)
    (hres_orth : ∀ t ∈ Icc 0 T_end,
      ‖(ContinuousLinearMap.id ℝ H - P) (res t)‖ ≤ c_a * ‖r t‖ + c_b * ε ^ 2)
    (hres_par : ∀ t ∈ Icc 0 T_end, ‖P (res t)‖ ≤ c_p * ‖r t‖ + c_q * ε ^ 2)
    (hinit : ‖r 0‖ ≤ c₀ * ε ^ 2) : ∀ t ∈ Icc 0 T_end,
      ‖r t‖ ≤ √((c₀ ^ 2 + 2 * ((ε₀ / lam₀) * c_b ^ 2 + (1 / 2 : ℝ) * c_q ^ 2) * T_end) *
        Real.exp (2 * ((ε₀ / lam₀) * c_a ^ 2 + (c_p + 1 / 2)) * T_end)) * ε ^ 2 := by
  let Q := ContinuousLinearMap.id ℝ H - P
  have hr_cont := HasDerivAt.continuousOn hr_deriv
  have hE_eq (s : ℝ) : ‖P (r s)‖ ^ 2 + ‖Q (r s)‖ ^ 2 = ‖r s‖ ^ 2 :=
    (norm_sq_eq_proj_add_orthog hP_idem hP_sa (r s)).symm
  have hε₀ : 0 < ε₀ := hε.trans_le hε_le
  have hclosure := conditional_remainder_energy_closure (C₀ := c₀ ^ 2) hTend
    (by positivity : 0 ≤ lam₀ / 2) hε (by positivity : 0 ≤ (ε₀ / lam₀) * c_a ^ 2)
    (by positivity : 0 ≤ (ε₀ / lam₀) * c_b ^ 2) (by positivity : 0 ≤ c_p + 1 / 2)
    (by positivity : 0 ≤ (1 / 2 : ℝ) * c_q ^ 2) (fun _ _ ↦ ⟨sq_nonneg _, sq_nonneg _⟩)
    (fun s hs ↦ ⟨hasDerivAt_norm_sq_proj P (hr_deriv s hs),
      hasDerivAt_norm_sq_orthogProj P (hr_deriv s hs)⟩)
    (continuousOn_const.mul ((P.continuous.comp_continuousOn hr_dot_cont).inner
      (P.continuous.comp_continuousOn hr_cont)))
    (continuousOn_const.mul ((Q.continuous.comp_continuousOn hr_dot_cont).inner
      (Q.continuous.comp_continuousOn hr_cont))) (fun s hs ↦ by
      have ho := orthog_energy_ineq_of_remainder_pde hP_idem hP_sa hlam₀ hε hε_le
        (hr_deriv s hs) (hr_dom s hs) (hr_pde s hs) (hcoerc s hs) (hres_orth s hs)
      rwa [(hasDerivAt_norm_sq_orthogProj P (hr_deriv s hs)).deriv,
        show lam₀ / (2 * ε) = (lam₀ / 2) / ε by ring, ← hE_eq s] at ho) (fun s hs ↦ by
      have hp := parallel_energy_ineq_of_remainder_pde hP_idem hP_sa (hr_deriv s hs)
        (hr_dom s hs) (hr_pde s hs) (hcons s hs) (hres_par s hs)
      rwa [(hasDerivAt_norm_sq_proj P (hr_deriv s hs)).deriv, ← hE_eq s] at hp)
    (by rw [hE_eq 0]; exact (pow_le_pow_left₀ (norm_nonneg _) hinit 2).trans_eq (by ring))
  intro t ht; have hb := (hclosure t ht).2; rwa [hE_eq t, Real.sqrt_sq (norm_nonneg (r t))] at hb
/-- **Conditional Chapman--Enskog remainder estimate** in spatial-velocity $L^2_x(\Omega, \mu;
L^2_v(M(x,\cdot)^{-1}))$:
uniformly for `0 < ε ≤ ε₀`, `√(∫ x, ‖R_eps t x‖² ∂μ) ≤ C_T * ε²` with `C_T` independent of `ε`
and of `C_orth`, alongside an explicit `O(ε⁴)` integrated orthogonal dissipation bound. -/
theorem conditional_chapman_enskog_remainder_estimate
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R ρ : Ω → ℝ}
    {u : Ω → EuclideanSpace ℝ (Fin d)} {T : Ω → ℝ} {T_end lam₀ ε₀ C₀ C_par C_orth C₂ C₃ C₄ : ℝ}
    (hTend : 0 ≤ T_end) (hlam₀ : 0 < lam₀) (h_abs : 2 * C_orth * ε₀ ≤ lam₀)
    (hC_par : 0 ≤ C_par) (hC_orth : 0 ≤ C_orth) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) :
    ∀ {ε : ℝ} (R_eps : ℝ → (x : Ω) → WeightedVelL2 (R x) (ρ x) (u x) (T x))
      (de_par de_perp : ℝ → ℝ), 0 < ε → ε ≤ ε₀ →
      (∀ t ∈ Icc 0 T_end, Integrable (fun x ↦ ‖remainderParallel (R_eps t x)‖ ^ 2) μ ∧
        Integrable (fun x ↦ ‖remainderOrthog (R_eps t x)‖ ^ 2) μ) → (∀ t ∈ Icc 0 T_end,
        HasDerivAt (fun s ↦ ∫ x, ‖remainderParallel (R_eps s x)‖ ^ 2 ∂μ) (de_par t) t ∧
        HasDerivAt (fun s ↦ ∫ x, ‖remainderOrthog (R_eps s x)‖ ^ 2 ∂μ) (de_perp t) t) →
      ContinuousOn de_par (Icc 0 T_end) → ContinuousOn de_perp (Icc 0 T_end) →
      (∀ t ∈ Icc 0 T_end,
        (1 / 2 : ℝ) * de_perp t + (lam₀ / ε) * (∫ x, ‖remainderOrthog (R_eps t x)‖ ^ 2 ∂μ) ≤
          C_par * (∫ x, ‖remainderParallel (R_eps t x)‖ ^ 2 ∂μ) +
            C_orth * (∫ x, ‖remainderOrthog (R_eps t x)‖ ^ 2 ∂μ) + C₂ * ε ^ 4) →
      (∀ t ∈ Icc 0 T_end, (1 / 2 : ℝ) * de_par t ≤ C₃ * (∫ x, ‖R_eps t x‖ ^ 2 ∂μ) + C₄ * ε ^ 4) →
      (∫ x, ‖R_eps 0 x‖ ^ 2 ∂μ ≤ C₀ * ε ^ 4) → (∀ t ∈ Icc 0 T_end, √(∫ x, ‖R_eps t x‖ ^ 2 ∂μ) ≤
        √((C₀ + 2 * (C₂ + C₄) * T_end) * Real.exp (2 * (C_par + C₃) * T_end)) * ε ^ 2) ∧
      ((lam₀ / ε) * ∫ s in 0..T_end, (∫ x, ‖remainderOrthog (R_eps s x)‖ ^ 2 ∂μ) ≤
        (C₀ + 2 * (C₂ + C₄) * T_end) *
          (1 + 2 * (C_par + C₃) * T_end * Real.exp (2 * (C_par + C₃) * T_end)) * ε ^ 4) := by
  intro ε R_eps de_par de_perp hε hε_le hint hderiv hcont_dpar hcont_dperp hineq_perp
    hineq_par hinit
  have hsplit (t) (ht : t ∈ Icc 0 T_end) :=
    integral_norm_sq_eq_remainderParallel_add_remainderOrthog (hint t ht).1 (hint t ht).2
  have hcl := conditional_remainder_energy_closure_dissipation hTend hlam₀ hε hε_le h_abs hC_par
    hC_orth hC₂ hC₃ hC₄ (fun _ _ ↦ ⟨integral_nonneg fun _ ↦ sq_nonneg _,
      integral_nonneg fun _ ↦ sq_nonneg _⟩) hderiv hcont_dpar hcont_dperp hineq_perp
    (fun t ht ↦ by simpa only [← hsplit t ht] using hineq_par t ht)
    (by simpa only [← hsplit 0 ⟨le_rfl, hTend⟩] using hinit)
  exact ⟨fun t ht ↦ by simpa only [← hsplit t ht] using (hcl.1 t ht).2, hcl.2⟩
/-- Chapman--Enskog ansatz bound (`\eqref{eq:ansatz}`) for `f_eps = f0 + ε • f1 + R_eps`. -/
theorem conditional_chapman_enskog_ansatz_remainder_estimate
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R ρ : Ω → ℝ}
    {u : Ω → EuclideanSpace ℝ (Fin d)} {T : Ω → ℝ} {T_end lam₀ ε₀ C₀ C_par C_orth C₂ C₃ C₄ : ℝ}
    (hTend : 0 ≤ T_end) (hlam₀ : 0 < lam₀) (h_abs : 2 * C_orth * ε₀ ≤ lam₀)
    (hC_par : 0 ≤ C_par) (hC_orth : 0 ≤ C_orth) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    {ε : ℝ} (f_eps f0 f1 R_eps : ℝ → (x : Ω) → WeightedVelL2 (R x) (ρ x) (u x) (T x))
    (de_par de_perp : ℝ → ℝ) (hε : 0 < ε) (hε_le : ε ≤ ε₀)
    (hansatz : ∀ t ∈ Icc 0 T_end, ∀ x, f_eps t x = f0 t x + ε • f1 t x + R_eps t x)
    (hint : ∀ t ∈ Icc 0 T_end, Integrable (fun x ↦ ‖remainderParallel (R_eps t x)‖ ^ 2) μ ∧
      Integrable (fun x ↦ ‖remainderOrthog (R_eps t x)‖ ^ 2) μ) (hderiv : ∀ t ∈ Icc 0 T_end,
      HasDerivAt (fun s ↦ ∫ x, ‖remainderParallel (R_eps s x)‖ ^ 2 ∂μ) (de_par t) t ∧
      HasDerivAt (fun s ↦ ∫ x, ‖remainderOrthog (R_eps s x)‖ ^ 2 ∂μ) (de_perp t) t)
    (hcont_dpar : ContinuousOn de_par (Icc 0 T_end))
    (hcont_dperp : ContinuousOn de_perp (Icc 0 T_end)) (hineq_perp : ∀ t ∈ Icc 0 T_end,
      (1 / 2 : ℝ) * de_perp t + (lam₀ / ε) * (∫ x, ‖remainderOrthog (R_eps t x)‖ ^ 2 ∂μ) ≤
        C_par * (∫ x, ‖remainderParallel (R_eps t x)‖ ^ 2 ∂μ) +
          C_orth * (∫ x, ‖remainderOrthog (R_eps t x)‖ ^ 2 ∂μ) + C₂ * ε ^ 4)
    (hineq_par : ∀ t ∈ Icc 0 T_end,
      (1 / 2 : ℝ) * de_par t ≤ C₃ * (∫ x, ‖R_eps t x‖ ^ 2 ∂μ) + C₄ * ε ^ 4)
    (hinit : ∫ x, ‖R_eps 0 x‖ ^ 2 ∂μ ≤ C₀ * ε ^ 4) : ∀ t ∈ Icc 0 T_end,
      √(∫ x, ‖f_eps t x - (f0 t x + ε • f1 t x)‖ ^ 2 ∂μ) ≤
        √((C₀ + 2 * (C₂ + C₄) * T_end) * Real.exp (2 * (C_par + C₃) * T_end)) * ε ^ 2 := by
  have hmain := (conditional_chapman_enskog_remainder_estimate hTend hlam₀ h_abs hC_par hC_orth
    hC₂ hC₃ hC₄ R_eps de_par de_perp hε hε_le hint hderiv hcont_dpar hcont_dperp
    hineq_perp hineq_par hinit).1
  intro t ht; simp_rw [hansatz t ht, add_sub_cancel_left]; exact hmain t ht
end GronwallClosure

/-! ### 4. Joint Non-Vacuity Trajectory Witness -/
section NonVacuityWitness

private lemma exists_witness_collision_op {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ∃ (L_op : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T),
      IsSelfAdjoint L_op ∧ IsCollisionInvariantNullOn R ρ u T L_op ∧
      IsSpectralGapCoercive R ρ u T L_op 1 ∧ (∀ g : WeightedVelL2 R ρ u T, g ∈ L_op.domain) ∧
      (∀ g (hg : g ∈ L_op.domain), L_op ⟨g, hg⟩ = -remainderOrthog g) := by
  let B := -(ContinuousLinearMap.id ℝ (WeightedVelL2 R ρ u T) - collProj R ρ u T)
  let L_op := B.toLinearMap.toPMap ⊤
  have hB_sa : IsSelfAdjoint B := ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    fun _ _ ↦ rfl : IsSelfAdjoint (ContinuousLinearMap.id ℝ _)).sub
    (isSelfAdjoint_collProj R ρ u T)).neg
  exact ⟨L_op, LinearPMap.isSelfAdjoint_def.mpr <| by
      simpa only [L_op, ContinuousLinearMap.isSelfAdjoint_iff'.mp hB_sa] using
        B.toPMap_adjoint_eq_adjoint_toPMap_of_dense (p := ⊤) dense_univ,
    (isCollisionInvariantNullOn_iff R ρ u T L_op).mpr fun φ hφ ↦ L_op.mem_ker_iff.mpr
      ⟨⟨φ, Submodule.mem_top⟩, rfl, by
        change -(φ - collProj R ρ u T φ) = 0
        rw [(collProj_eq_self_iff hR hρ hT).mpr hφ, sub_self, neg_zero]⟩,
    (isSpectralGapCoercive_iff R ρ u T L_op 1).mpr ⟨one_pos, fun g hg ↦ by
      rw [show L_op g = -g.1 by
        change -(g.1 - collProj R ρ u T g.1) = -g.1
        rw [(collProj_eq_zero_iff R ρ u T).mpr hg, sub_zero], neg_neg, one_mul,
        real_inner_self_eq_norm_sq]⟩,
    fun _ ↦ Submodule.mem_top, fun _ _ ↦ rfl⟩
/-- **Joint non-vacuity witness** on `WeightedVelL2 R ρ u T` (`1 ≤ d`, `R, ρ, T, ε₀ > 0`,
`0 ≤ T_end`): constructs `L_op = -(I - Π)` and `r ε t = (ε² eᵗ) m + (ε² e^{-t/ε} + ε³) w` solving
`r_dot ε t = ε⁻¹ • L_op (r ε t) + res ε t`, checking `orthog_energy_ineq_of_remainder_pde` and
`conditional_chapman_enskog_remainder_estimate` jointly with `C_T` independent of `ε`. -/
theorem exists_remainder_trajectory_witness {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T T_end ε₀ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (hTend : 0 ≤ T_end) (hε₀ : 0 < ε₀) :
    ∃ (L_op : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T)
      (_hSA : IsSelfAdjoint L_op) (_hNull : IsCollisionInvariantNullOn R ρ u T L_op)
      (_hGap : IsSpectralGapCoercive R ρ u T L_op 1)
      (r r_dot res : ℝ → ℝ → WeightedVelL2 R ρ u T)
      (C_T c_a c_b c_p c_q C₀ C_par C_orth C₂ C₃ C₄ : ℝ),
      0 ≤ C_T ∧ 0 ≤ c_p ∧ 0 ≤ C_par ∧ 0 ≤ C_orth ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
      2 * C_orth * ε₀ ≤ 1 / 2 ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        (∀ t ∈ Icc 0 T_end, r ε t ≠ 0 ∧ remainderOrthog (r ε t) ≠ 0 ∧
          HasDerivAt (r ε) (r_dot ε t) t ∧
          (∃ hr_dom : r ε t ∈ L_op.domain, r_dot ε t = ε⁻¹ • L_op ⟨r ε t, hr_dom⟩ + res ε t ∧
            ⟪L_op ⟨r ε t, hr_dom⟩, remainderOrthog (r ε t)⟫_ℝ ≤
              -1 * ‖remainderOrthog (r ε t)‖ ^ 2 ∧
            ∀ y : WeightedVelL2 R ρ u T, ⟪L_op ⟨r ε t, hr_dom⟩, collProj R ρ u T y⟫_ℝ = 0) ∧
          ‖remainderOrthog (res ε t)‖ ≤ c_a * ‖r ε t‖ + c_b * ε ^ 2 ∧
          ‖collProj R ρ u T (res ε t)‖ ≤ c_p * ‖r ε t‖ + c_q * ε ^ 2) ∧
        let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
        let R_eps : ℝ → ℝ → WeightedVelL2 R ρ u T := fun t _ ↦ r ε t
        let de_par : ℝ → ℝ :=
          fun t ↦ 2 * ⟪collProj R ρ u T (r_dot ε t), collProj R ρ u T (r ε t)⟫_ℝ
        let de_perp : ℝ → ℝ :=
          fun t ↦ 2 * ⟪remainderOrthog (r_dot ε t), remainderOrthog (r ε t)⟫_ℝ
        (∀ t ∈ Icc 0 T_end, Integrable (fun x ↦ ‖remainderParallel (R_eps t x)‖ ^ 2) μ ∧
          Integrable (fun x ↦ ‖remainderOrthog (R_eps t x)‖ ^ 2) μ) ∧ (∀ t ∈ Icc 0 T_end,
          HasDerivAt (fun s ↦ ∫ x, ‖remainderParallel (R_eps s x)‖ ^ 2 ∂μ) (de_par t) t ∧
          HasDerivAt (fun s ↦ ∫ x, ‖remainderOrthog (R_eps s x)‖ ^ 2 ∂μ) (de_perp t) t) ∧
        ContinuousOn de_par (Icc 0 T_end) ∧ ContinuousOn de_perp (Icc 0 T_end) ∧
        (∀ t ∈ Icc 0 T_end, (1 / 2 : ℝ) * de_perp t + ((1 / 2 : ℝ) / ε) *
            (∫ x, ‖remainderOrthog (R_eps t x)‖ ^ 2 ∂μ) ≤
          C_par * (∫ x, ‖remainderParallel (R_eps t x)‖ ^ 2 ∂μ) +
            C_orth * (∫ x, ‖remainderOrthog (R_eps t x)‖ ^ 2 ∂μ) + C₂ * ε ^ 4) ∧
        (∀ t ∈ Icc 0 T_end,
          (1 / 2 : ℝ) * de_par t ≤ C₃ * (∫ x, ‖R_eps t x‖ ^ 2 ∂μ) + C₄ * ε ^ 4) ∧
        (∫ x, ‖R_eps 0 x‖ ^ 2 ∂μ ≤ C₀ * ε ^ 4) ∧
        (∀ t ∈ Icc 0 T_end, √(∫ x, ‖R_eps t x‖ ^ 2 ∂μ) ≤ C_T * ε ^ 2) := by
  obtain ⟨L_op, hSA, hNull, hGap, hdom, hL_eval⟩ := exists_witness_collision_op hR hρ hT
  obtain ⟨m, hm_proj⟩ : ∃ m : WeightedVelL2 R ρ u T, collProj R ρ u T m = m :=
    ⟨maxwellianLp R ρ u T hR hρ hT, (collProj_eq_self_iff hR hρ hT).mpr
      (maxwellianLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT)⟩
  obtain ⟨w, hw_ne, hw_orth⟩ :=
    exists_nonzero_mem_collisionInvariantSubspace_orthogonal hd hR hρ hT
  have hw_proj : collProj R ρ u T w = 0 := (collProj_eq_zero_iff R ρ u T).mpr hw_orth
  let r : ℝ → ℝ → WeightedVelL2 R ρ u T := fun ε t ↦
    (ε ^ 2 * Real.exp t) • m + (ε ^ 2 * Real.exp (-t / ε) + ε ^ 3) • w
  let r_dot : ℝ → ℝ → WeightedVelL2 R ρ u T := fun ε t ↦
    (ε ^ 2 * Real.exp t) • m + (-ε * Real.exp (-t / ε)) • w
  let res : ℝ → ℝ → WeightedVelL2 R ρ u T := fun ε t ↦ (ε ^ 2 * Real.exp t) • m + ε ^ 2 • w
  let C₀ := ‖m‖ ^ 2 + (1 + ε₀) ^ 2 * ‖w‖ ^ 2; let c_b := ‖w‖; let c_q := Real.exp T_end * ‖m‖
  let C₂ := ε₀ * c_b ^ 2; let C₃ : ℝ := 1 / 2; let C₄ := (1 / 2 : ℝ) * c_q ^ 2
  let C_T := √((C₀ + 2 * (C₂ + C₄) * T_end) * Real.exp (2 * (0 + C₃) * T_end))
  refine ⟨L_op, hSA, hNull, hGap, r, r_dot, res, C_T, 0, c_b, 0, c_q, C₀, 0, 0, C₂, C₃, C₄,
    Real.sqrt_nonneg _, le_rfl, le_rfl, le_rfl, by positivity, by norm_num, by positivity,
    by norm_num, fun {ε} hε hε_le ↦ ?_⟩
  have hr_par (t : ℝ) : collProj R ρ u T (r ε t) = (ε ^ 2 * Real.exp t) • m := by
    simp only [r, map_add, map_smul, hm_proj, hw_proj, smul_zero, add_zero]
  have hr_orth (t : ℝ) : remainderOrthog (r ε t) = (ε ^ 2 * Real.exp (-t / ε) + ε ^ 3) • w := by
    rw [remainderOrthog_def, hr_par t]; dsimp only [r]; abel
  have h_deriv (t : ℝ) : HasDerivAt (r ε) (r_dot ε t) t := by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-s / ε)) (Real.exp (-t / ε) * (-ε⁻¹)) t := by
      simpa only [show ∀ s : ℝ, -s / ε = (-ε⁻¹) * s from fun s ↦ by ring, id_eq, smul_eq_mul,
        mul_one] using ((hasDerivAt_id t).const_mul (-ε⁻¹)).exp
    have hc : HasDerivAt (fun s ↦ ε ^ 2 * Real.exp (-s / ε) + ε ^ 3)
        (-ε * Real.exp (-t / ε)) t := by
      convert (hexp.const_mul (ε ^ 2)).add_const (ε ^ 3) using 1; field_simp [hε.ne']
    exact (((hasDerivAt_exp t).const_mul (ε ^ 2)).smul_const m).add (hc.smul_const w)
  have h_pde (t : ℝ) : r_dot ε t = ε⁻¹ • L_op ⟨r ε t, hdom (r ε t)⟩ + res ε t := by
    rw [hL_eval _ (hdom (r ε t)), hr_orth t, smul_neg, smul_smul, ← neg_smul,
      show -(ε⁻¹ * (ε ^ 2 * Real.exp (-t / ε) + ε ^ 3)) =
        -ε * Real.exp (-t / ε) - ε ^ 2 by field_simp [hε.ne']; ring]
    dsimp only [r_dot, res]; rw [add_left_comm ((-ε * Real.exp (-t / ε) - ε ^ 2) • w), ← add_smul]
    congr 2; ring
  have h_coerc (t : ℝ) : ⟪L_op ⟨r ε t, hdom (r ε t)⟩, remainderOrthog (r ε t)⟫_ℝ ≤
      -1 * ‖remainderOrthog (r ε t)‖ ^ 2 := by
    simpa only [neg_one_mul] using inner_apply_remainderOrthog_le hNull hGap ⟨r ε t, hdom (r ε t)⟩
  have h_cons (t : ℝ) (y : WeightedVelL2 R ρ u T) :
      ⟪L_op ⟨r ε t, hdom (r ε t)⟩, collProj R ρ u T y⟫_ℝ = 0 :=
    inner_apply_eq_zero_of_mem_collisionInvariantSubspace (isFormalAdjoint_of_isSelfAdjoint hSA)
      hNull ⟨r ε t, hdom (r ε t)⟩ (remainderParallel_mem_collisionInvariantSubspace y)
  have h_res_orth (t : ℝ) : ‖remainderOrthog (res ε t)‖ ≤ 0 * ‖r ε t‖ + c_b * ε ^ 2 := by
    rw [show remainderOrthog (res ε t) = ε ^ 2 • w by
        rw [remainderOrthog_def]; dsimp only [res]
        simp only [map_add, map_smul, hm_proj, hw_proj, smul_zero, add_zero]; abel,
      norm_smul, Real.norm_of_nonneg (sq_nonneg ε), zero_mul, zero_add, mul_comm]
  have h_res_par (t : ℝ) (ht : t ∈ Icc 0 T_end) :
      ‖collProj R ρ u T (res ε t)‖ ≤ 0 * ‖r ε t‖ + c_q * ε ^ 2 := by
    rw [show collProj R ρ u T (res ε t) = (ε ^ 2 * Real.exp t) • m by
        dsimp only [res]; simp only [map_add, map_smul, hm_proj, hw_proj, smul_zero, add_zero],
      norm_smul, Real.norm_of_nonneg (by positivity), zero_mul, zero_add]
    exact (by ring : ε ^ 2 * Real.exp t * ‖m‖ = (Real.exp t * ‖m‖) * ε ^ 2).le.trans <| by
      dsimp only [c_q]; gcongr; exact ht.2
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have horth_ne : remainderOrthog (r ε t) ≠ 0 := by
      rw [hr_orth t]; exact smul_ne_zero (by positivity) hw_ne
    exact ⟨fun hr0 ↦ horth_ne (by rw [remainderOrthog_def, hr0, map_zero, sub_zero]), horth_ne,
      h_deriv t, ⟨hdom (r ε t), h_pde t, h_coerc t, h_cons t⟩, h_res_orth t, h_res_par t ht⟩
  dsimp only
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hint_const (c : ℝ) : ∫ _ : ℝ, c ∂μ = c := by rw [integral_const, Measure.real_def,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_smul]
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_lt_top⟩
  have hint : ∀ t ∈ Icc 0 T_end, Integrable (fun _ : ℝ ↦ ‖remainderParallel (r ε t)‖ ^ 2) μ ∧
      Integrable (fun _ : ℝ ↦ ‖remainderOrthog (r ε t)‖ ^ 2) μ :=
    fun _ _ ↦ ⟨integrable_const _, integrable_const _⟩
  have hderiv_sp : ∀ t ∈ Icc 0 T_end, HasDerivAt
      (fun s ↦ ∫ _ : ℝ, ‖remainderParallel (r ε s)‖ ^ 2 ∂μ)
      (2 * ⟪collProj R ρ u T (r_dot ε t), collProj R ρ u T (r ε t)⟫_ℝ) t ∧ HasDerivAt
      (fun s ↦ ∫ _ : ℝ, ‖remainderOrthog (r ε s)‖ ^ 2 ∂μ)
      (2 * ⟪remainderOrthog (r_dot ε t), remainderOrthog (r ε t)⟫_ℝ) t := fun t _ ↦ by
    simp_rw [hint_const, remainderParallel_def, remainderOrthog_def]
    exact ⟨hasDerivAt_norm_sq_proj (collProj R ρ u T) (h_deriv t),
      hasDerivAt_norm_sq_orthogProj (collProj R ρ u T) (h_deriv t)⟩
  have hr_cont : Continuous (r ε) := by fun_prop
  have hr_dot_cont : Continuous (r_dot ε) := by fun_prop
  have hcont_dpar : ContinuousOn
      (fun t ↦ 2 * ⟪collProj R ρ u T (r_dot ε t), collProj R ρ u T (r ε t)⟫_ℝ) (Icc 0 T_end) :=
    (continuous_const.mul (((collProj R ρ u T).continuous.comp hr_dot_cont).inner
      ((collProj R ρ u T).continuous.comp hr_cont))).continuousOn
  have hcont_dperp : ContinuousOn
      (fun t ↦ 2 * ⟪remainderOrthog (r_dot ε t), remainderOrthog (r ε t)⟫_ℝ) (Icc 0 T_end) :=
    (continuous_const.mul ((hr_dot_cont.sub
      ((collProj R ρ u T).continuous.comp hr_dot_cont)).inner
      (hr_cont.sub ((collProj R ρ u T).continuous.comp hr_cont)))).continuousOn
  have hineq_perp : ∀ t ∈ Icc 0 T_end,
      (1 / 2 : ℝ) * (2 * ⟪remainderOrthog (r_dot ε t), remainderOrthog (r ε t)⟫_ℝ) +
        ((1 / 2 : ℝ) / ε) * (∫ _ : ℝ, ‖remainderOrthog (r ε t)‖ ^ 2 ∂μ) ≤
      0 * (∫ _ : ℝ, ‖remainderParallel (r ε t)‖ ^ 2 ∂μ) +
        0 * (∫ _ : ℝ, ‖remainderOrthog (r ε t)‖ ^ 2 ∂μ) + C₂ * ε ^ 4 := fun t _ ↦ by
    rw [hint_const, hint_const, zero_mul, zero_mul, zero_add, zero_add]
    have h1 := orthog_energy_ineq_of_remainder_pde (isIdempotentElem_collProj R ρ u T)
      (isSelfAdjoint_collProj R ρ u T) (L_op := fun _ ↦ L_op) (r := r ε) (r_dot := r_dot ε)
      (res := res ε) one_pos hε hε_le (h_deriv t) (hdom (r ε t)) (h_pde t) (h_coerc t)
      (h_res_orth t)
    rw [(hasDerivAt_norm_sq_orthogProj (collProj R ρ u T) (h_deriv t)).deriv,
      show (1 : ℝ) / (2 * ε) = (1 / 2 : ℝ) / ε by ring,
      show (ε₀ / 1) * (0 : ℝ) ^ 2 * ‖r ε t‖ ^ 2 + (ε₀ / 1) * c_b ^ 2 * ε ^ 4 =
        C₂ * ε ^ 4 by dsimp only [C₂]; ring] at h1
    exact h1
  have hineq_par : ∀ t ∈ Icc 0 T_end,
      (1 / 2 : ℝ) * (2 * ⟪collProj R ρ u T (r_dot ε t), collProj R ρ u T (r ε t)⟫_ℝ) ≤
        C₃ * (∫ _ : ℝ, ‖r ε t‖ ^ 2 ∂μ) + C₄ * ε ^ 4 := fun t ht ↦ by
    rw [hint_const]
    have h1 := parallel_energy_ineq_of_remainder_pde (isIdempotentElem_collProj R ρ u T)
      (isSelfAdjoint_collProj R ρ u T) (L_op := fun _ ↦ L_op) (r := r ε) (r_dot := r_dot ε)
      (res := res ε) (h_deriv t) (hdom (r ε t)) (h_pde t) (h_cons t) (h_res_par t ht)
    rw [(hasDerivAt_norm_sq_proj (collProj R ρ u T) (h_deriv t)).deriv,
      show (0 + 1 / 2 : ℝ) = C₃ by dsimp only [C₃]; ring,
      show (1 / 2 : ℝ) * c_q ^ 2 = C₄ by rfl] at h1
    exact h1
  have hinit : ∫ _ : ℝ, ‖r ε 0‖ ^ 2 ∂μ ≤ C₀ * ε ^ 4 := by
    rw [hint_const, norm_sq_eq_remainderParallel_add_remainderOrthog (r ε 0),
      remainderParallel_def, hr_par 0, hr_orth 0, Real.exp_zero, mul_one, neg_zero, zero_div,
      Real.exp_zero, mul_one, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg ε),
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
    have hpow : (ε ^ 2 + ε ^ 3) ^ 2 ≤ (1 + ε₀) ^ 2 * (ε ^ 2) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) ((by ring : ε ^ 2 + ε ^ 3 =
        (1 + ε) * ε ^ 2).le.trans (by gcongr)) 2).trans_eq (mul_pow _ _ _)
    exact (by gcongr : (ε ^ 2) ^ 2 * ‖m‖ ^ 2 + (ε ^ 2 + ε ^ 3) ^ 2 * ‖w‖ ^ 2 ≤
      (ε ^ 2) ^ 2 * ‖m‖ ^ 2 + ((1 + ε₀) ^ 2 * (ε ^ 2) ^ 2) * ‖w‖ ^ 2).trans_eq
      (by dsimp only [C₀]; ring)
  exact ⟨hint, hderiv_sp, hcont_dpar, hcont_dperp, hineq_perp, hineq_par, hinit,
    (conditional_chapman_enskog_remainder_estimate hTend (by positivity : (0 : ℝ) < 1 / 2)
      (by norm_num : 2 * (0 : ℝ) * ε₀ ≤ 1 / 2) le_rfl le_rfl (by positivity) (by norm_num)
      (by positivity) (fun t _ ↦ r ε t)
      (fun t ↦ 2 * ⟪collProj R ρ u T (r_dot ε t), collProj R ρ u T (r ε t)⟫_ℝ)
      (fun t ↦ 2 * ⟪remainderOrthog (r_dot ε t), remainderOrthog (r ε t)⟫_ℝ) hε hε_le hint
      hderiv_sp hcont_dpar hcont_dperp hineq_perp hineq_par hinit).1⟩
end NonVacuityWitness

end Papers.arxiv_2511_05514
