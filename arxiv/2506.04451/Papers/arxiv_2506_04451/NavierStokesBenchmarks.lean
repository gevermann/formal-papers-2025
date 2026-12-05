module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santolo Leveque, Yunhui He, Maxim
   Olshanskii, "An Augmented Lagrangian Preconditioner for Navier--Stokes Equations with
   Runge--Kutta in Time", arXiv:2506.04451, https://arxiv.org/abs/2506.04451. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_04451.NavierStokesFEM

import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Section 5 Setups, Local Projection Stabilization, and Witnesses

Formalization under standard Lean axioms of Section 5 of *An Augmented Lagrangian Preconditioner
for Navier--Stokes Equations with Runge--Kutta in Time* (`arXiv:2506.04451v1`) by Santolo Leveque,
Yunhui He, and Maxim Olshanskii, together with finite-element non-vacuity and Section 3 Newton-RHS
erratum witnesses.

## Main declarations

* Mesh sizes & time step: `thVelocityMeshSize`, `thPressureMeshSize`,
  `SatisfiesTimeStepConstraint`, `exists_satisfiesTimeStepConstraint`.
* Local Projection Stabilization (LPS): `lpsSinglePatchMean`, `lpsPatchProj`, `lpsFluctuation`,
  `lpsPeclet`, `lpsDelta`, `lpsDelta_nonneg`, `lpsDelta_pos_of_one_lt_peclet`, `lpsAdvectField`,
  `lpsStabForm`, `lpsStabMatrix`, `posSemidef_lpsStabMatrix`.
* Benchmarks: `accuracyTestVelocity`, `accuracyTestPressure`,
  `accuracyTestVelocity_isIncompressible`, `accuracyVelError`, `accuracyPressError`,
  `lidDrivenCavityDomain`, `lidDrivenCavityTopLid`, `lidDrivenCavityBC`,
  `cylinderChannelDomain`, `cylinderPoiseuilleInflow`, `cylinderPoiseuilleInflow_isIncompressible`.
* Witnesses: `exists_nonvacuous_rk_ns_fem_witness`,
  `exists_paperLinearizedRhsU_ne_discreteFixedPoint`.

## Source correspondence (`AL_for_Navier-Stokes_with_RK_in_time.tex`)

* Section 5: time step & meshes (line 428: `SatisfiesTimeStepConstraint`,
  `thVelocityMeshSize`, `thPressureMeshSize`); LPS (lines 430--452: `lpsSinglePatchMean`,
  `lpsPatchProj`, `lpsFluctuation`, `lpsPeclet`, `lpsDelta`, `lpsAdvectField`, `lpsStabForm`,
  `lpsStabMatrix`); accuracy test (lines 458--478: `accuracyTestVelocity`, `accuracyTestPressure`,
  `accuracyTestVelocity_isIncompressible`, `accuracyVelError`, `accuracyPressError`); cavity
  (lines 542--557: `lidDrivenCavityDomain`, `lidDrivenCavityBC`); cylinder (lines 842--847:
  `cylinderChannelDomain`, `cylinderPoiseuilleInflow`, `cylinderPoiseuilleInflow_isIncompressible`).

## Formalization Notes

* `exists_paperLinearizedRhsU_ne_discreteFixedPoint` constructs an inf--sup stable, homogeneous
  Dirichlet velocity / zero-mean pressure pair and Backward Euler solution on the uniform `2 × 2`
  triangulation of `(0, 1)²` demonstrating that `paperLinearizedRhsU` (`arXiv:2506.04451v1`,
  lines 228--233) fails `IsDiscreteNSStage` when `+ N_u(w) w` is omitted.
-/

@[expose] public section

namespace Papers.arxiv_2506_04451

open FiniteElement
open MeasureTheory
open scoped Matrix RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section MeshAndTimeStep
/-- Taylor--Hood velocity mesh width `h_u = 2^{-1 - l}` at refinement level `l`. -/
noncomputable def thVelocityMeshSize (l : ℕ) : ℝ := ((2 : ℝ) ^ (l + 1))⁻¹
/-- Taylor--Hood pressure mesh width `h_p = 2^{-l}` at refinement level `l`. -/
noncomputable def thPressureMeshSize (l : ℕ) : ℝ := ((2 : ℝ) ^ l)⁻¹
/-- Positivity of `thVelocityMeshSize l`. -/
theorem thVelocityMeshSize_pos (l : ℕ) : 0 < thVelocityMeshSize l := by
  rw [thVelocityMeshSize]; positivity
/-- Positivity of `thPressureMeshSize l`. -/
theorem thPressureMeshSize_pos (l : ℕ) : 0 < thPressureMeshSize l := by
  rw [thPressureMeshSize]; positivity
/-- Real-exponent form `thVelocityMeshSize l = 2 ^ (-1 - l)`. -/
theorem thVelocityMeshSize_eq_rpow (l : ℕ) : thVelocityMeshSize l = (2 : ℝ) ^ (-1 - (l : ℝ)) := by
  rw [thVelocityMeshSize, show (-1 - (l : ℝ)) = -((l + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]
/-- Real-exponent form `thPressureMeshSize l = 2 ^ (-l)`. -/
theorem thPressureMeshSize_eq_rpow (l : ℕ) : thPressureMeshSize l = (2 : ℝ) ^ (-(l : ℝ)) := by
  rw [thPressureMeshSize, Real.rpow_neg (by norm_num), Real.rpow_natCast]
/-- Velocity mesh width equals half the pressure mesh width at refinement level `l`. -/
theorem thVelocityMeshSize_eq_half_pressure (l : ℕ) :
    thVelocityMeshSize l = thPressureMeshSize l / 2 := by
  rw [thVelocityMeshSize, thPressureMeshSize, pow_succ, mul_inv, div_eq_mul_inv]
/-- Time-step constraint `Δt = T / n_t ≤ h^{q_FE / q_RK}` with explicit positivity guards. -/
def SatisfiesTimeStepConstraint (T h q_FE q_RK : ℝ) (n_t : ℕ) : Prop :=
  0 < n_t ∧ 0 < h ∧ 0 < q_RK ∧ T / (n_t : ℝ) ≤ h ^ (q_FE / q_RK)
@[simp, grind =] theorem satisfiesTimeStepConstraint_iff (T h q_FE q_RK : ℝ) (n_t : ℕ) :
    SatisfiesTimeStepConstraint T h q_FE q_RK n_t ↔
      0 < n_t ∧ 0 < h ∧ 0 < q_RK ∧ T / (n_t : ℝ) ≤ h ^ (q_FE / q_RK) := Iff.rfl
/-- Existence of an integer step count `n_t > 0` meeting `SatisfiesTimeStepConstraint`. -/
theorem exists_satisfiesTimeStepConstraint {T h q_FE q_RK : ℝ} (hpos : 0 < h) (hq : 0 < q_RK) :
    ∃ n_t : ℕ, SatisfiesTimeStepConstraint T h q_FE q_RK n_t := by
  have hrpow : 0 < h ^ (q_FE / q_RK) := Real.rpow_pos_of_pos hpos _
  obtain ⟨n, hn⟩ := exists_nat_gt (max (T / h ^ (q_FE / q_RK)) 0)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hn; exact (le_max_right _ _).not_gt hn
  refine ⟨n, hn_pos, hpos, hq, (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr ?_⟩
  linarith [(div_lt_iff₀ hrpow).mp ((le_max_left _ _).trans_lt hn), mul_comm (h ^ (q_FE / q_RK)) n]
end MeshAndTimeStep

section LPSStabilization
variable {d : ℕ}
/-- Patchwise `L^2`-orthogonal constant projection `|P|⁻¹ ∫_P q` on a single patch `P`. -/
noncomputable def lpsSinglePatchMean (P : Set Euc[d]) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (q : Euc[d] → F) : F := (volume.real P)⁻¹ • ∫ x in P, q x
/-- Constant functions are fixed by `lpsSinglePatchMean P` when `0 < volume.real P`. -/
theorem lpsSinglePatchMean_const {P : Set Euc[d]} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hP : 0 < volume.real P) (c : F) :
    lpsSinglePatchMean P (fun _ ↦ c) = c := by
  rw [lpsSinglePatchMean, setIntegral_const, smul_smul, inv_mul_cancel₀ hP.ne', one_smul]
/-- Discontinuous patchwise projection `π_h(q) = ∑_m 1_{P_m} (|P_m|⁻¹ ∫_{P_m} q)`. -/
noncomputable def lpsPatchProj {ι : Type*} [Fintype ι] (P : ι → Set Euc[d]) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (q : Euc[d] → F) (x : Euc[d]) : F :=
  ∑ m : ι, (P m).indicator (fun _ ↦ lpsSinglePatchMean (P m) q) x
/-- On a pairwise disjoint patch family, `(π_h q)(x)` restricts to `lpsSinglePatchMean (P m) q`
for every `x ∈ P m`. -/
theorem lpsPatchProj_eq_singlePatchMean_of_disjoint {ι : Type*} [Fintype ι]
    {P : ι → Set Euc[d]} (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (q : Euc[d] → F) {m : ι} {x : Euc[d]}
    (hx : x ∈ P m) : lpsPatchProj P q x = lpsSinglePatchMean (P m) q := by
  classical
  rw [lpsPatchProj, Finset.sum_eq_single m]
  · simp [Set.indicator_of_mem hx]
  · intro m' _ hm'
    have hnot : x ∉ P m' := fun hx' ↦ (hdisj hm').notMem_of_mem_left hx' hx
    simp [Set.indicator_of_notMem hnot]
  · intro hm; exact (hm (Finset.mem_univ m)).elim
/-- LPS fluctuation operator `κ_h(q) = (Id - π_h)(q)`. -/
noncomputable def lpsFluctuation {ι : Type*} [Fintype ι] (P : ι → Set Euc[d]) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (q : Euc[d] → F) (x : Euc[d]) : F :=
  q x - lpsPatchProj P q x
/-- Patch Péclet number `Pe_m = ‖v(x_m)‖ h_m / (2 ν)`. -/
noncomputable def lpsPeclet (v : Euc[d] → Euc[d]) (x_m : Euc[d]) (h_m ν : ℝ) : ℝ :=
  ‖v x_m‖ * h_m / (2 * ν)
/-- LPS stabilization parameter `δ_m` at patch centroid `x_m` with flow length `h_m` and `ν`. -/
noncomputable def lpsDelta (v : Euc[d] → Euc[d]) (x_m : Euc[d]) (h_m ν : ℝ) : ℝ :=
  let pe := lpsPeclet v x_m h_m ν
  if 1 < pe then (h_m / (2 * ‖v x_m‖)) * (1 - 1 / pe) else 0
/-- Non-negativity of the LPS parameter `lpsDelta` whenever `0 ≤ h_m`. -/
theorem lpsDelta_nonneg (v : Euc[d] → Euc[d]) (x_m : Euc[d]) {h_m ν : ℝ}
    (hh : 0 ≤ h_m) : 0 ≤ lpsDelta v x_m h_m ν := by
  dsimp only [lpsDelta]; split_ifs with hpe
  · exact mul_nonneg (div_nonneg hh (mul_nonneg (by norm_num) (norm_nonneg _)))
      (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hpe.le))
  · exact le_rfl
/-- Strict positivity of `lpsDelta` in the convection-dominated regime `1 < lpsPeclet`. -/
theorem lpsDelta_pos_of_one_lt_peclet (v : Euc[d] → Euc[d]) (x_m : Euc[d]) {h_m ν : ℝ}
    (hh : 0 ≤ h_m) (hν : 0 < ν) (hpe : 1 < lpsPeclet v x_m h_m ν) :
    0 < lpsDelta v x_m h_m ν := by
  dsimp only [lpsDelta]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hpe h]
  have hprod : 0 < ‖v x_m‖ * h_m := by
    rw [lpsPeclet, lt_div_iff₀ (by positivity)] at hpe; linarith
  have hv : 0 < ‖v x_m‖ := lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    rw [← h0, zero_mul] at hprod; exact lt_irrefl 0 hprod
  have hh_pos : 0 < h_m := lt_of_le_of_ne hh fun h0 ↦ by
    rw [← h0, mul_zero] at hprod; exact lt_irrefl 0 hprod
  exact mul_pos (div_pos hh_pos (mul_pos (by norm_num) hv))
    (sub_pos.mpr ((div_lt_one (by linarith)).mpr hpe))

section LPSFormAndMatrix
variable [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Linearized advection-derivative map `u ↦ (x ↦ (v(x) · ∇_h u_c(x))_{c=1}^d)` for LPS. -/
noncomputable def lpsAdvectField (hmesh : IsConformingMesh Ω mesh σ Q) (k_u : ℕ)
    (v : ConformingVecFE hmesh k_u) : ConformingVecFE hmesh k_u →ₗ[ℝ] (Euc[d] → Euc[d]) where
  toFun u x := WithLp.toLp 2 fun c : Fin d ↦ ⟪v x, u.compGrad c x⟫
  map_add' u₁ u₂ := by
    ext x c; have h1 : (u₁ + u₂).compGrad c x = u₁.compGrad c x + u₂.compGrad c x :=
      congrFun (ConformingFE.compGradLM c |>.map_add u₁ u₂) x
    simp [h1, inner_add_right]
  map_smul' r u := by
    ext x c; have h1 : (r • u).compGrad c x = r • u.compGrad c x :=
      congrFun (ConformingFE.compGradLM c |>.map_smul r u) x
    simp [h1, real_inner_smul_right]

private lemma memLp_convectiveAdvNS_lps (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w u : ConformingVecFE hmesh k) (c : Fin d) :
    MemLp (fun x ↦ ⟪w x, u.compGrad c x⟫) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  obtain ⟨Mw, hMw⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn w.continuousOn_closure
  exact (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c))).norm.const_mul
    (max Mw 0) |>.mono' ((w.continuousOn_closure.aestronglyMeasurable_of_subset_isCompact
      hmesh.isCompact_closure hmesh.isOpen.measurableSet subset_closure).inner
      (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c))).aestronglyMeasurable)
    ((ae_restrict_iff' hmesh.isOpen.measurableSet).mpr (.of_forall fun x hx ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((hMw x (subset_closure hx)).trans (le_max_left _ _)) (norm_nonneg _))))

private lemma integrableOn_convectiveNS_lps (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w u φ : ConformingVecFE hmesh k) :
    IntegrableOn (fun x ↦ ∑ c : Fin d, ⟪w x, u.compGrad c x⟫ * φ.coord c x) Ω volume :=
  integrable_finsetSum Finset.univ fun c _ ↦ integrableOn_mul_of_memLp
    (memLp_convectiveAdvNS_lps hmesh w u c) (memLp_scalarFE_value hmesh (φ.coord c))

private lemma memLp_lpsAdvectField (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (v u : ConformingVecFE hmesh k_u) : MemLp (lpsAdvectField hmesh k_u v u) 2 volume := by
  have hmem_omega : MemLp (lpsAdvectField hmesh k_u v u) 2 (volume.restrict Ω) := by
    rw [show lpsAdvectField hmesh k_u v u = fun x ↦ ∑ c : Fin d, ⟪v x, u.compGrad c x⟫ •
      EuclideanSpace.single c (1 : ℝ) from funext fun x ↦ by
      ext j; simp [lpsAdvectField, Pi.single_apply]]
    exact memLp_finsetSum Finset.univ fun c _ ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single c (1 : ℝ))).comp_memLp' (memLp_convectiveAdvNS_lps hmesh v u c)
  have hind : Ω.indicator (lpsAdvectField hmesh k_u v u) = lpsAdvectField hmesh k_u v u :=
    Set.indicator_eq_self.mpr fun x hx ↦ by
      by_contra hxΩ; apply hx; ext c
      have hx_not : x ∉ ⋃ T ∈ mesh, interior T.closedInterior := fun hm ↦ by
        obtain ⟨T, hT, hxT⟩ := Set.mem_iUnion₂.mp hm; exact hxΩ (hmesh.interior_subset hT hxT)
      change ⟪v x, piecewiseGrad (ConformingFE.toSubmoduleLM (u.coord c)) x⟫ = 0
      rw [piecewiseGrad_eq_zero_of_notMem hx_not, inner_zero_right]
  rw [← hind]
  exact (memLp_indicator_iff_restrict hmesh.isOpen.measurableSet.nullMeasurableSet).mpr hmem_omega

private lemma memLp_lpsFluctuation_advect {ι : Type*} [Fintype ι]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ} (P : ι → Set Euc[d])
    (hP_meas : ∀ m, MeasurableSet (P m)) (hP_sub : ∀ m, P m ⊆ closure Ω)
    (v u : ConformingVecFE hmesh k_u) (S : Set Euc[d]) :
    MemLp (lpsFluctuation P (lpsAdvectField hmesh k_u v u)) 2 (volume.restrict S) :=
  ((memLp_lpsAdvectField hmesh v u).sub <| memLp_finsetSum Finset.univ fun m _ ↦ by
    have : IsFiniteMeasure (volume.restrict (P m)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (hP_sub m)).trans_lt hmesh.isCompact_closure.measure_lt_top⟩
    exact (memLp_indicator_iff_restrict (hP_meas m).nullMeasurableSet).mpr
      ((memLp_top_of_bound aestronglyMeasurable_const
        ‖lpsSinglePatchMean (P m) (lpsAdvectField hmesh k_u v u)‖
        (.of_forall fun _ ↦ le_rfl)).mono_exponent le_top)).restrict S

private lemma lpsFluctAdvect_add {ι : Type*} [Fintype ι] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u : ℕ} (P : ι → Set Euc[d]) (hP_sub : ∀ m, P m ⊆ closure Ω)
    (v u₁ u₂ : ConformingVecFE hmesh k_u) (x : Euc[d]) :
    lpsFluctuation P (lpsAdvectField hmesh k_u v (u₁ + u₂)) x =
      lpsFluctuation P (lpsAdvectField hmesh k_u v u₁) x +
      lpsFluctuation P (lpsAdvectField hmesh k_u v u₂) x := by
  have hint : ∀ u m, IntegrableOn (lpsAdvectField hmesh k_u v u) (P m) volume := fun u m ↦ by
    have : IsFiniteMeasure (volume.restrict (P m)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (hP_sub m)).trans_lt hmesh.isCompact_closure.measure_lt_top⟩
    exact ((memLp_lpsAdvectField hmesh v u).restrict (P m)).integrable one_le_two
  simp only [lpsFluctuation, lpsPatchProj, lpsSinglePatchMean, map_add, Pi.add_apply]
  simp_rw [show ∀ m : ι, (P m).indicator (fun _ ↦ (volume.real (P m))⁻¹ • ∫ y in P m,
      (lpsAdvectField hmesh k_u v u₁ y + lpsAdvectField hmesh k_u v u₂ y)) x = (P m).indicator
      (fun _ ↦ (volume.real (P m))⁻¹ • ∫ y in P m, lpsAdvectField hmesh k_u v u₁ y) x +
      (P m).indicator (fun _ ↦ (volume.real (P m))⁻¹ • ∫ y in P m,
        lpsAdvectField hmesh k_u v u₂ y) x from fun m ↦ by
    rw [integral_add (hint u₁ m) (hint u₂ m), smul_add]
    exact congrFun (Set.indicator_add (P m) _ _) x, Finset.sum_add_distrib]; abel

private lemma lpsFluctAdvect_smul {ι : Type*} [Fintype ι] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u : ℕ} (P : ι → Set Euc[d]) (v : ConformingVecFE hmesh k_u) (r : ℝ)
    (u : ConformingVecFE hmesh k_u) (x : Euc[d]) :
    lpsFluctuation P (lpsAdvectField hmesh k_u v (r • u)) x =
      r • lpsFluctuation P (lpsAdvectField hmesh k_u v u) x := by
  simp only [lpsFluctuation, lpsPatchProj, lpsSinglePatchMean, map_smul, Pi.smul_apply,
    integral_smul, smul_comm (volume.real _)⁻¹ r]
  simp_rw [show ∀ m : ι, (P m).indicator (fun _ ↦ r • (volume.real (P m))⁻¹ • ∫ y in P m,
      lpsAdvectField hmesh k_u v u y) x = r • (P m).indicator (fun _ ↦ (volume.real (P m))⁻¹ •
      ∫ y in P m, lpsAdvectField hmesh k_u v u y) x from fun m ↦ by
    by_cases hx : x ∈ P m <;> simp [Set.indicator, hx], ← Finset.smul_sum, smul_sub]

private lemma integrableOn_lpsFluctuation_inner {ι : Type*} [Fintype ι]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ} (P : ι → Set Euc[d])
    (hP_meas : ∀ m, MeasurableSet (P m)) (hP_sub : ∀ m, P m ⊆ closure Ω)
    (v u φ : ConformingVecFE hmesh k_u) (m : ι) :
    IntegrableOn (fun x ↦ ⟪lpsFluctuation P (lpsAdvectField hmesh k_u v u) x,
       lpsFluctuation P (lpsAdvectField hmesh k_u v φ) x⟫) (P m) volume :=
  let hu := memLp_lpsFluctuation_advect hmesh P hP_meas hP_sub v u (P m)
  let hφ := memLp_lpsFluctuation_advect hmesh P hP_meas hP_sub v φ (P m)
  (hu.norm.integrable_mul hφ.norm).mono' (hu.aestronglyMeasurable.inner hφ.aestronglyMeasurable)
    (.of_forall fun _ ↦ norm_inner_le_norm _ _)

/-- Local Projection Stabilization (LPS) bilinear form
`q_u(u, φ) = ∑_m δ_m ∫_{P_m} ⟪κ_h(v · ∇_h u), κ_h(v · ∇_h φ)⟫`. -/
noncomputable def lpsStabForm {ι : Type*} [Fintype ι] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k_u : ℕ) (P : ι → Set Euc[d]) (hP_meas : ∀ m, MeasurableSet (P m))
    (hP_sub : ∀ m, P m ⊆ closure Ω) (δ : ι → ℝ) (v : ConformingVecFE hmesh k_u) :
    ConformingVecFE hmesh k_u →ₗ[ℝ] ConformingVecFE hmesh k_u →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun φ ↦ ∑ m : ι, δ m * ∫ x in P m,
        ⟪lpsFluctuation P (lpsAdvectField hmesh k_u v u) x,
         lpsFluctuation P (lpsAdvectField hmesh k_u v φ) x⟫
      map_add' := fun φ₁ φ₂ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp_rw [lpsFluctAdvect_add hmesh P hP_sub, inner_add_right, integral_add
          (integrableOn_lpsFluctuation_inner hmesh P hP_meas hP_sub v u φ₁ m)
          (integrableOn_lpsFluctuation_inner hmesh P hP_meas hP_sub v u φ₂ m), mul_add]
      map_smul' := fun r φ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp_rw [lpsFluctAdvect_smul, real_inner_smul_right, integral_const_mul]; ring }
  map_add' u₁ u₂ := by
    ext φ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [lpsFluctAdvect_add hmesh P hP_sub, inner_add_left, integral_add
      (integrableOn_lpsFluctuation_inner hmesh P hP_meas hP_sub v u₁ φ m)
      (integrableOn_lpsFluctuation_inner hmesh P hP_meas hP_sub v u₂ φ m), mul_add]
  map_smul' r u := by
    ext φ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [lpsFluctAdvect_smul, real_inner_smul_left, integral_const_mul]; ring
theorem lpsStabForm_def {ι : Type*} [Fintype ι] (hmesh : IsConformingMesh Ω mesh σ Q) (k_u : ℕ)
    (P : ι → Set Euc[d]) (hP_meas : ∀ m, MeasurableSet (P m)) (hP_sub : ∀ m, P m ⊆ closure Ω)
    (δ : ι → ℝ) (v u φ : ConformingVecFE hmesh k_u) :
    lpsStabForm hmesh k_u P hP_meas hP_sub δ v u φ = ∑ m : ι, δ m * ∫ x in P m,
      ⟪lpsFluctuation P (lpsAdvectField hmesh k_u v u) x,
       lpsFluctuation P (lpsAdvectField hmesh k_u v φ) x⟫ := rfl
/-- Symmetry of the LPS stabilization bilinear form `lpsStabForm`. -/
theorem lpsStabForm_symm {ι : Type*} [Fintype ι] (hmesh : IsConformingMesh Ω mesh σ Q) (k_u : ℕ)
    (P : ι → Set Euc[d]) (hP_meas : ∀ m, MeasurableSet (P m)) (hP_sub : ∀ m, P m ⊆ closure Ω)
    (δ : ι → ℝ) (v u φ : ConformingVecFE hmesh k_u) :
    lpsStabForm hmesh k_u P hP_meas hP_sub δ v u φ =
      lpsStabForm hmesh k_u P hP_meas hP_sub δ v φ u := Finset.sum_congr rfl fun m _ ↦
  congrArg (δ m * ·) (setIntegral_congr_fun (hP_meas m) fun _ _ ↦ real_inner_comm _ _)
/-- Non-negativity of `lpsStabForm` on the diagonal when all patch parameters satisfy `0 ≤ δ m`. -/
theorem lpsStabForm_self_nonneg {ι : Type*} [Fintype ι] (hmesh : IsConformingMesh Ω mesh σ Q)
    (k_u : ℕ) (P : ι → Set Euc[d]) (hP_meas : ∀ m, MeasurableSet (P m))
    (hP_sub : ∀ m, P m ⊆ closure Ω) {δ : ι → ℝ} (hδ : ∀ m, 0 ≤ δ m)
    (v u : ConformingVecFE hmesh k_u) : 0 ≤ lpsStabForm hmesh k_u P hP_meas hP_sub δ v u u :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hδ m) (integral_nonneg fun _ ↦ real_inner_self_nonneg)

/-- LPS stabilization matrix `(Q_u)_{ij} = q_u(Φ_j, Φ_i)` (`\label{sec_5}`, lines 432--436). -/
noncomputable def lpsStabMatrix {ι I_u : Type*} [Fintype ι]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ} (P : ι → Set Euc[d])
    (hP_meas : ∀ m, MeasurableSet (P m)) (hP_sub : ∀ m, P m ⊆ closure Ω) (δ : ι → ℝ)
    (v : ConformingVecFE hmesh k_u) (Φ : I_u → ConformingVecFE hmesh k_u) : Matrix I_u I_u ℝ :=
  Matrix.galerkinStiffness (lpsStabForm hmesh k_u P hP_meas hP_sub δ v) Φ
@[simp, grind =] theorem lpsStabMatrix_apply {ι I_u : Type*} [Fintype ι]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ} (P : ι → Set Euc[d])
    (hP_meas : ∀ m, MeasurableSet (P m)) (hP_sub : ∀ m, P m ⊆ closure Ω) (δ : ι → ℝ)
    (v : ConformingVecFE hmesh k_u) (Φ : I_u → ConformingVecFE hmesh k_u) (i j : I_u) :
    lpsStabMatrix hmesh P hP_meas hP_sub δ v Φ i j =
      lpsStabForm hmesh k_u P hP_meas hP_sub δ v (Φ j) (Φ i) := rfl
/-- Symmetry of the LPS stabilization matrix `lpsStabMatrix`. -/
theorem isSymm_lpsStabMatrix {ι I_u : Type*} [Fintype ι] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u : ℕ} (P : ι → Set Euc[d]) (hP_meas : ∀ m, MeasurableSet (P m))
    (hP_sub : ∀ m, P m ⊆ closure Ω) (δ : ι → ℝ) (v : ConformingVecFE hmesh k_u)
    (Φ : I_u → ConformingVecFE hmesh k_u) : (lpsStabMatrix hmesh P hP_meas hP_sub δ v Φ).IsSymm :=
  Matrix.isSymm_galerkinStiffness Φ (lpsStabForm_symm hmesh k_u P hP_meas hP_sub δ v)

/-- **Unconditional positive semidefiniteness of the LPS stabilization matrix `Q_u`** whenever
`δ_m ≥ 0` for all patches `m`. -/
theorem posSemidef_lpsStabMatrix {ι I_u : Type*} [Fintype ι] [Finite I_u]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ} (P : ι → Set Euc[d])
    (hP_meas : ∀ m, MeasurableSet (P m)) (hP_sub : ∀ m, P m ⊆ closure Ω)
    {δ : ι → ℝ} (hδ : ∀ m, 0 ≤ δ m) (v : ConformingVecFE hmesh k_u)
    (Φ : I_u → ConformingVecFE hmesh k_u) :
    (lpsStabMatrix hmesh P hP_meas hP_sub δ v Φ).PosSemidef := by
  cases nonempty_fintype I_u
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_lpsStabMatrix hmesh P hP_meas hP_sub δ v Φ)) fun c ↦ ?_
  rw [star_trivial, lpsStabMatrix, Matrix.dotProduct_mulVec_galerkinStiffness]
  exact lpsStabForm_self_nonneg hmesh k_u P hP_meas hP_sub hδ v _
end LPSFormAndMatrix
end LPSStabilization

section Benchmarks
/-- Exact velocity `(1/2) e^{T - t} [sin(π x₁) cos(π x₂), -cos(π x₁) sin(π x₂)]ᵀ` (Sec. 5.1.1).
-/
noncomputable def accuracyTestVelocity (T : ℝ) (x : Euc[2]) (t : ℝ) : Euc[2] :=
  WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.exp (T - t) * (Real.sin (Real.pi * x.ofLp 0) *
      Real.cos (Real.pi * x.ofLp 1)), -((1 / 2 : ℝ) * Real.exp (T - t) *
      (Real.cos (Real.pi * x.ofLp 0) * Real.sin (Real.pi * x.ofLp 1)))]
/-- Constant exact pressure solution for the Section 5.1.1 accuracy test. -/
def accuracyTestPressure (c : ℝ) (_x : Euc[2]) (_t : ℝ) : ℝ := c
/-- Exact divergence-free property `∇ · u(x, t) = 0` of `accuracyTestVelocity` everywhere in `ℝ²`.
-/
theorem accuracyTestVelocity_isIncompressible (T t : ℝ) (x : Euc[2]) :
    divD (fun y ↦ accuracyTestVelocity T y t) x = 0 := by
  have hds : ∀ a : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * (a + s)))
      (Real.cos (Real.pi * a) * Real.pi) 0 := fun a ↦ by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add a).const_mul Real.pi).sin
  have hx0 : HasDerivAt (fun s : ℝ ↦ (accuracyTestVelocity T (x + s • EuclideanSpace.single
      (0 : Fin 2) (1 : ℝ)) t).ofLp 0) ((1 / 2 : ℝ) * Real.exp (T - t) * ((Real.cos (Real.pi *
      x.ofLp 0) * Real.pi) * Real.cos (Real.pi * x.ofLp 1))) 0 := by
    rw [show (fun s : ℝ ↦ (accuracyTestVelocity T (x + s • EuclideanSpace.single (0 : Fin 2)
        (1 : ℝ)) t).ofLp 0) = fun s : ℝ ↦ ((1 / 2 : ℝ) * Real.exp (T - t)) *
        (Real.sin (Real.pi * (x.ofLp 0 + s)) * Real.cos (Real.pi * x.ofLp 1)) from
        funext fun s ↦ by simp [accuracyTestVelocity]]
    simpa [mul_assoc] using ((hds (x.ofLp 0)).mul_const
      (Real.cos (Real.pi * x.ofLp 1))).const_mul ((1 / 2 : ℝ) * Real.exp (T - t))
  have hx1 : HasDerivAt (fun s : ℝ ↦ (accuracyTestVelocity T (x + s • EuclideanSpace.single
      (1 : Fin 2) (1 : ℝ)) t).ofLp 1) (-((1 / 2 : ℝ) * Real.exp (T - t) * (Real.cos (Real.pi *
      x.ofLp 0) * (Real.cos (Real.pi * x.ofLp 1) * Real.pi)))) 0 := by
    rw [show (fun s : ℝ ↦ (accuracyTestVelocity T (x + s • EuclideanSpace.single (1 : Fin 2)
        (1 : ℝ)) t).ofLp 1) = fun s : ℝ ↦ -(((1 / 2 : ℝ) * Real.exp (T - t)) *
        (Real.cos (Real.pi * x.ofLp 0) * Real.sin (Real.pi * (x.ofLp 1 + s)))) from
        funext fun s ↦ by simp [accuracyTestVelocity]]
    exact (((hds (x.ofLp 1)).const_mul (Real.cos (Real.pi * x.ofLp 0))).const_mul
      ((1 / 2 : ℝ) * Real.exp (T - t))).neg
  rw [divD_def, Fin.sum_univ_two]; change partialCoord _ 0 x + partialCoord _ 1 x = 0
  rw [partialCoord_def, partialCoord_def, hx0.deriv, hx1.deriv]; ring
section AccuracyErrors
variable {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} {I_u I_p : Type*}
  [Fintype I_u] [Fintype I_p]
/-- Discrete `L^∞(H¹₀(Ω)^d)` velocity error
`max_n [(uₙ - uₙ^{sol})ᵀ K_u (uₙ - uₙ^{sol})]^{1/2}`. -/
noncomputable def accuracyVelError (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (n_t : ℕ) (uₙ uSol : Fin (n_t + 1) → I_u → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n : Fin (n_t + 1) ↦
    Real.sqrt (dotProduct (uₙ n - uSol n) (velStiffnessMatrix hmesh Φ *ᵥ (uₙ n - uSol n)))
/-- Discrete `L^∞(L²(Ω))` pressure error
`max_n [(pₙ - pₙ^{sol})ᵀ M_p (pₙ - pₙ^{sol})]^{1/2}`. -/
noncomputable def accuracyPressError (hmesh : IsConformingMesh Ω mesh σ Q) {k_p : ℕ}
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (n_t : ℕ) (pₙ pSol : Fin (n_t + 1) → I_p → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n : Fin (n_t + 1) ↦
    Real.sqrt (dotProduct (pₙ n - pSol n) (pressMassMatrix hmesh Ψ *ᵥ (pₙ n - pSol n)))
/-- Non-negativity of the discrete `L^∞(H¹₀(Ω)^d)` velocity error `accuracyVelError`. -/
theorem accuracyVelError_nonneg (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (n_t : ℕ) (uₙ uSol : Fin (n_t + 1) → I_u → ℝ) :
    0 ≤ accuracyVelError hmesh Φ n_t uₙ uSol := (Real.sqrt_nonneg _).trans <| Finset.le_sup'
  (fun n ↦ Real.sqrt (dotProduct (uₙ n - uSol n) (velStiffnessMatrix hmesh Φ *ᵥ (uₙ n - uSol n))))
  (Finset.mem_univ (0 : Fin (n_t + 1)))
/-- Non-negativity of the discrete `L^∞(L²(Ω))` pressure error `accuracyPressError`. -/
theorem accuracyPressError_nonneg (hmesh : IsConformingMesh Ω mesh σ Q) {k_p : ℕ}
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (n_t : ℕ) (pₙ pSol : Fin (n_t + 1) → I_p → ℝ) :
    0 ≤ accuracyPressError hmesh Ψ n_t pₙ pSol := (Real.sqrt_nonneg _).trans <| Finset.le_sup'
  (fun n ↦ Real.sqrt (dotProduct (pₙ n - pSol n) (pressMassMatrix hmesh Ψ *ᵥ (pₙ n - pSol n))))
  (Finset.mem_univ (0 : Fin (n_t + 1)))
theorem accuracyVelError_eq_rpow (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (n_t : ℕ) (uₙ uSol : Fin (n_t + 1) → I_u → ℝ) :
    accuracyVelError hmesh Φ n_t uₙ uSol = Finset.univ.sup' Finset.univ_nonempty fun n ↦
      (dotProduct (uₙ n - uSol n) (velStiffnessMatrix hmesh Φ *ᵥ (uₙ n - uSol n))) ^ (1 / 2 : ℝ) :=
  by simp only [accuracyVelError, Real.sqrt_eq_rpow]
theorem accuracyPressError_eq_rpow (hmesh : IsConformingMesh Ω mesh σ Q) {k_p : ℕ}
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (n_t : ℕ) (pₙ pSol : Fin (n_t + 1) → I_p → ℝ) :
    accuracyPressError hmesh Ψ n_t pₙ pSol = Finset.univ.sup' Finset.univ_nonempty fun n ↦
      (dotProduct (pₙ n - pSol n) (pressMassMatrix hmesh Ψ *ᵥ (pₙ n - pSol n))) ^ (1 / 2 : ℝ) :=
  by simp only [accuracyPressError, Real.sqrt_eq_rpow]
end AccuracyErrors
/-- Lid-driven cavity domain `Ω = (-1, 1)²` (Section 5.1.2). -/
def lidDrivenCavityDomain : Set Euc[2] :=
  {x | x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (-1 : ℝ) 1}
/-- Moving top lid `∂Ω_1 = (-1, 1) × {1}` of the lid-driven cavity. -/
def lidDrivenCavityTopLid : Set Euc[2] := {x | x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 = 1}
/-- Openness of the lid-driven cavity spatial domain `(-1, 1)²`. -/
theorem isOpen_lidDrivenCavityDomain : IsOpen lidDrivenCavityDomain :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))
/-- Time-dependent Dirichlet boundary condition `g(x, t)` for the lid-driven cavity (`T = 2`). -/
noncomputable def lidDrivenCavityBC (x : Euc[2]) (t : ℝ) : Euc[2] :=
  @ite Euc[2] (x ∈ lidDrivenCavityTopLid) (Classical.dec _)
    (if t ∈ Set.Ioo (0 : ℝ) 1 then WithLp.toLp 2 ![t, 0]
     else if t ∈ Set.Ico (1 : ℝ) 2 then WithLp.toLp 2 ![1, 0] else 0) 0
@[simp] theorem lidDrivenCavityBC_top_early {x : Euc[2]} (hx : x ∈ lidDrivenCavityTopLid) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : lidDrivenCavityBC x t = WithLp.toLp 2 ![t, 0] := by
  rw [lidDrivenCavityBC, ite_eq_left hx, ite_eq_left ht]
@[simp] theorem lidDrivenCavityBC_top_late {x : Euc[2]} (hx : x ∈ lidDrivenCavityTopLid) {t : ℝ}
    (ht : t ∈ Set.Ico (1 : ℝ) 2) : lidDrivenCavityBC x t = WithLp.toLp 2 ![1, 0] := by
  have hnot : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ (not_le_of_gt h.2) ht.1
  rw [lidDrivenCavityBC, ite_eq_left hx, ite_eq_right hnot, ite_eq_left ht]
@[simp] theorem lidDrivenCavityBC_other {x : Euc[2]} (hx : x ∉ lidDrivenCavityTopLid) (t : ℝ) :
    lidDrivenCavityBC x t = 0 := by rw [lidDrivenCavityBC, ite_eq_right hx]
/-- Channel flow around a cylinder domain `[0, 2.2] × [0, 0.41] \ B_{0.05}(0.2, 0.2)`
(Section 5.1.3). -/
noncomputable def cylinderChannelDomain : Set Euc[2] :=
  {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) (22 / 10) ∧ x.ofLp 1 ∈ Set.Icc (0 : ℝ) (41 / 100)} \
    Metric.ball (WithLp.toLp 2 ![1 / 5, 1 / 5]) (1 / 20)
/-- Prescribed Poiseuille inflow profile `[2 x₂ (H - x₂) / H², 0]ᵀ` with `H = 0.41`. -/
noncomputable def cylinderPoiseuilleInflow (x : Euc[2]) (_t : ℝ) : Euc[2] :=
  let H : ℝ := 41 / 100; WithLp.toLp 2 ![2 * x.ofLp 1 * (H - x.ofLp 1) / H ^ 2, 0]
/-- `cylinderPoiseuilleInflow` is divergence-free everywhere in `ℝ²`. -/
theorem cylinderPoiseuilleInflow_isIncompressible (t : ℝ) (x : Euc[2]) :
    divD (fun y ↦ cylinderPoiseuilleInflow y t) x = 0 := by
  have h0 : (fun s : ℝ ↦ (cylinderPoiseuilleInflow (x + s • EuclideanSpace.single (0 : Fin 2)
      (1 : ℝ)) t).ofLp 0) = fun _ ↦ (cylinderPoiseuilleInflow x t).ofLp 0 := by
    ext s; simp [cylinderPoiseuilleInflow]
  have h1 : (fun s : ℝ ↦ (cylinderPoiseuilleInflow (x + s • EuclideanSpace.single (1 : Fin 2)
      (1 : ℝ)) t).ofLp 1) = fun _ ↦ 0 := by ext s; simp [cylinderPoiseuilleInflow]
  rw [divD_def, Fin.sum_univ_two]; change partialCoord _ 0 x + partialCoord _ 1 x = 0
  rw [partialCoord_def, partialCoord_def, h0, h1, deriv_const', deriv_const', add_zero]
/-- `cylinderPoiseuilleInflow` vanishes along the bottom (`x₂ = 0`) and top (`x₂ = 0.41`) channel
walls. -/
theorem cylinderPoiseuilleInflow_wall_zero {x : Euc[2]} (hx : x.ofLp 1 = 0 ∨ x.ofLp 1 = 41 / 100)
    (t : ℝ) : cylinderPoiseuilleInflow x t = 0 := by
  rcases hx with h | h <;> ext c <;> fin_cases c <;> simp [cylinderPoiseuilleInflow, h]
end Benchmarks

section NonVacuityAndErrataWitness
open FiniteElement.TaylorHood
private lemma singleton_linearIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v : V} (hv : v ≠ 0) : LinearIndependent ℝ ![v] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
  exact (smul_eq_zero.mp (by simpa using hc)).resolve_right hv

/-- **Intended-domain non-vacuity witness** on `(0, 1)²` with its uniform `2 × 2` conforming
triangulation: jointly inhabits `IsConformingMesh`, `IsPreconnected`, non-zero Dirichlet Courant
hat velocity `u_nz` (`0 < gradNorm`), non-zero zero-mean linear pressure `p_nz` (`0 <
pressureGradNorm`), `PosDef` mass matrices, `PosSemidef` LPS matrix (`0 < lpsDelta`),
`IsWeakRKNSStage`, `IsDiscreteNSStage`, `nsStageSaddleMatrix`, and a non-zero solution to
`existsUnique_weakInitialPressurePPE`. -/
theorem exists_nonvacuous_rk_ns_fem_witness :
    ∃ (Ω : Set Euc[2]) (mesh : Finset MeshSimplex[2]) (σ Q : ℝ)
      (hmesh : IsConformingMesh Ω mesh σ Q) (u_nz : ConformingVecFE hmesh 1)
      (p_nz : ConformingScalarFE hmesh 1) (F₀ : Lp Euc[2] 2 (volume.restrict Ω)),
      IsPreconnected Ω ∧ u_nz ∈ zeroOnFacetsVecSubmodule hmesh 1 (boundaryMeshFacets Ω mesh) ∧
      u_nz ≠ 0 ∧ 0 < gradNorm hmesh 1 u_nz ∧
      p_nz ∈ zeroMeanScalarSubmodule hmesh 1 ∧ p_nz ≠ 0 ∧ 0 < pressureGradNorm hmesh 1 p_nz ∧
      (velMassMatrix hmesh ![u_nz]).PosDef ∧ (pressMassMatrix hmesh ![p_nz]).PosDef ∧
      (0 < lpsDelta u_nz (WithLp.toLp 2 ![1 / 2, 1 / 2]) 4 1) ∧
      (lpsStabMatrix hmesh (fun _ : Fin 1 ↦ closure Ω)
        (fun _ ↦ hmesh.isCompact_closure.isClosed.measurableSet) (fun _ ↦ Set.Subset.rfl)
        (fun _ ↦ lpsDelta u_nz (WithLp.toLp 2 ![1 / 2, 1 / 2]) 4 1) u_nz ![u_nz]).PosSemidef ∧
      IsWeakRKNSStage hmesh 1 1 (zeroOnFacetsVecSubmodule hmesh 1 (boundaryMeshFacets Ω mesh))
        backwardEulerTableau 1 1 0 0 0 0 0 ∧
      IsDiscreteNSStage hmesh ![u_nz] ![p_nz] backwardEulerTableau 1 1 0 0 0 0 0 ∧
      (nsStageSaddleMatrix hmesh ![u_nz] ![p_nz] backwardEulerTableau 1 1 0 *ᵥ
        Sum.elim (Function.uncurry (0 : Fin 1 → Fin 1 → ℝ))
          (Function.uncurry (0 : Fin 1 → Fin 1 → ℝ)) = 0) ∧
      (∃! p₀ : zeroMeanScalarSubmodule hmesh 1, (p₀ : ConformingScalarFE hmesh 1) ≠ 0 ∧
        ∀ q : ConformingScalarFE hmesh 1,
          pressureGradInner hmesh 1 p₀ q = forceGradForm hmesh 1 F₀ q) := by
  have hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
  let u_nz := courantHatVec2Zero 1 (le_refl 1)
  let p_nz := unitSquareZeroMeanLinearPressure 2 (by norm_num) 1 (le_refl 1)
  let F₀ := (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM p_nz)).toLp
    (piecewiseGrad (ConformingFE.toSubmoduleLM p_nz))
  have hu_ne : u_nz ≠ 0 := courantHatVec2Zero_ne_zero 1 (le_refl 1)
  have hp_ne : p_nz ≠ 0 := unitSquareZeroMeanLinearPressure_ne_zero 2 (by norm_num) 1 (le_refl 1)
  have hv_norm : ‖u_nz (WithLp.toLp 2 ![1 / 2, 1 / 2])‖ = 1 := by
    have h0 : (u_nz (WithLp.toLp 2 ![1 / 2, 1 / 2])).ofLp 0 = 1 := by
      change (u_nz.coord 0) (WithLp.toLp 2 ![1 / 2, 1 / 2]) = 1
      rw [courantHatVec2Zero_coord_zero]; exact courantHatScalarFE_one_half 1 (le_refl 1)
    have h1 : (u_nz (WithLp.toLp 2 ![1 / 2, 1 / 2])).ofLp 1 = 0 := by
      change (u_nz.coord 1) (WithLp.toLp 2 ![1 / 2, 1 / 2]) = 0
      rw [courantHatVec2Zero_coord_one]; rfl
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h0, h1]; norm_num
  have hdelta_pos : 0 < lpsDelta u_nz (WithLp.toLp 2 ![1 / 2, 1 / 2]) 4 1 :=
    lpsDelta_pos_of_one_lt_peclet u_nz (WithLp.toLp 2 ![1 / 2, 1 / 2]) (by norm_num) one_pos
      (by rw [lpsPeclet, hv_norm]; norm_num)
  have hsaddle0 : nsStageSaddleMatrix hmesh ![u_nz] ![p_nz] backwardEulerTableau 1 1 0 *ᵥ
      Sum.elim (Function.uncurry (0 : Fin 1 → Fin 1 → ℝ))
        (Function.uncurry (0 : Fin 1 → Fin 1 → ℝ)) = 0 := by
    rw [show Sum.elim (Function.uncurry (0 : Fin 1 → Fin 1 → ℝ)) (Function.uncurry (0 : Fin 1 →
        Fin 1 → ℝ)) = 0 from by ext z; rcases z with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl, Matrix.mulVec_zero]
  have hppe : ∃! p₀ : zeroMeanScalarSubmodule hmesh 1, (p₀ : ConformingScalarFE hmesh 1) ≠ 0 ∧
      ∀ q : ConformingScalarFE hmesh 1,
        pressureGradInner hmesh 1 p₀ q = forceGradForm hmesh 1 F₀ q := by
    obtain ⟨p₀, hp₀_eq, hp₀_uniq⟩ :=
      existsUnique_weakInitialPressurePPE hmesh isPreconnected_unitSquareOpen 1 F₀
    have hp_sub : p₀ = ⟨p_nz, unitSquareZeroMeanLinearPressure_mem_zeroMean 2 (by norm_num) 1
        (le_refl 1)⟩ := (hp₀_uniq _ fun q ↦ by
      rw [pressureGradInner_def, forceGradForm_def]; refine integral_congr_ae ?_
      filter_upwards [(memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM p_nz)).coeFn_toLp]
        with x hx
      change ⟪piecewiseGrad (ConformingFE.toSubmoduleLM p_nz) x, q.grad x⟫ = ⟪F₀ x, q.grad x⟫
      rw [hx]).symm
    exact ⟨p₀, ⟨hp_sub ▸ hp_ne, hp₀_eq⟩, fun p' ⟨_, hp'⟩ ↦ hp₀_uniq p' hp'⟩
  exact ⟨unitSquareOpen, uniformTriMesh 2 (by norm_num), 2 + 2 * Real.sqrt 2, 1, hmesh,
    u_nz, p_nz, F₀, isPreconnected_unitSquareOpen,
    courantHatVec2Zero_mem_zeroOnFacets 1 (le_refl 1), hu_ne,
    gradNorm_courantHatVec2Zero_pos 1 (le_refl 1),
    unitSquareZeroMeanLinearPressure_mem_zeroMean 2 (by norm_num) 1 (le_refl 1), hp_ne,
    pressureGradNorm_unitSquareZeroMeanLinearPressure_pos 2 (by norm_num) 1 (le_refl 1),
    posDef_velMassMatrix hmesh (singleton_linearIndependent hu_ne),
    posDef_pressMassMatrix hmesh (singleton_linearIndependent hp_ne), hdelta_pos,
    posSemidef_lpsStabMatrix hmesh _ _ _ (fun _ ↦ hdelta_pos.le) u_nz ![u_nz],
    fun i ↦ by simp [rkStageAux_apply], fun i ↦ by simp [rkStageAux_apply], hsaddle0, hppe⟩

private noncomputable def witnessBubbleB : Euc[2] → ℝ :=
  fun x ↦ x.ofLp 0 * (1 - x.ofLp 0) * x.ofLp 1 * (1 - x.ofLp 1)

private noncomputable def witnessBubbleA : Euc[2] → ℝ :=
  fun x ↦ x.ofLp 0 * (1 - x.ofLp 0) * (x.ofLp 0 - 1 / 2) * x.ofLp 1 * (1 - x.ofLp 1)

private lemma witnessBubbleB_mem_poly5 : witnessBubbleB ∈ Module.polyFunSubmodule Euc[2] 5 := by
  let X0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let Y0 : MvPolynomial (Fin 2) ℝ := 1 + MvPolynomial.C (-1 : ℝ) * X0
  let Y1 : MvPolynomial (Fin 2) ℝ := 1 + MvPolynomial.C (-1 : ℝ) * X1
  have hX0 : X0.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 0).le
  have hX1 : X1.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 1).le
  have hY0 : Y0.totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX0)))
  have hY1 : Y1.totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX1)))
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨X0 * Y0 * X1 * Y1, ?_, fun x ↦ by
    simp [witnessBubbleB, X0, Y0, X1, Y1]; ring⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
    ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hX0 hY0)) hX1))
    hY1)).trans (by omega)

private lemma witnessBubbleA_mem_poly5 : witnessBubbleA ∈ Module.polyFunSubmodule Euc[2] 5 := by
  let X0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let Y0 : MvPolynomial (Fin 2) ℝ := 1 + MvPolynomial.C (-1 : ℝ) * X0
  let Y1 : MvPolynomial (Fin 2) ℝ := 1 + MvPolynomial.C (-1 : ℝ) * X1
  let Z0 : MvPolynomial (Fin 2) ℝ := X0 + MvPolynomial.C (-1 / 2 : ℝ)
  have hX0 : X0.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 0).le
  have hX1 : X1.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 1).le
  have hY0 : Y0.totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX0)))
  have hY1 : Y1.totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX1)))
  have hZ0 : Z0.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hX0 (by simp))
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨X0 * Y0 * Z0 * X1 * Y1, ?_, fun x ↦ by
    simp [witnessBubbleA, X0, Y0, Z0, X1, Y1]; ring⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
    ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hX0 hY0)) hZ0)) hX1)) hY1)

private lemma differentiable_witnessBubbleB : Differentiable ℝ witnessBubbleB := by
  have c0 : Differentiable ℝ (fun x : Euc[2] ↦ x.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable
  have c1 : Differentiable ℝ (fun x : Euc[2] ↦ x.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable
  exact ((c0.mul ((differentiable_const 1).sub c0)).mul c1).mul
    ((differentiable_const 1).sub c1)

private lemma differentiable_witnessBubbleA : Differentiable ℝ witnessBubbleA := by
  have c0 : Differentiable ℝ (fun x : Euc[2] ↦ x.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable
  have c1 : Differentiable ℝ (fun x : Euc[2] ↦ x.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable
  exact (((c0.mul ((differentiable_const 1).sub c0)).mul
    (c0.sub (differentiable_const (1 / 2)))).mul c1).mul ((differentiable_const 1).sub c1)

private lemma gradient_ofLp_eq_of_hasDerivAt {f : Euc[2] → ℝ} (hf : Differentiable ℝ f)
    {x : Euc[2]} {c : Fin 2} {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single c (1 : ℝ))) d 0) :
    (gradient f x).ofLp c = d := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single c (1 : ℝ))
      (EuclideanSpace.single c (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single c (1 : ℝ))).const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single c (1 : ℝ)))
      (fderiv ℝ f x (EuclideanSpace.single c (1 : ℝ))) 0 := by
    have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single c (1 : ℝ)) := by
      simpa using (hf x).hasFDerivAt
    exact hfx.comp_hasDerivAt 0 hline
  rw [← hcomp.unique hd, ← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul,
    conj_trivial]

private lemma gradient_witnessBubbleB_zero (x : Euc[2]) :
    (gradient witnessBubbleB x).ofLp 0 = (1 - 2 * x.ofLp 0) * (x.ofLp 1 * (1 - x.ofLp 1)) := by
  refine gradient_ofLp_eq_of_hasDerivAt differentiable_witnessBubbleB ?_
  rw [show (fun s : ℝ ↦ witnessBubbleB (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      fun s : ℝ ↦ ((x.ofLp 0 + s) * (1 + -(x.ofLp 0 + s))) * (x.ofLp 1 * (1 - x.ofLp 1)) from
      funext fun s ↦ by simp [witnessBubbleB]; ring]
  have hu : HasDerivAt (fun s : ℝ ↦ x.ofLp 0 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
  exact ((hu.fun_mul (hu.neg.const_add (1 : ℝ))).mul_const
    (x.ofLp 1 * (1 - x.ofLp 1))).congr_deriv (by dsimp only [Pi.neg_apply, id_eq]; ring)

private lemma gradient_witnessBubbleB_one (x : Euc[2]) :
    (gradient witnessBubbleB x).ofLp 1 = (x.ofLp 0 * (1 - x.ofLp 0)) * (1 - 2 * x.ofLp 1) := by
  refine gradient_ofLp_eq_of_hasDerivAt differentiable_witnessBubbleB ?_
  rw [show (fun s : ℝ ↦ witnessBubbleB (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
      fun s : ℝ ↦ (x.ofLp 0 * (1 - x.ofLp 0)) * ((x.ofLp 1 + s) * (1 + -(x.ofLp 1 + s))) from
      funext fun s ↦ by simp [witnessBubbleB]; ring]
  have hu : HasDerivAt (fun s : ℝ ↦ x.ofLp 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
  exact ((hu.fun_mul (hu.neg.const_add (1 : ℝ))).const_mul
    (x.ofLp 0 * (1 - x.ofLp 0))).congr_deriv (by dsimp only [Pi.neg_apply, id_eq]; ring)

private lemma gradient_witnessBubbleA_zero (x : Euc[2]) :
    (gradient witnessBubbleA x).ofLp 0 =
      (-3 * x.ofLp 0 ^ 2 + 3 * x.ofLp 0 - 1 / 2) * (x.ofLp 1 * (1 - x.ofLp 1)) := by
  refine gradient_ofLp_eq_of_hasDerivAt differentiable_witnessBubbleA ?_
  rw [show (fun s : ℝ ↦ witnessBubbleA (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      fun s : ℝ ↦ ((x.ofLp 0 + s) * (1 + -(x.ofLp 0 + s)) * (x.ofLp 0 + s - 1 / 2)) *
        (x.ofLp 1 * (1 - x.ofLp 1)) from funext fun s ↦ by simp [witnessBubbleA]; ring]
  have hu : HasDerivAt (fun s : ℝ ↦ x.ofLp 0 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
  exact (((hu.fun_mul (hu.neg.const_add (1 : ℝ))).fun_mul (hu.sub_const (1 / 2))).mul_const
    (x.ofLp 1 * (1 - x.ofLp 1))).congr_deriv (by dsimp only [Pi.neg_apply, id_eq]; ring)

private lemma gradient_witnessBubbleA_one (x : Euc[2]) :
    (gradient witnessBubbleA x).ofLp 1 =
      (x.ofLp 0 * (1 - x.ofLp 0) * (x.ofLp 0 - 1 / 2)) * (1 - 2 * x.ofLp 1) := by
  refine gradient_ofLp_eq_of_hasDerivAt differentiable_witnessBubbleA ?_
  rw [show (fun s : ℝ ↦ witnessBubbleA (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
      fun s : ℝ ↦ (x.ofLp 0 * (1 - x.ofLp 0) * (x.ofLp 0 - 1 / 2)) *
        ((x.ofLp 1 + s) * (1 + -(x.ofLp 1 + s))) from
      funext fun s ↦ by simp [witnessBubbleA]; ring]
  have hu : HasDerivAt (fun s : ℝ ↦ x.ofLp 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
  exact ((hu.fun_mul (hu.neg.const_add (1 : ℝ))).const_mul
    (x.ofLp 0 * (1 - x.ofLp 0) * (x.ofLp 0 - 1 / 2))).congr_deriv
    (by dsimp only [Pi.neg_apply, id_eq]; ring)

private lemma setIntegral_unitSquareOpen_sep (f g : ℝ → ℝ) :
    ∫ x in unitSquareOpen, f (x.ofLp 0) * g (x.ofLp 1) ∂(volume : Measure Euc[2]) =
      (∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, g t) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he_mp : MeasurePreserving e (volume : Measure Euc[2]) (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : e ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) = unitSquareOpen := by
    ext x; simp [e]
  have hpush : ∫ x in e ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1),
      (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (e x) ∂(volume : Measure Euc[2]) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f p.1 * g p.2 ∂(volume.prod volume) :=
    he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun p : ℝ × ℝ ↦ f p.1 * g p.2) _
  rw [show ∫ x in unitSquareOpen, f (x.ofLp 0) * g (x.ofLp 1) ∂(volume : Measure Euc[2]) =
      ∫ x in e ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1),
        (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (e x) ∂(volume : Measure Euc[2]) by
      rw [hpre]; rfl,
    hpush, setIntegral_prod_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]

private lemma setIntegral_unitSquareOpen_eq_of_ae_closedInterior {F G : Euc[2] → ℝ}
    (hF : IntegrableOn F unitSquareOpen volume) (hG : Continuous G)
    (hae : ∀ T ∈ uniformTriMesh 2 (by norm_num), F =ᵐ[volume.restrict T.closedInterior] G) :
    ∫ x in unitSquareOpen, F x = ∫ x in unitSquareOpen, G x := by
  have hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
  have hGint : IntegrableOn G unitSquareOpen volume :=
    (hG.continuousOn.integrableOn_compact isCompact_unitSquareClosed).mono_set
      (by rw [← closure_unitSquareOpen]; exact subset_closure)
  rw [hmesh.setIntegral_eq_sum_closedInterior hF, hmesh.setIntegral_eq_sum_closedInterior hGint]
  exact Finset.sum_congr rfl fun T hT ↦ integral_congr_ae (hae T hT)

private lemma ii01 {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
  hf.intervalIntegrable 0 1

private lemma intervalIntegral_b1_sq_deriv :
    ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 2 * (1 - 2 * t) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * (s * (1 + -s)) ^ 3)
        ((t * (1 - t)) ^ 2 * (1 - 2 * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (1 + -s)) (1 - 2 * t) t :=
      ((hasDerivAt_id t).fun_mul ((hasDerivAt_id t).neg.const_add (1 : ℝ))).congr_deriv
        (by dsimp only [Pi.neg_apply, id_eq]; ring)
    exact ((h1.fun_pow 3).const_mul (1 / 3 : ℝ)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii01 (by continuity))]; norm_num

private lemma intervalIntegral_a0_sq_deriv :
    ∫ t in (0 : ℝ)..1, (t * (1 - t) * (t - 1 / 2)) ^ 2 * (-3 * t ^ 2 + 3 * t - 1 / 2) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * (s * (1 + -s) * (s - 1 / 2)) ^ 3)
        ((t * (1 - t) * (t - 1 / 2)) ^ 2 * (-3 * t ^ 2 + 3 * t - 1 / 2)) t := fun t _ ↦ by
    have hb : HasDerivAt (fun s : ℝ ↦ s * (1 + -s)) (1 - 2 * t) t :=
      ((hasDerivAt_id t).fun_mul ((hasDerivAt_id t).neg.const_add (1 : ℝ))).congr_deriv
        (by dsimp only [Pi.neg_apply, id_eq]; ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (1 + -s) * (s - 1 / 2))
        (-3 * t ^ 2 + 3 * t - 1 / 2) t :=
      (hb.fun_mul ((hasDerivAt_id t).sub_const (1 / 2))).congr_deriv
        (by dsimp only [Pi.neg_apply, id_eq]; ring)
    exact ((h1.fun_pow 3).const_mul (1 / 3 : ℝ)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii01 (by continuity))]; norm_num

private lemma intervalIntegral_u1_x0 :
    ∫ t in (0 : ℝ)..1, (1 - 2 * t) * (t - 1 / 2) = -1 / 6 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (-2 / 3 : ℝ) * s ^ 3 + s ^ 2 - (1 / 2 : ℝ) * s)
        ((1 - 2 * t) * (t - 1 / 2)) t := fun t _ ↦
    ((((hasDerivAt_pow 3 t).const_mul (-2 / 3 : ℝ)).add (hasDerivAt_pow 2 t)).sub
      ((hasDerivAt_id t).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii01 (by continuity))]; norm_num

private lemma intervalIntegral_b_x : ∫ t in (0 : ℝ)..1, t * (1 - t) = 1 / 6 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 - (1 / 3 : ℝ) * s ^ 3) (t * (1 - t)) t :=
    fun t _ ↦
      (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_pow 3 t).const_mul (1 / 3 : ℝ))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii01 (by continuity))]; norm_num

private lemma intervalIntegral_u2_x0 :
    ∫ t in (0 : ℝ)..1, (-3 * t ^ 2 + 3 * t - 1 / 2) * (t - 1 / 2) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (-3 / 4 : ℝ) * s ^ 4 + (3 / 2 : ℝ) * s ^ 3 - s ^ 2 +
        (1 / 4 : ℝ) * s) ((-3 * t ^ 2 + 3 * t - 1 / 2) * (t - 1 / 2)) t := fun t _ ↦
    (((((hasDerivAt_pow 4 t).const_mul (-3 / 4 : ℝ)).add
      ((hasDerivAt_pow 3 t).const_mul (3 / 2 : ℝ))).sub (hasDerivAt_pow 2 t)).add
      ((hasDerivAt_id t).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii01 (by continuity))]; norm_num

private lemma intervalIntegral_one_sub_two : ∫ t in (0 : ℝ)..1, 1 - 2 * t = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t) t :=
    fun t _ ↦ ((hasDerivAt_id t).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii01 (by continuity))]; norm_num

private lemma intervalIntegral_t3_x0 :
    ∫ t in (0 : ℝ)..1, (t * (1 - t) * (t - 1 / 2)) * (t * (1 - t)) * (1 - 2 * t) = -1 / 420 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (-2 / 7 : ℝ) * s ^ 7 + s ^ 6 - (13 / 10 : ℝ) * s ^ 5 +
        (3 / 4 : ℝ) * s ^ 4 - (1 / 6 : ℝ) * s ^ 3)
        ((t * (1 - t) * (t - 1 / 2)) * (t * (1 - t)) * (1 - 2 * t)) t := fun t _ ↦
    ((((((hasDerivAt_pow 7 t).const_mul (-2 / 7 : ℝ)).add (hasDerivAt_pow 6 t)).sub
      ((hasDerivAt_pow 5 t).const_mul (13 / 10 : ℝ))).add
      ((hasDerivAt_pow 4 t).const_mul (3 / 4 : ℝ))).sub
      ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii01 (by continuity))]; norm_num

private lemma intervalIntegral_b_cube : ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 3 = 1 / 140 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 4 - (3 / 5 : ℝ) * s ^ 5 +
        (1 / 2 : ℝ) * s ^ 6 - (1 / 7 : ℝ) * s ^ 7) ((t * (1 - t)) ^ 3) t := fun t _ ↦
    (((((hasDerivAt_pow 4 t).const_mul (1 / 4 : ℝ)).sub
      ((hasDerivAt_pow 5 t).const_mul (3 / 5 : ℝ))).add
      ((hasDerivAt_pow 6 t).const_mul (1 / 2 : ℝ))).sub
      ((hasDerivAt_pow 7 t).const_mul (1 / 7 : ℝ))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii01 (by continuity))]; norm_num

private lemma witness_hmesh :
    IsConformingMesh unitSquareOpen (uniformTriMesh 2 (by norm_num)) (2 + 2 * Real.sqrt 2) 1 :=
  isConformingMesh_uniformTriMesh 2 (by norm_num)

private noncomputable def witnessBFE : ConformingScalarFE witness_hmesh 5 :=
  toConformingScalarFE witness_hmesh
    ⟨witnessBubbleB, (continuous_of_mem_polyFunSubmodule witnessBubbleB_mem_poly5).continuousOn,
      fun _ _ ↦ ⟨witnessBubbleB, witnessBubbleB_mem_poly5, Set.eqOn_refl _ _⟩⟩

private noncomputable def witnessAFE : ConformingScalarFE witness_hmesh 5 :=
  toConformingScalarFE witness_hmesh
    ⟨witnessBubbleA, (continuous_of_mem_polyFunSubmodule witnessBubbleA_mem_poly5).continuousOn,
      fun _ _ ↦ ⟨witnessBubbleA, witnessBubbleA_mem_poly5, Set.eqOn_refl _ _⟩⟩

private noncomputable def witnessU1 : ConformingVecFE witness_hmesh 5 :=
  ConformingFE.coordEquiv.symm ![witnessBFE, 0]

private noncomputable def witnessU2 : ConformingVecFE witness_hmesh 5 :=
  ConformingFE.coordEquiv.symm ![witnessAFE, witnessBFE]

private noncomputable def witnessP : ConformingScalarFE witness_hmesh 1 :=
  unitSquareZeroMeanLinearPressure 2 (by norm_num) 1 (le_refl 1)

private lemma witnessU1_coord_zero : witnessU1.coord 0 = witnessBFE := by ext x; rfl
private lemma witnessU1_coord_one : witnessU1.coord 1 = 0 := by ext x; rfl
private lemma witnessU2_coord_zero : witnessU2.coord 0 = witnessAFE := by ext x; rfl
private lemma witnessU2_coord_one : witnessU2.coord 1 = witnessBFE := by ext x; rfl

private lemma witnessBFE_hae_grad : ∀ T ∈ uniformTriMesh 2 (by norm_num),
    (fun x ↦ ConformingFE.grad witnessBFE x) =ᵐ[volume.restrict T.closedInterior]
      gradient witnessBubbleB := fun T hT ↦ by
  let bPoly : Module.polyFunSubmodule Euc[2] 5 := ⟨witnessBubbleB, witnessBubbleB_mem_poly5⟩
  have hrep : localPolyRep hT (ConformingFE.toSubmoduleLM witnessBFE) = bPoly :=
    localPolyRep_eq_of_eqOn hT fun x hx ↦
      toConformingScalarFE_apply_of_mem_closure witness_hmesh _
        (witness_hmesh.closedInterior_subset_closure hT hx)
  filter_upwards [witness_hmesh.piecewiseGrad_ae_eq_on_closedInterior hT
    (ConformingFE.toSubmoduleLM witnessBFE)] with x hx
  change piecewiseGrad (ConformingFE.toSubmoduleLM witnessBFE) x = _
  rw [hx, hrep]

private lemma witnessAFE_hae_grad : ∀ T ∈ uniformTriMesh 2 (by norm_num),
    (fun x ↦ ConformingFE.grad witnessAFE x) =ᵐ[volume.restrict T.closedInterior]
      gradient witnessBubbleA := fun T hT ↦ by
  let aPoly : Module.polyFunSubmodule Euc[2] 5 := ⟨witnessBubbleA, witnessBubbleA_mem_poly5⟩
  have hrep : localPolyRep hT (ConformingFE.toSubmoduleLM witnessAFE) = aPoly :=
    localPolyRep_eq_of_eqOn hT fun x hx ↦
      toConformingScalarFE_apply_of_mem_closure witness_hmesh _
        (witness_hmesh.closedInterior_subset_closure hT hx)
  filter_upwards [witness_hmesh.piecewiseGrad_ae_eq_on_closedInterior hT
    (ConformingFE.toSubmoduleLM witnessAFE)] with x hx
  change piecewiseGrad (ConformingFE.toSubmoduleLM witnessAFE) x = _
  rw [hx, hrep]

private lemma witnessP_ae : ∀ T ∈ uniformTriMesh 2 (by norm_num),
    (fun x ↦ witnessP x) =ᵐ[volume.restrict T.closedInterior] fun x ↦ x.ofLp 0 - 1 / 2 :=
  fun T hT ↦ (ae_restrict_iff' (isClosed_closedInterior T).measurableSet).mpr (.of_forall
    fun _ hx ↦ toConformingScalarFE_apply_of_mem_closure witness_hmesh _
      (witness_hmesh.closedInterior_subset_closure hT hx))

private lemma witnessBFE_ae : ∀ T ∈ uniformTriMesh 2 (by norm_num),
    (fun x ↦ witnessBFE x) =ᵐ[volume.restrict T.closedInterior] witnessBubbleB :=
  fun T hT ↦ (ae_restrict_iff' (isClosed_closedInterior T).measurableSet).mpr (.of_forall
    fun _ hx ↦ toConformingScalarFE_apply_of_mem_closure witness_hmesh _
      (witness_hmesh.closedInterior_subset_closure hT hx))

private lemma witnessAFE_ae : ∀ T ∈ uniformTriMesh 2 (by norm_num),
    (fun x ↦ witnessAFE x) =ᵐ[volume.restrict T.closedInterior] witnessBubbleA :=
  fun T hT ↦ (ae_restrict_iff' (isClosed_closedInterior T).measurableSet).mpr (.of_forall
    fun _ hx ↦ toConformingScalarFE_apply_of_mem_closure witness_hmesh _
      (witness_hmesh.closedInterior_subset_closure hT hx))

private lemma continuous_euc_coord (c : Fin 2) :
    Continuous (fun x : Euc[2] ↦ x.ofLp c) :=
  (EuclideanSpace.proj (𝕜 := ℝ) c).continuous

private lemma integrableOn_unitSquareOpen_of_continuous {F : Euc[2] → ℝ} (hF : Continuous F) :
    IntegrableOn F unitSquareOpen volume :=
  (hF.continuousOn.integrableOn_compact isCompact_unitSquareClosed).mono_set
    (by rw [← closure_unitSquareOpen]; exact subset_closure)

private lemma witness_div_u1 : nsDivForm witness_hmesh 5 1 witnessU1 witnessP = 1 / 36 := by
  have hc0 : ∀ x : Euc[2], witnessU1.compGrad 1 x = 0 := fun x ↦ by
    have hz : piecewiseGrad (ConformingFE.toSubmoduleLM (witnessU1.coord 1)) = 0 := by
      rw [witnessU1_coord_one, map_zero, map_zero]
    change piecewiseGrad (ConformingFE.toSubmoduleLM (witnessU1.coord 1)) x = 0
    rw [hz, Pi.zero_apply]
  have c0 := continuous_euc_coord 0
  have c1 := continuous_euc_coord 1
  have hcont : Continuous fun x : Euc[2] ↦
      ((1 - 2 * x.ofLp 0) * (x.ofLp 0 - 1 / 2)) * (x.ofLp 1 * (1 - x.ofLp 1)) :=
    ((continuous_const.sub (continuous_const.mul c0)).mul
      (c0.sub continuous_const)).mul (c1.mul (continuous_const.sub c1))
  rw [nsDivForm_eq_neg_integral]
  have hsep := setIntegral_unitSquareOpen_eq_of_ae_closedInterior
    (integrableOn_mul_of_memLp (memLp_vecFE_div witness_hmesh witnessU1)
      (memLp_scalarFE_value witness_hmesh witnessP))
    hcont fun T hT ↦ by
      filter_upwards [witnessBFE_hae_grad T hT, witnessP_ae T hT] with x hgb hpx
      rw [ConformingFE.div_apply, Fin.sum_univ_two, hc0, PiLp.zero_apply, add_zero]
      change (ConformingFE.grad (witnessU1.coord 0) x).ofLp 0 * witnessP x = _
      rw [witnessU1_coord_zero, hgb, hpx, gradient_witnessBubbleB_zero]; ring
  rw [hsep, setIntegral_unitSquareOpen_sep (fun t ↦ (1 - 2 * t) * (t - 1 / 2))
    (fun t ↦ t * (1 - t)), intervalIntegral_u1_x0, intervalIntegral_b_x]
  norm_num

private lemma witness_div_u2 : nsDivForm witness_hmesh 5 1 witnessU2 witnessP = 0 := by
  let g₁ : Euc[2] → ℝ := fun x ↦
    ((-3 * x.ofLp 0 ^ 2 + 3 * x.ofLp 0 - 1 / 2) * (x.ofLp 0 - 1 / 2)) *
      (x.ofLp 1 * (1 - x.ofLp 1))
  let g₂ : Euc[2] → ℝ := fun x ↦
    (x.ofLp 0 * (1 - x.ofLp 0) * (x.ofLp 0 - 1 / 2)) * (1 - 2 * x.ofLp 1)
  have c0 := continuous_euc_coord 0
  have c1 := continuous_euc_coord 1
  have hg₁_cont : Continuous g₁ :=
    ((((continuous_const.mul (c0.pow 2)).add (continuous_const.mul c0)).sub
      continuous_const).mul (c0.sub continuous_const)).mul
      (c1.mul (continuous_const.sub c1))
  have hg₂_cont : Continuous g₂ :=
    ((c0.mul (continuous_const.sub c0)).mul (c0.sub continuous_const)).mul
      (continuous_const.sub (continuous_const.mul c1))
  rw [nsDivForm_eq_neg_integral]
  have hsep := setIntegral_unitSquareOpen_eq_of_ae_closedInterior
    (integrableOn_mul_of_memLp (memLp_vecFE_div witness_hmesh witnessU2)
      (memLp_scalarFE_value witness_hmesh witnessP))
    (show Continuous fun x ↦ g₁ x + g₂ x from hg₁_cont.add hg₂_cont) fun T hT ↦ by
      filter_upwards [witnessAFE_hae_grad T hT, witnessBFE_hae_grad T hT,
        witnessP_ae T hT] with x hga hgb hpx
      rw [ConformingFE.div_apply, Fin.sum_univ_two]
      change ((ConformingFE.grad (witnessU2.coord 0) x).ofLp 0 +
        (ConformingFE.grad (witnessU2.coord 1) x).ofLp 1) * witnessP x = _
      rw [witnessU2_coord_zero, witnessU2_coord_one, hga, hgb, hpx,
        gradient_witnessBubbleA_zero, gradient_witnessBubbleB_one]
      dsimp only [g₁, g₂]; ring
  rw [hsep, integral_add (integrableOn_unitSquareOpen_of_continuous hg₁_cont)
    (integrableOn_unitSquareOpen_of_continuous hg₂_cont)]
  have hi1 : ∫ x in unitSquareOpen, g₁ x = 0 := by
    dsimp only [g₁]
    rw [setIntegral_unitSquareOpen_sep
        (fun t ↦ (-3 * t ^ 2 + 3 * t - 1 / 2) * (t - 1 / 2)) (fun t ↦ t * (1 - t)),
      intervalIntegral_u2_x0, zero_mul]
  have hi2 : ∫ x in unitSquareOpen, g₂ x = 0 := by
    dsimp only [g₂]
    rw [setIntegral_unitSquareOpen_sep
        (fun t ↦ t * (1 - t) * (t - 1 / 2)) (fun t ↦ 1 - 2 * t),
      intervalIntegral_one_sub_two, mul_zero]
  rw [hi1, hi2, add_zero, neg_zero]

private lemma witness_conv_u2 :
    convectiveFormNS witness_hmesh 5 witnessU2 witnessU2 witnessU2 = -1 / 58800 := by
  let t1 : Euc[2] → ℝ := fun x ↦
    ((x.ofLp 0 * (1 - x.ofLp 0) * (x.ofLp 0 - 1 / 2)) ^ 2 *
      (-3 * x.ofLp 0 ^ 2 + 3 * x.ofLp 0 - 1 / 2)) * (x.ofLp 1 * (1 - x.ofLp 1)) ^ 3
  let t2 : Euc[2] → ℝ := fun x ↦
    ((x.ofLp 0 * (1 - x.ofLp 0) * (x.ofLp 0 - 1 / 2)) ^ 2 * (x.ofLp 0 * (1 - x.ofLp 0))) *
      ((x.ofLp 1 * (1 - x.ofLp 1)) ^ 2 * (1 - 2 * x.ofLp 1))
  let t3 : Euc[2] → ℝ := fun x ↦
    ((x.ofLp 0 * (1 - x.ofLp 0) * (x.ofLp 0 - 1 / 2)) * (x.ofLp 0 * (1 - x.ofLp 0)) *
      (1 - 2 * x.ofLp 0)) * (x.ofLp 1 * (1 - x.ofLp 1)) ^ 3
  let t4 : Euc[2] → ℝ := fun x ↦
    (x.ofLp 0 * (1 - x.ofLp 0)) ^ 3 * ((x.ofLp 1 * (1 - x.ofLp 1)) ^ 2 * (1 - 2 * x.ofLp 1))
  have c0 := continuous_euc_coord 0
  have c1 := continuous_euc_coord 1
  have ha0 : Continuous fun x : Euc[2] ↦ x.ofLp 0 * (1 - x.ofLp 0) * (x.ofLp 0 - 1 / 2) :=
    (c0.mul (continuous_const.sub c0)).mul (c0.sub continuous_const)
  have hb0 : Continuous fun x : Euc[2] ↦ x.ofLp 0 * (1 - x.ofLp 0) :=
    c0.mul (continuous_const.sub c0)
  have hb1 : Continuous fun x : Euc[2] ↦ x.ofLp 1 * (1 - x.ofLp 1) :=
    c1.mul (continuous_const.sub c1)
  have ha0d : Continuous fun x : Euc[2] ↦ -3 * x.ofLp 0 ^ 2 + 3 * x.ofLp 0 - 1 / 2 :=
    ((continuous_const.mul (c0.pow 2)).add (continuous_const.mul c0)).sub continuous_const
  have hb0d : Continuous fun x : Euc[2] ↦ 1 - 2 * x.ofLp 0 :=
    continuous_const.sub (continuous_const.mul c0)
  have hb1d : Continuous fun x : Euc[2] ↦ 1 - 2 * x.ofLp 1 :=
    continuous_const.sub (continuous_const.mul c1)
  have ht1_cont : Continuous t1 := ((ha0.pow 2).mul ha0d).mul (hb1.pow 3)
  have ht2_cont : Continuous t2 := ((ha0.pow 2).mul hb0).mul ((hb1.pow 2).mul hb1d)
  have ht3_cont : Continuous t3 := ((ha0.mul hb0).mul hb0d).mul (hb1.pow 3)
  have ht4_cont : Continuous t4 := (hb0.pow 3).mul ((hb1.pow 2).mul hb1d)
  have hsep := setIntegral_unitSquareOpen_eq_of_ae_closedInterior
    (integrableOn_convectiveNS_lps witness_hmesh witnessU2 witnessU2 witnessU2)
    (show Continuous fun x ↦ t1 x + t2 x + t3 x + t4 x from
      ((ht1_cont.add ht2_cont).add ht3_cont).add ht4_cont) fun T hT ↦ by
      filter_upwards [witnessAFE_hae_grad T hT, witnessBFE_hae_grad T hT, witnessAFE_ae T hT,
        witnessBFE_ae T hT] with x hga hgb ha hb
      rw [Fin.sum_univ_two, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
        Fin.sum_univ_two]
      change ((ConformingFE.grad (witnessU2.coord 0) x).ofLp 0 * witnessU2.coord 0 x +
          (ConformingFE.grad (witnessU2.coord 0) x).ofLp 1 * witnessU2.coord 1 x) *
            witnessU2.coord 0 x +
        ((ConformingFE.grad (witnessU2.coord 1) x).ofLp 0 * witnessU2.coord 0 x +
          (ConformingFE.grad (witnessU2.coord 1) x).ofLp 1 * witnessU2.coord 1 x) *
            witnessU2.coord 1 x = _
      rw [witnessU2_coord_zero, witnessU2_coord_one, hga, hgb, ha, hb,
        gradient_witnessBubbleA_zero, gradient_witnessBubbleA_one,
        gradient_witnessBubbleB_zero, gradient_witnessBubbleB_one]
      dsimp only [t1, t2, t3, t4, witnessBubbleA, witnessBubbleB]; ring
  have ht1_int := integrableOn_unitSquareOpen_of_continuous ht1_cont
  have ht2_int := integrableOn_unitSquareOpen_of_continuous ht2_cont
  have ht3_int := integrableOn_unitSquareOpen_of_continuous ht3_cont
  have ht4_int := integrableOn_unitSquareOpen_of_continuous ht4_cont
  have ht12_int : IntegrableOn (fun x ↦ t1 x + t2 x) unitSquareOpen volume := ht1_int.add ht2_int
  have ht123_int : IntegrableOn (fun x ↦ t1 x + t2 x + t3 x) unitSquareOpen volume :=
    ht12_int.add ht3_int
  rw [convectiveFormNS_def, hsep, integral_add ht123_int ht4_int, integral_add ht12_int ht3_int,
    integral_add ht1_int ht2_int]
  have hI1 : ∫ x in unitSquareOpen, t1 x = 0 := by
    dsimp only [t1]
    rw [setIntegral_unitSquareOpen_sep
        (fun t ↦ (t * (1 - t) * (t - 1 / 2)) ^ 2 * (-3 * t ^ 2 + 3 * t - 1 / 2))
        (fun t ↦ (t * (1 - t)) ^ 3),
      intervalIntegral_a0_sq_deriv, zero_mul]
  have hI2 : ∫ x in unitSquareOpen, t2 x = 0 := by
    dsimp only [t2]
    rw [setIntegral_unitSquareOpen_sep
        (fun t ↦ (t * (1 - t) * (t - 1 / 2)) ^ 2 * (t * (1 - t)))
        (fun t ↦ (t * (1 - t)) ^ 2 * (1 - 2 * t)),
      intervalIntegral_b1_sq_deriv, mul_zero]
  have hI4 : ∫ x in unitSquareOpen, t4 x = 0 := by
    dsimp only [t4]
    rw [setIntegral_unitSquareOpen_sep (fun t ↦ (t * (1 - t)) ^ 3)
        (fun t ↦ (t * (1 - t)) ^ 2 * (1 - 2 * t)),
      intervalIntegral_b1_sq_deriv, mul_zero]
  have hI3 : ∫ x in unitSquareOpen, t3 x = -1 / 58800 := by
    dsimp only [t3]
    rw [setIntegral_unitSquareOpen_sep
        (fun t ↦ (t * (1 - t) * (t - 1 / 2)) * (t * (1 - t)) * (1 - 2 * t))
        (fun t ↦ (t * (1 - t)) ^ 3),
      intervalIntegral_t3_x0, intervalIntegral_b_cube]
    norm_num
  rw [hI1, hI2, hI3, hI4]; norm_num

private lemma witness_dirichlet :
    ∀ j : Fin 2, ![witnessU1, witnessU2] j ∈ zeroOnFacetsVecSubmodule witness_hmesh 5
      (boundaryMeshFacets unitSquareOpen (uniformTriMesh 2 (by norm_num))) := fun j ↦ by
  rw [mem_zeroOnFacetsVecSubmodule_allDirichlet_iff]
  intro x hx
  have hcl : x ∈ closure unitSquareOpen := frontier_subset_closure hx
  change x ∈ unitSquareBoundary at hx
  rw [mem_unitSquareBoundary_iff] at hx
  have hb0 : witnessBFE x = 0 := by
    rw [show witnessBFE x = witnessBubbleB x from
      toConformingScalarFE_apply_of_mem_closure witness_hmesh _ hcl]
    rcases hx.2 with h | h | h | h <;> simp [witnessBubbleB, h]
  have ha0 : witnessAFE x = 0 := by
    rw [show witnessAFE x = witnessBubbleA x from
      toConformingScalarFE_apply_of_mem_closure witness_hmesh _ hcl]
    rcases hx.2 with h | h | h | h <;> simp [witnessBubbleA, h]
  fin_cases j <;> ext c <;> fin_cases c <;>
    simp [← ConformingFE.coord_apply, witnessU1_coord_zero, witnessU1_coord_one,
      witnessU2_coord_zero, witnessU2_coord_one, hb0, ha0]

private lemma witness_linIndep_phi :
    LinearIndependent ℝ (![witnessU1, witnessU2] : Fin 2 → ConformingVecFE witness_hmesh 5) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let x₀ : Euc[2] := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hx₀ : x₀ ∈ closure unitSquareOpen := by
    rw [closure_unitSquareOpen, mem_unitSquareClosed_iff]; norm_num [x₀]
  have hb_mid : witnessBFE x₀ = 1 / 16 := by
    rw [show witnessBFE x₀ = witnessBubbleB x₀ from
      toConformingScalarFE_apply_of_mem_closure witness_hmesh _ hx₀]
    simp [witnessBubbleB, x₀]; norm_num
  have ha_mid : witnessAFE x₀ = 0 := by
    rw [show witnessAFE x₀ = witnessBubbleA x₀ from
      toConformingScalarFE_apply_of_mem_closure witness_hmesh _ hx₀]
    simp [witnessBubbleA, x₀]
  have hval0 := congrArg (fun u : ConformingVecFE witness_hmesh 5 ↦ (u x₀).ofLp 0) hc
  have hval1 := congrArg (fun u : ConformingVecFE witness_hmesh 5 ↦ (u x₀).ofLp 1) hc
  simp only [Fin.sum_univ_two, ConformingFE.coe_add, ConformingFE.coe_smul, Pi.add_apply,
    Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ConformingFE.coe_zero,
    Pi.zero_apply, PiLp.zero_apply, ← ConformingFE.coord_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, witnessU1_coord_zero, witnessU1_coord_one, witnessU2_coord_zero,
    witnessU2_coord_one, hb_mid, ha_mid] at hval0 hval1
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  intro j; fin_cases j <;> simp [hc0, hc1]

private lemma witness_infsup :
    ∃ β > (0 : ℝ), ∀ q ∈ Submodule.span ℝ (Set.range ![witnessP]),
      ∃ v ∈ Submodule.span ℝ (Set.range ![witnessU1, witnessU2]), v ≠ 0 ∧
        0 < gradNorm witness_hmesh 5 v ∧
        β * ‖q‖ * gradNorm witness_hmesh 5 v ≤ |nsDivForm witness_hmesh 5 1 v q| := by
  have hcs : |nsDivForm witness_hmesh 5 1 witnessU1 witnessP| ≤
      divNorm witness_hmesh 5 witnessU1 * ‖witnessP‖ := by
    let dL2 := (memLp_vecFE_div witness_hmesh witnessU1).toLp witnessU1.div
    let pL2 := (memLp_scalarFE_value witness_hmesh witnessP).toLp witnessP
    have hinner : ∫ x in unitSquareOpen, witnessU1.div x * witnessP x = ⟪dL2, pL2⟫ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(memLp_vecFE_div witness_hmesh witnessU1).coeFn_toLp,
        (memLp_scalarFE_value witness_hmesh witnessP).coeFn_toLp] with x hdx hpx
      rw [hdx, hpx]; simp [RCLike.inner_apply, conj_trivial, mul_comm]
    have hnd : ‖dL2‖ = divNorm witness_hmesh 5 witnessU1 := (sq_eq_sq₀ (norm_nonneg _)
      (divNorm_nonneg witness_hmesh witnessU1)).1 <| by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, divNorm_sq, divNormSq_def, divInner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_vecFE_div witness_hmesh witnessU1).coeFn_toLp] with x hdx
      rw [hdx]; rfl
    have hnp : ‖pL2‖ = ‖witnessP‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ConformingFE.norm_sq_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_scalarFE_value witness_hmesh witnessP).coeFn_toLp] with x hpx
      rw [hpx, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, sq]
    rw [nsDivForm_eq_neg_integral, abs_neg, hinner, ← hnd, ← hnp]
    exact abs_real_inner_le_norm dL2 pL2
  have hle_prod : (1 / 36 : ℝ) ≤ gradNorm witness_hmesh 5 witnessU1 * ‖witnessP‖ := by
    have h1 := hcs.trans (mul_le_mul_of_nonneg_right
      (divNorm_le_gradNorm_of_zeroOnFrontier witness_hmesh (witness_dirichlet 0)) (norm_nonneg _))
    rwa [witness_div_u1, abs_of_pos (by norm_num)] at h1
  have hu₁_grad_pos : 0 < gradNorm witness_hmesh 5 witnessU1 :=
    lt_of_le_of_ne (gradNorm_nonneg witness_hmesh witnessU1)
      fun h0 ↦ by rw [← h0, zero_mul] at hle_prod; linarith
  have hp_norm_pos : 0 < ‖witnessP‖ := lt_of_le_of_ne (norm_nonneg _)
    fun h0 ↦ by rw [← h0, mul_zero] at hle_prod; linarith
  have hu₁_ne : witnessU1 ≠ 0 := fun h0 ↦ by
    have hg := congrArg (gradNorm witness_hmesh 5) h0
    rw [gradNorm_zero] at hg
    exact hu₁_grad_pos.ne' hg
  refine ⟨(1 / 36 : ℝ) / (‖witnessP‖ * gradNorm witness_hmesh 5 witnessU1),
    by positivity, fun q hq ↦ ?_⟩
  have hrange : Set.range (![witnessP] : Fin 1 → ConformingScalarFE witness_hmesh 1) =
      {witnessP} := by
    ext y; simp
  rw [hrange, Submodule.mem_span_singleton] at hq
  rcases hq with ⟨c, rfl⟩
  refine ⟨witnessU1, Submodule.subset_span ⟨0, rfl⟩, hu₁_ne, hu₁_grad_pos, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, map_smul, smul_eq_mul, abs_mul, witness_div_u1,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 36)]
  have heq : (1 / 36 : ℝ) / (‖witnessP‖ * gradNorm witness_hmesh 5 witnessU1) *
      (|c| * ‖witnessP‖) * gradNorm witness_hmesh 5 witnessU1 = |c| * (1 / 36) := by
    field_simp [hp_norm_pos.ne', hu₁_grad_pos.ne']
  exact heq.le

/-- **Counterexample witness for the `arXiv:2506.04451v1` line 233 Newton RHS discrepancy**:
exhibits a non-degenerate inf--sup stable, homogeneous-Dirichlet velocity / zero-mean pressure
finite-element pair `(Φ, Ψ)` on `(0, 1)²` (`negDivMatrix` full row rank and continuous
`(H¹₀, L²)` discrete inf--sup stability) and a Backward Euler solution `(Y_u, 0)` to
`IsLinearizedNSStage` with `paperLinearizedRhsU` such that `(Y_u, Y_p')` fails `IsDiscreteNSStage`
for every pressure stage vector `Y_p'`. -/
theorem exists_paperLinearizedRhsU_ne_discreteFixedPoint :
    ∃ (Ω : Set Euc[2]) (mesh : Finset MeshSimplex[2]) (σ Q : ℝ)
      (hmesh : IsConformingMesh Ω mesh σ Q) (Φ : Fin 2 → ConformingVecFE hmesh 5)
      (Ψ : Fin 1 → ConformingScalarFE hmesh 1) (f_vec : Fin 1 → Fin 2 → ℝ)
      (Y_u : Fin 1 → Fin 2 → ℝ),
      IsPreconnected Ω ∧
      (∀ j : Fin 2, Φ j ∈ zeroOnFacetsVecSubmodule hmesh 5 (boundaryMeshFacets Ω mesh)) ∧
      LinearIndependent ℝ Φ ∧
      (∀ l : Fin 1, Ψ l ∈ zeroMeanScalarSubmodule hmesh 1) ∧
      LinearIndependent ℝ Ψ ∧
      (negDivMatrix hmesh Φ Ψ).HasFullRowRank ∧
      (∃ β > (0 : ℝ), ∀ q ∈ Submodule.span ℝ (Set.range Ψ),
        ∃ v ∈ Submodule.span ℝ (Set.range Φ), v ≠ 0 ∧ 0 < gradNorm hmesh 5 v ∧
          β * ‖q‖ * gradNorm hmesh 5 v ≤ |nsDivForm hmesh 5 1 v q|) ∧
      IsLinearizedNSStage hmesh Φ Ψ backwardEulerTableau 1 1
        (fun i ↦ ∑ j : Fin 2, rkStageAux backwardEulerTableau 1 0 Y_u i j • Φ j)
        (paperLinearizedRhsU hmesh Φ Ψ 1 f_vec 0 0
          (fun i ↦ rkStageAux backwardEulerTableau 1 0 Y_u i))
        (linearizedRhsP hmesh Φ Ψ 0) Y_u 0 ∧
      (∀ Y_p' : Fin 1 → Fin 1 → ℝ,
        ¬ IsDiscreteNSStage hmesh Φ Ψ backwardEulerTableau 1 1 f_vec 0 0 Y_u Y_p') := by
  let Φ : Fin 2 → ConformingVecFE witness_hmesh 5 := ![witnessU1, witnessU2]
  let Ψ : Fin 1 → ConformingScalarFE witness_hmesh 1 := ![witnessP]
  have hΨ_zm : ∀ l : Fin 1, Ψ l ∈ zeroMeanScalarSubmodule witness_hmesh 1 := fun l ↦ by
    rw [Fin.eq_zero l]
    exact unitSquareZeroMeanLinearPressure_mem_zeroMean 2 (by norm_num) 1 (le_refl 1)
  have hΨ_li : LinearIndependent ℝ Ψ :=
    singleton_linearIndependent (unitSquareZeroMeanLinearPressure_ne_zero 2 (by norm_num) 1
      (le_refl 1))
  have hB_rank : (negDivMatrix witness_hmesh Φ Ψ).HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y; refine ⟨![36 * y 0, 0], ?_⟩
    ext l; fin_cases l
    change (negDivMatrix witness_hmesh Φ Ψ *ᵥ ![36 * y 0, 0]) 0 = y 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, negDivMatrix_apply, Φ, Ψ,
      Matrix.cons_val_zero, Matrix.cons_val_one, witness_div_u1, witness_div_u2]
    ring
  let Y_u : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let f_vec : Fin 1 → Fin 2 → ℝ := fun i ↦
    velMassMatrix witness_hmesh Φ *ᵥ Y_u i +
      linearizedVelOpMatrix witness_hmesh Φ 1 witnessU2 *ᵥ Y_u i
  have hw_eq : ∀ i : Fin 1, (∑ j : Fin 2, rkStageAux backwardEulerTableau 1 0 Y_u i j • Φ j) =
      witnessU2 := fun _ ↦ by
    simp [rkStageAux_apply, Y_u, Φ]
  refine ⟨unitSquareOpen, uniformTriMesh 2 (by norm_num), 2 + 2 * Real.sqrt 2, 1, witness_hmesh,
    Φ, Ψ, f_vec, Y_u, isPreconnected_unitSquareOpen, witness_dirichlet, witness_linIndep_phi,
    hΨ_zm, hΨ_li, hB_rank, witness_infsup, fun i ↦ ?_, fun Y_p' hdisc ↦ ?_⟩
  · rw [Fin.eq_zero i, paperLinearizedRhsU_def, linearizedRhsP_def]
    simp only [Matrix.mulVec_zero, sub_zero, neg_zero, one_smul, Fin.sum_univ_one,
      backwardEulerTableau_matrix_apply, f_vec, hw_eq]
    refine ⟨by simp, ?_⟩
    ext l; fin_cases l
    change (negDivMatrix witness_hmesh Φ Ψ *ᵥ ![0, 1]) 0 = 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, negDivMatrix_apply, Φ, Ψ,
      Matrix.cons_val_zero, Matrix.cons_val_one, witness_div_u1, witness_div_u2]
    ring
  · rw [isDiscreteNSStage_iff] at hdisc
    have h0 := congrFun (hdisc 0).1 1
    have hYu_aux : rkStageAux backwardEulerTableau 1 0 Y_u 0 = Y_u 0 := by
      ext j; simp [rkStageAux_apply, Y_u]
    have hw_u : (∑ j : Fin 2, rkStageAux backwardEulerTableau 1 0 Y_u 0 j • Φ j) = witnessU2 := by
      rw [hYu_aux]; simp [Y_u, Φ]
    have hBt : ((negDivMatrix witness_hmesh Φ Ψ)ᵀ *ᵥ
        rkStageAux backwardEulerTableau 1 0 Y_p' 0) 1 = 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, negDivMatrix_apply]
      change nsDivForm witness_hmesh 5 1 witnessU2 witnessP * _ = 0
      rw [witness_div_u2, zero_mul]
    have hH : (convectionSecondMatrix witness_hmesh Φ witnessU2 *ᵥ Y_u 0) 1 =
        convectiveFormNS witness_hmesh 5 witnessU2 witnessU2 witnessU2 := by
      rw [mulVec_convectionSecondMatrix_apply]
      simp [Y_u, Φ]
    rw [hw_u, hYu_aux] at h0
    simp only [Pi.add_apply, Matrix.add_mulVec, one_smul] at h0
    rw [hBt, add_zero] at h0
    simp only [f_vec, Pi.add_apply, linearizedVelOpMatrix_def, Matrix.add_mulVec, one_smul,
      hH] at h0
    linarith [witness_conv_u2]
end NonVacuityAndErrataWitness

end Papers.arxiv_2506_04451
