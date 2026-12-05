module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen and Martin Schmoll,
   "Probabilistic frames and Wasserstein distances", arXiv:2501.02602 (2025-06-16),
   https://arxiv.org/abs/2501.02602. Original paper copyright (c) 2025 Dongwei Chen and
   Martin Schmoll, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2501_02602.MDualCouplings
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Push-Forward Transport Duals, One-Dimensional Phenomena, Non-Compactness, and Non-Closedness

Nonlinear $L^2$ push-forward transport duals, one-dimensional transport duals of Dirac point
masses, two-way non-push-forward transport-dual pairs, $W_2$-minimization by the canonical dual of
a point mass, attainment of arbitrary super-threshold second moments, $W_2$-non-compactness of
centered transport-dual fibers, and weak-star non-closedness of transport duals on
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Push-forward transport duals**: `MeasureTheory.dualPushforwardMap`,
  `MeasureTheory.IsPushforwardTransportDual`,
  `MeasureTheory.IsPushforwardTransportDual.mem_transportDuals`,
  `MeasureTheory.memLp_dualPushforwardMap`,
  `MeasureTheory.isMDualCoupling_graphPlan_dualPushforwardMap`,
  `MeasureTheory.dualPushforwardMap_mem_transportDuals`,
  `MeasureTheory.dualPushforwardMap_eq_self_of_isMDualCoupling`,
  `MeasureTheory.isPushforwardTransportDual_iff_exists_dualPushforwardMap`.
- **One-dimensional transport duals & non-push-forward pairs**:
  `MeasureTheory.dualPushforwardMap_const_one_dim`,
  `MeasureTheory.mem_transportDuals_dirac_iff_hasFiniteMoment`,
  `MeasureTheory.mem_transportDuals_dirac_iff`,
  `MeasureTheory.canonicalDual_dirac_one_dim`,
  `MeasureTheory.exists_eq_map_dirac_iff_eq_canonicalDual`,
  `MeasureTheory.isPushforwardTransportDual_dirac_iff_eq_canonicalDual`,
  `MeasureTheory.exists_transportDualPairs_neither_pushforward`.
- **One-dimensional $W_2$-optimality, prescribed moments, non-compactness & weak non-closedness**:
  `MeasureTheory.wassersteinEDist_dirac_canonicalDual_le`,
  `MeasureTheory.wassersteinEDist_dirac_eq_canonicalDual_iff`,
  `MeasureTheory.diracMomentDual`,
  `MeasureTheory.diracMomentDual_mem_transportDuals_and_moment`,
  `MeasureTheory.exists_mem_transportDuals_dirac_integral_norm_sq_eq`,
  `MeasureTheory.not_isCompact_transportDuals_wassersteinSpace`,
  `MeasureTheory.exists_disjoint_support_pushforward_transportDuals`,
  `MeasureTheory.diracSplitDualProba`,
  `MeasureTheory.diracSplitDualProba_tendsto_and_notMem`,
  `MeasureTheory.not_isClosed_transportDuals_probabilityMeasure`.

## Source correspondence

`Wasserstein2.tex` (`arXiv:2501.02602`, lines `228`, `1229–1370`):
- `1229–1249` (`\label{dual_push_forward}`): `dualPushforwardMap`, `IsPushforwardTransportDual`,
  `memLp_dualPushforwardMap`, `isMDualCoupling_graphPlan_dualPushforwardMap`,
  `dualPushforwardMap_eq_self_of_isMDualCoupling`,
  `isPushforwardTransportDual_iff_exists_dualPushforwardMap`.
- `228`, `1286–1370` (`\label{dual_push_forw}`, `\label{one_dim_transport_duals}`,
  `\label{non-compactness}`): `dualPushforwardMap_const_one_dim`,
  `mem_transportDuals_dirac_iff_hasFiniteMoment`, `mem_transportDuals_dirac_iff`,
  `canonicalDual_dirac_one_dim`, `exists_eq_map_dirac_iff_eq_canonicalDual`,
  `isPushforwardTransportDual_dirac_iff_eq_canonicalDual`,
  `exists_transportDualPairs_neither_pushforward`,
  `wassersteinEDist_dirac_canonicalDual_le`, `wassersteinEDist_dirac_eq_canonicalDual_iff`,
  `diracMomentDual`, `diracMomentDual_mem_transportDuals_and_moment`,
  `exists_mem_transportDuals_dirac_integral_norm_sq_eq`,
  `not_isCompact_transportDuals_wassersteinSpace`,
  `exists_disjoint_support_pushforward_transportDuals`,
  `diracSplitDualProba`, `diracSplitDualProba_tendsto_and_notMem`,
  `not_isClosed_transportDuals_probabilityMeasure`.

-/

@[expose] public section

noncomputable section

open Filter Matrix _root_.MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_02602

namespace MeasureTheory

/-! ### 1. Transport Duals Arising by Push-Forward -/

section PushforwardDuals
variable {n : ℕ}

private lemma hasFiniteMoment_two_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin n)} (hf : MemLp f 2 μ) :
    TauCeti.HasFiniteMoment 2 (μ.map f) := by
  refine TauCeti.hasFiniteMoment_def.mpr ⟨0, ?_⟩
  rw [memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable
    hf.aestronglyMeasurable.aemeasurable]
  exact (memLp_congr_eNorm (measurable_edist_right.comp_aemeasurable
    hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable hf.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])).mpr hf

/-- Nonlinear push-forward transport-dual map
`H(z) = S_μ⁻¹ z + h(z) - ∫ ⟪S_μ⁻¹ z, x⟫ h(x) dμ(x)` associated to `μ` and `h`. -/
def dualPushforwardMap (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (probFrameMatrix μ)⁻¹.toEuclideanLin z + h z -
    ∫ x, ⟪(probFrameMatrix μ)⁻¹.toEuclideanLin z, x⟫_ℝ • h x ∂μ

/-- Definitional equation for `MeasureTheory.dualPushforwardMap`. -/
theorem dualPushforwardMap_def (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    dualPushforwardMap μ h = fun z ↦
      (probFrameMatrix μ)⁻¹.toEuclideanLin z + h z -
        ∫ x, ⟪(probFrameMatrix μ)⁻¹.toEuclideanLin z, x⟫_ℝ • h x ∂μ := rfl

@[simp, grind =] theorem dualPushforwardMap_apply (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    dualPushforwardMap μ h z =
      (probFrameMatrix μ)⁻¹.toEuclideanLin z + h z -
        ∫ x, ⟪(probFrameMatrix μ)⁻¹.toEuclideanLin z, x⟫_ℝ • h x ∂μ := rfl

/-- `IsPushforwardTransportDual μ ν` states that `ν` arises from `μ` via an `L²(μ)` map `f` whose
deterministic graph plan `graphPlan f μ` is a transport-dual coupling of `μ` and `ν`. -/
def IsPushforwardTransportDual (μ ν : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    MemLp f 2 μ ∧ ν = μ.map f ∧ IsMDualCoupling 1 (TauCeti.graphPlan f μ) μ ν

/-- Definitional equation for `MeasureTheory.IsPushforwardTransportDual`. -/
theorem isPushforwardTransportDual_def (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    IsPushforwardTransportDual μ ν =
      (∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        MemLp f 2 μ ∧ ν = μ.map f ∧ IsMDualCoupling 1 (TauCeti.graphPlan f μ) μ ν) := rfl

@[simp, grind =] theorem isPushforwardTransportDual_iff
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    IsPushforwardTransportDual μ ν ↔
      ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        MemLp f 2 μ ∧ ν = μ.map f ∧ IsMDualCoupling 1 (TauCeti.graphPlan f μ) μ ν := Iff.rfl

/-- Every push-forward transport dual of `μ` belongs to `transportDuals μ`. -/
theorem IsPushforwardTransportDual.mem_transportDuals
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : IsPushforwardTransportDual μ ν) :
    ν ∈ transportDuals μ := by
  rcases h with ⟨f, -, -, hf⟩
  exact (mem_transportDuals_iff μ ν).mpr ((mem_mDualsOf_iff 1 μ ν).mpr
    ((mem_mDualPairs_iff 1 (μ, ν)).mpr ⟨TauCeti.graphPlan f μ, hf⟩))

private lemma integral_inner_smul_eq_crossSecondMomentMatrix
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hmom : TauCeti.HasFiniteMoment 2 μ)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : MemLp h 2 μ)
    (w : EuclideanSpace ℝ (Fin n)) :
    (∫ x, ⟪w, x⟫_ℝ • h x ∂μ) =
      (ProbabilityTheory.crossSecondMomentMatrix μ h id).toEuclideanLin w := by
  have hid : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 μ := hmom.memLp_id
  have hint : Integrable (fun x ↦ ⟪w, x⟫_ℝ • h x) μ := by
    refine ((hid.norm.integrable_mul hh.norm).const_mul ‖w‖).mono'
      (((innerSL ℝ w).continuous.aestronglyMeasurable).smul hh.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, Pi.mul_apply]
    calc |⟪w, x⟫_ℝ| * ‖h x‖ ≤ (‖w‖ * ‖x‖) * ‖h x‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w x) (norm_nonneg _)
      _ = ‖w‖ * (‖x‖ * ‖h x‖) := by ring
  ext j
  have hj := ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint).symm
  simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] at hj
  rw [hj]
  have hcoord_h : MemLp (fun x ↦ h x j) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hh
  have hint_k (k : Fin n) : Integrable (fun x ↦ w k * (h x j * x k)) μ := by
    have hcoord_x : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hid
    exact (hcoord_h.integrable_mul hcoord_x).const_mul (w k)
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      ⟪w, x⟫_ℝ * h x j = ∑ k : Fin n, w k * (h x j * x k) := by
    rw [PiLp.inner_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [RCLike.inner_apply]; ring
  simp_rw [hpt, integral_finsetSum _ fun k _ ↦ hint_k k, integral_const_mul]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    ProbabilityTheory.crossSecondMomentMatrix_apply, id_eq, mul_comm (w _)]

private lemma dualPushforwardMap_eq_toEuclideanLin_add
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hmom : TauCeti.HasFiniteMoment 2 μ)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : MemLp h 2 μ)
    (z : EuclideanSpace ℝ (Fin n)) :
    dualPushforwardMap μ h z =
      (((1 - ProbabilityTheory.crossSecondMomentMatrix μ h id) *
        (probFrameMatrix μ)⁻¹).toEuclideanLin z) + h z := by
  rw [dualPushforwardMap_apply, integral_inner_smul_eq_crossSecondMomentMatrix hmom hh]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.sub_mul, Matrix.one_mul,
    Matrix.sub_mulVec, Matrix.mulVec_mulVec, Pi.sub_apply]
  ring

/-- If `μ` has finite second moment on a finite measure and `MemLp h 2 μ`, then
`dualPushforwardMap μ h` belongs to `L²(μ)`. -/
theorem memLp_dualPushforwardMap {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hmom : TauCeti.HasFiniteMoment 2 μ)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : MemLp h 2 μ) :
    MemLp (dualPushforwardMap μ h) 2 μ := by
  set A : Matrix (Fin n) (Fin n) ℝ :=
    (1 - ProbabilityTheory.crossSecondMomentMatrix μ h id) * (probFrameMatrix μ)⁻¹
  have heq : dualPushforwardMap μ h = fun z ↦ A.toEuclideanLin z + h z :=
    funext (dualPushforwardMap_eq_toEuclideanLin_add hmom hh)
  rw [heq]
  exact (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hmom.memLp_id).add hh

/-- For a probabilistic frame `μ` and `h ∈ L²(μ)`, the graph plan of `dualPushforwardMap μ h` is a
transport-dual coupling between `μ` and `μ.map (dualPushforwardMap μ h)`. -/
theorem isMDualCoupling_graphPlan_dualPushforwardMap {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : MemLp h 2 μ) :
    IsMDualCoupling 1 (TauCeti.graphPlan (dualPushforwardMap μ h) μ)
      μ (μ.map (dualPushforwardMap μ h)) := by
  have hprob := hμ.isProbabilityMeasure; have hmom := hμ.hasFiniteMoment
  have hS : (probFrameMatrix μ).PosDef := (posDef_probFrameMatrix_iff hprob hmom).mpr hμ
  let _ : Invertible (probFrameMatrix μ) := hS.isUnit.invertible
  have hSt : ((probFrameMatrix μ)⁻¹)ᵀ = (probFrameMatrix μ)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hH_lp : MemLp (dualPushforwardMap μ h) 2 μ := memLp_dualPushforwardMap hmom hh
  have hH_meas : AEMeasurable (dualPushforwardMap μ h) μ := hH_lp.aestronglyMeasurable.aemeasurable
  rw [isMDualCoupling_iff]
  refine ⟨hprob, (Measure.isProbabilityMeasure_map_iff hH_meas).mpr hprob, hmom,
    hasFiniteMoment_two_of_memLp hH_lp, TauCeti.isCoupling_graphPlan_map hH_meas, ?_⟩
  rw [crossSecondMomentMatrix_graphPlan hH_meas]
  set K := ProbabilityTheory.crossSecondMomentMatrix μ h id
  set A := (1 - K) * (probFrameMatrix μ)⁻¹
  have hcross_lin : ProbabilityTheory.crossSecondMomentMatrix μ id (dualPushforwardMap μ h) =
      ProbabilityTheory.crossSecondMomentMatrix μ id A.toEuclideanLin +
        ProbabilityTheory.crossSecondMomentMatrix μ id h := by
    ext i j
    have hcoord_x : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hmom.memLp_id
    have hA_lp : MemLp (fun x ↦ A.toEuclideanLin x) 2 μ :=
      A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hmom.memLp_id
    have hcoord_A : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (A.toEuclideanLin x) j) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hA_lp
    have hcoord_h : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ h x j) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hh
    simp only [ProbabilityTheory.crossSecondMomentMatrix_apply, id_eq, Matrix.add_apply]
    simp_rw [dualPushforwardMap_eq_toEuclideanLin_add hmom hh, PiLp.add_apply, mul_add]
    exact integral_add (hcoord_x.integrable_mul hcoord_A) (hcoord_x.integrable_mul hcoord_h)
  have hKt : ProbabilityTheory.crossSecondMomentMatrix μ id h = Kᵀ :=
    (ProbabilityTheory.crossSecondMomentMatrix_transpose μ h id).symm
  rw [hcross_lin, crossSecondMomentMatrix_id_toEuclideanLin hmom A, hKt]
  calc probFrameMatrix μ * ((1 - K) * (probFrameMatrix μ)⁻¹)ᵀ + Kᵀ
      = (probFrameMatrix μ * (probFrameMatrix μ)⁻¹) * (1 - Kᵀ) + Kᵀ := by
          rw [transpose_mul, hSt, transpose_sub, transpose_one, Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.one_mul, sub_add_cancel]

/-- For a probabilistic frame `μ` and `h ∈ L²(μ)`, `μ.map (dualPushforwardMap μ h)` belongs to
`transportDuals μ`. -/
theorem dualPushforwardMap_mem_transportDuals {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : MemLp h 2 μ) :
    μ.map (dualPushforwardMap μ h) ∈ transportDuals μ :=
  IsPushforwardTransportDual.mem_transportDuals
    ⟨dualPushforwardMap μ h,
      by have := hμ.isProbabilityMeasure; exact memLp_dualPushforwardMap hμ.hasFiniteMoment hh,
      rfl, isMDualCoupling_graphPlan_dualPushforwardMap hμ hh⟩

/-- Fixed-point property: if `f ∈ L²(μ)` already induces a transport-dual graph coupling of `μ`
and `μ.map f`, then `dualPushforwardMap μ f = f` identically. -/
theorem dualPushforwardMap_eq_self_of_isMDualCoupling {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : MemLp f 2 μ)
    (hdual : IsMDualCoupling 1 (TauCeti.graphPlan f μ) μ (μ.map f)) :
    dualPushforwardMap μ f = f := by
  have := hdual.isProbabilityMeasure_left
  have hK : ProbabilityTheory.crossSecondMomentMatrix μ f id = 1 := by
    have h1 := hdual.crossSecondMomentMatrix_eq
    rw [crossSecondMomentMatrix_graphPlan hf.aestronglyMeasurable.aemeasurable] at h1
    calc ProbabilityTheory.crossSecondMomentMatrix μ f id
        = (ProbabilityTheory.crossSecondMomentMatrix μ id f)ᵀ :=
            (ProbabilityTheory.crossSecondMomentMatrix_transpose μ id f).symm
      _ = 1ᵀ := by rw [h1]
      _ = 1 := transpose_one
  funext z
  rw [dualPushforwardMap_eq_toEuclideanLin_add hdual.hasFiniteMoment_left hf z, hK, sub_self,
    Matrix.zero_mul, map_zero, LinearMap.zero_apply, zero_add]

/-- Characterization of push-forward transport duals of a probabilistic frame `μ`: `ν` is a
push-forward transport dual of `μ` if and only if `ν = μ.map (dualPushforwardMap μ h)` for some
`h ∈ L²(μ)`. -/
theorem isPushforwardTransportDual_iff_exists_dualPushforwardMap
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsProbFrame μ) :
    IsPushforwardTransportDual μ ν ↔
      ∃ h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        MemLp h 2 μ ∧ ν = μ.map (dualPushforwardMap μ h) := by
  have := hμ.isProbabilityMeasure
  constructor
  · rintro ⟨f, hf, rfl, hdual⟩
    exact ⟨f, hf, by rw [dualPushforwardMap_eq_self_of_isMDualCoupling hf hdual]⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨dualPushforwardMap μ h, memLp_dualPushforwardMap hμ.hasFiniteMoment hh, rfl,
      isMDualCoupling_graphPlan_dualPushforwardMap hμ hh⟩

end PushforwardDuals

/-! ### 2. One-Dimensional Transport Duals, Non-Compactness, and Weak Non-Closedness -/

section OneDim
private abbrev e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma fin_one_eq_smul (x : EuclideanSpace ℝ (Fin 1)) : x = x 0 • e₀ := by
  ext i; fin_cases i; simp [e₀]

private lemma norm_sq_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_fin_one, Real.sqrt_sq_eq_abs]

private lemma two_dirac_comb_props {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₁ + w₂ = 1) (x₁ x₂ : EuclideanSpace ℝ (Fin 1)) :
    let m := ENNReal.ofReal w₁ • Measure.dirac x₁ + ENNReal.ofReal w₂ • Measure.dirac x₂
    IsProbabilityMeasure m ∧ TauCeti.HasFiniteMoment 2 m ∧
      ∀ g : EuclideanSpace ℝ (Fin 1) → ℝ, (∫ x, g x ∂m) = w₁ * g x₁ + w₂ * g x₂ := by
  intro m
  have hw_enn : ENNReal.ofReal w₁ + ENNReal.ofReal w₂ = 1 := by
    rw [← ENNReal.ofReal_add hw₁ hw₂, hsum, ENNReal.ofReal_one]
  have := Measure.smul_finite (Measure.dirac x₂) (c := ENNReal.ofReal w₂) ENNReal.ofReal_ne_top
  refine ⟨TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hw_enn _ _,
    ((TauCeti.hasFiniteMoment_dirac 2 x₁).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 x₂).smul_measure ENNReal.ofReal_ne_top), fun g ↦ ?_⟩
  rw [integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

/-- Explicit one-dimensional formula for `dualPushforwardMap μ (fun _ ↦ α • e₀)`:
`H_α(x) = (S_μ⁻¹ (1 - α m_μ) x_0 + α) e_0`. -/
theorem dualPushforwardMap_const_one_dim {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsProbFrame μ) (α : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    dualPushforwardMap μ (fun _ ↦ α • EuclideanSpace.single 0 1) x =
      ((probFrameMatrix μ 0 0)⁻¹ * (1 - α * ∫ y, y 0 ∂μ) * x 0 + α) •
        EuclideanSpace.single 0 1 := by
  have := hμ.isProbabilityMeasure; have hmom := hμ.hasFiniteMoment
  have hy_int : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) μ := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp_memLp' hmom.memLp_id).integrable one_le_two
  have hvec_int : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ⟪(probFrameMatrix μ)⁻¹.toEuclideanLin x, y⟫_ℝ • (α • e₀)) μ := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        ⟪(probFrameMatrix μ)⁻¹.toEuclideanLin x, y⟫_ℝ • (α • e₀)) =
        fun y ↦ (((probFrameMatrix μ 0 0)⁻¹ * x 0 * α) * y 0) • e₀ := by
      funext y; ext i; rw [Subsingleton.elim i 0]
      simp [e₀, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; ring
    rw [heq]; exact (hy_int.const_mul _).smul_const e₀
  ext i; rw [Subsingleton.elim i 0]
  change (dualPushforwardMap μ (fun _ ↦ α • e₀) x) 0 =
    (((probFrameMatrix μ 0 0)⁻¹ * (1 - α * ∫ y, y 0 ∂μ) * x 0 + α) • e₀) 0
  rw [dualPushforwardMap_apply]
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm hvec_int).symm
  simp only [EuclideanSpace.coe_proj] at hproj
  rw [PiLp.sub_apply, PiLp.add_apply, hproj]
  have hint_eq : (∫ y : EuclideanSpace ℝ (Fin 1),
      (⟪(probFrameMatrix μ)⁻¹.toEuclideanLin x, y⟫_ℝ • (α • e₀)) 0 ∂μ) =
      ((probFrameMatrix μ 0 0)⁻¹ * x 0 * α) * ∫ y, y 0 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [e₀, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; ring
  rw [hint_eq]
  simp [e₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; ring

/-- Characterization of transport duals of a nonzero Dirac mass `δ_{a e₀}` on `ℝ¹` in terms of
finite second moment and mean `a⁻¹`. -/
theorem mem_transportDuals_dirac_iff_hasFiniteMoment {a : ℝ} (ha : a ≠ 0)
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) :
    μ ∈ transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1)) ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ ∫ x, x 0 ∂μ = a⁻¹ := by
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.1 0 * z.2 0)
      (μ.map (Prod.mk (a • e₀))) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd))).aestronglyMeasurable
  constructor
  · intro hμ
    obtain ⟨γ, hγ⟩ := (mem_mDualPairs_iff 1 _).mp
      ((mem_mDualsOf_iff 1 _ _).mp ((mem_transportDuals_iff _ _).mp hμ))
    have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hγ.crossSecondMomentMatrix_eq
    rw [ProbabilityTheory.crossSecondMomentMatrix_apply, Matrix.one_apply_eq,
      hγ.isCoupling.eq_map_prodMk, integral_map measurable_prodMk_left.aemeasurable hmeas] at h1
    exact ⟨hγ.isProbabilityMeasure_right, hγ.hasFiniteMoment_right,
      eq_inv_of_mul_eq_one_right (by simpa [e₀, integral_const_mul] using h1)⟩
  · rintro ⟨hprob, hmom, hmean⟩
    refine (mem_transportDuals_iff _ _).mpr ((mem_mDualsOf_iff 1 _ _).mpr
      ((mem_mDualPairs_iff 1 _).mpr ⟨μ.map (Prod.mk (a • e₀)), ?_⟩))
    rw [isMDualCoupling_iff]
    refine ⟨inferInstance, hprob, TauCeti.hasFiniteMoment_dirac 2 _, hmom,
      TauCeti.isCoupling_map_prodMk _ μ, ?_⟩
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [ProbabilityTheory.crossSecondMomentMatrix_apply, Matrix.one_apply_eq,
      integral_map measurable_prodMk_left.aemeasurable hmeas]
    simp [e₀, integral_const_mul, hmean, mul_inv_cancel₀ ha]

/-- The set of transport duals of `δ_{a e₀}` (`a ≠ 0`) consists precisely of all probabilistic
frames `μ` on `EuclideanSpace ℝ (Fin 1)` with center of mass `∫ x, x 0 ∂μ = a⁻¹`. -/
theorem mem_transportDuals_dirac_iff {a : ℝ} (ha : a ≠ 0)
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) :
    μ ∈ transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1)) ↔
      IsProbFrame μ ∧ ∫ x, x 0 ∂μ = a⁻¹ := by
  constructor
  · intro hμ
    have hpair : (Measure.dirac (a • e₀), μ) ∈ transportDualPairs 1 :=
      (mem_transportDualPairs_iff _).mpr ((mem_mDualsOf_iff 1 _ _).mp
        ((mem_transportDuals_iff _ _).mp hμ))
    exact ⟨(isProbFrame_of_mem_transportDualPairs hpair).2,
      ((mem_transportDuals_dirac_iff_hasFiniteMoment ha μ).mp hμ).2.2⟩
  · rintro ⟨hfr, hmean⟩
    exact (mem_transportDuals_dirac_iff_hasFiniteMoment ha μ).mpr
      ⟨hfr.isProbabilityMeasure, hfr.hasFiniteMoment, hmean⟩

/-- For `a ≠ 0`, `canonicalDual (Measure.dirac (a • e₀)) = Measure.dirac (a⁻¹ • e₀)`. -/
theorem canonicalDual_dirac_one_dim {a : ℝ} (ha : a ≠ 0) :
    canonicalDual (Measure.dirac (a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
      Measure.dirac (a⁻¹ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  have hS00 : probFrameMatrix (Measure.dirac (a • e₀)) 0 0 = a ^ 2 := by
    rw [probFrameMatrix_eq_secondMomentMatrix (TauCeti.hasFiniteMoment_dirac 2 _),
      ProbabilityTheory.secondMomentMatrix_apply]
    simp [e₀, sq]
  let T := (probFrameMatrix (Measure.dirac (a • e₀)))⁻¹.toEuclideanLin
  have hT_meas : Measurable (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :=
    T.toContinuousLinearMap.continuous.measurable
  change canonicalDual (Measure.dirac (a • e₀)) = Measure.dirac (a⁻¹ • e₀)
  rw [canonicalDual_def, Measure.map_dirac' hT_meas]
  congr 1; ext i; rw [Subsingleton.elim i 0]
  dsimp only [T]
  simp [e₀, Matrix.toLpLin_apply, hS00]; field_simp [ha]

/-- A transport dual `μ` of `δ_{a e₀}` (`a ≠ 0`) arises as a push-forward of `δ_{a e₀}` if and
only if `μ = canonicalDual (δ_{a e₀})`. -/
theorem exists_eq_map_dirac_iff_eq_canonicalDual {a : ℝ} (ha : a ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : μ ∈ transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1))) :
    (∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      μ = (Measure.dirac (a • EuclideanSpace.single 0 1)).map f) ↔
      μ = canonicalDual (Measure.dirac (a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, (Measure.dirac (a • e₀)).map f = Measure.dirac y := by
      by_cases hf : AEMeasurable f (Measure.dirac (a • e₀))
      · exact ⟨f (a • e₀), Measure.map_dirac_of_aemeasurable hf⟩
      · exact ⟨Classical.ofNonempty, Measure.map_of_not_aemeasurable_of_ne_zero hf
          (IsProbabilityMeasure.ne_zero _)⟩
    rw [hy] at hμ ⊢
    have hmean := ((mem_transportDuals_dirac_iff_hasFiniteMoment ha (Measure.dirac y)).mp hμ).2.2
    rw [integral_dirac] at hmean
    rw [canonicalDual_dirac_one_dim ha, fin_one_eq_smul y, hmean]
  · rintro rfl
    exact ⟨(probFrameMatrix (Measure.dirac (a • e₀)))⁻¹.toEuclideanLin, canonicalDual_def _⟩

/-- For `a ≠ 0` and `μ ∈ transportDuals (δ_{a e₀})`, `IsPushforwardTransportDual (δ_{a e₀}) μ`
holds if and only if `μ = canonicalDual (δ_{a e₀})`. -/
theorem isPushforwardTransportDual_dirac_iff_eq_canonicalDual {a : ℝ} (ha : a ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : μ ∈ transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1))) :
    IsPushforwardTransportDual (Measure.dirac (a • EuclideanSpace.single 0 1)) μ ↔
      μ = canonicalDual (Measure.dirac (a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  refine ⟨fun ⟨f, _, hmap, _⟩ ↦
    (exists_eq_map_dirac_iff_eq_canonicalDual ha hμ).mp ⟨f, hmap⟩, ?_⟩
  rintro rfl
  have hfr : IsProbFrame (Measure.dirac (a • e₀)) :=
    (isProbFrame_of_mem_transportDualPairs ((mem_transportDualPairs_iff _).mpr
      ((mem_mDualsOf_iff 1 _ _).mp ((mem_transportDuals_iff _ _).mp hμ)))).1
  let T := (probFrameMatrix (Measure.dirac (a • e₀)))⁻¹.toEuclideanLin
  exact ⟨T, T.toContinuousLinearMap.comp_memLp'
      (TauCeti.hasFiniteMoment_dirac 2 (a • e₀)).memLp_id,
    canonicalDual_def _, isMDualCoupling_graphPlan_canonicalDual hfr⟩

/-- Explicit transport-dual pair `(μ̃, ν̃) ∈ transportDualPairs 1` where neither marginal is a
push-forward of the other (`μ̃` has two equal atoms of weight `1/2`, `ν̃` has three equal atoms of
weight `1/3`). -/
theorem exists_transportDualPairs_neither_pushforward :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 1)),
      (μ, ν) ∈ transportDualPairs 1 ∧
      (¬ ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1), ν = μ.map f) ∧
      (¬ ∃ g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1), μ = ν.map g) := by
  classical
  let w₂ : ℝ≥0 := ⟨(2 : ℝ)⁻¹, by norm_num⟩
  have hw₂ : w₂ + w₂ = 1 := Subtype.ext (by change (2 : ℝ)⁻¹ + 2⁻¹ = 1; norm_num)
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    w₂ • Measure.dirac e₀ + w₂ • Measure.dirac (-e₀)
  let ν₁ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (3⁻¹ : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac ((3 / 2 : ℝ) • e₀)
  let ν₂ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (3⁻¹ : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac ((-(3 / 2 : ℝ)) • e₀)
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := w₂ • ν₁ + w₂ • ν₂
  have hdual_aux (s : ℝ) (hs : s = 1 ∨ s = -1) :
      (Measure.dirac (s • e₀),
        ENNReal.ofReal (3⁻¹ : ℝ) • Measure.dirac 0 +
          ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac ((s * (3 / 2)) • e₀)) ∈
        transportDualPairs 1 := by
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨hprob, hmom, hint⟩ := two_dirac_comb_props (by norm_num : (0 : ℝ) ≤ 3⁻¹)
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) 0 ((s * (3 / 2)) • e₀)
    rw [mem_transportDualPairs_iff, ← mem_mDualsOf_iff, ← mem_transportDuals_iff,
      mem_transportDuals_dirac_iff_hasFiniteMoment hs0]
    refine ⟨hprob, hmom, ?_⟩
    rw [hint (fun x ↦ x 0)]; rcases hs with rfl | rfl <;> simp [e₀]
  have hp1 : (Measure.dirac e₀, ν₁) ∈ transportDualPairs 1 := by
    simpa [ν₁, one_smul, one_mul] using hdual_aux 1 (Or.inl rfl)
  have hp2 : (Measure.dirac (-e₀), ν₂) ∈ transportDualPairs 1 := by
    simpa [ν₂, neg_one_smul, neg_one_mul] using hdual_aux (-1) (Or.inr rfl)
  have hw₂_nn : (0 : ℝ≥0) ≤ w₂ := w₂.2
  have hpair : (μ, ν) ∈ transportDualPairs 1 :=
    (convex_iff_add_mem.mp (convex_transportDualPairs 1)) hp1 hp2 hw₂_nn hw₂_nn hw₂
  have hprobμ := (isProbFrame_of_mem_transportDualPairs hpair).1.isProbabilityMeasure
  have hprobν := (isProbFrame_of_mem_transportDualPairs hpair).2.isProbabilityMeasure
  have hw₂_real : ((w₂ : ℝ≥0∞)).toReal = 2⁻¹ := rfl
  have hμ_eval (s : Set (EuclideanSpace ℝ (Fin 1))) :
      (μ s).toReal = 2⁻¹ * (if e₀ ∈ s then 1 else 0) + 2⁻¹ * (if -e₀ ∈ s then 1 else 0) := by
    have hfin (z : EuclideanSpace ℝ (Fin 1)) : (w₂ • Measure.dirac z) s ≠ ∞ := by
      rw [← Measure.coe_nnreal_smul, smul_apply]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    rw [show μ s = (w₂ • Measure.dirac e₀) s + (w₂ • Measure.dirac (-e₀)) s from rfl,
      ENNReal.toReal_add (hfin e₀) (hfin (-e₀)), ← Measure.coe_nnreal_smul,
      ← Measure.coe_nnreal_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, hw₂_real]
    by_cases c1 : e₀ ∈ s <;> by_cases c2 : -e₀ ∈ s <;> simp [Measure.dirac_apply, c1, c2]
  have hν_part (x : EuclideanSpace ℝ (Fin 1)) (s : Set (EuclideanSpace ℝ (Fin 1))) :
      (((ENNReal.ofReal (3⁻¹ : ℝ) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) +
          ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac x) :
          Measure (EuclideanSpace ℝ (Fin 1))) s).toReal =
        (3⁻¹ : ℝ) * (if 0 ∈ s then 1 else 0) + (2 / 3 : ℝ) * (if x ∈ s then 1 else 0) ∧
      ((ENNReal.ofReal (3⁻¹ : ℝ) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) +
          ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac x) :
          Measure (EuclideanSpace ℝ (Fin 1))) s ≠ ∞ := by
    have ht1 : (ENNReal.ofReal (3⁻¹ : ℝ) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) s ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have ht2 : (ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac x) s ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    refine ⟨?_, ENNReal.add_ne_top.mpr ⟨ht1, ht2⟩⟩
    rw [add_apply, ENNReal.toReal_add ht1 ht2]
    by_cases c0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ s <;> by_cases cx : x ∈ s <;>
      simp [Measure.dirac_apply, c0, cx, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hν_eval (s : Set (EuclideanSpace ℝ (Fin 1))) :
      (ν s).toReal = (2⁻¹ : ℝ) * ((3⁻¹ : ℝ) * (if 0 ∈ s then 1 else 0) +
          (2 / 3 : ℝ) * (if ((3 / 2 : ℝ) • e₀) ∈ s then 1 else 0)) +
        (2⁻¹ : ℝ) * ((3⁻¹ : ℝ) * (if 0 ∈ s then 1 else 0) +
          (2 / 3 : ℝ) * (if ((-(3 / 2 : ℝ)) • e₀) ∈ s then 1 else 0)) := by
    have hp_a : (w₂ • ν₁) s ≠ ∞ := by
      rw [← Measure.coe_nnreal_smul, smul_apply]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hν_part _ s).2
    have hp_b : (w₂ • ν₂) s ≠ ∞ := by
      rw [← Measure.coe_nnreal_smul, smul_apply]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hν_part _ s).2
    rw [show ν s = (w₂ • ν₁) s + (w₂ • ν₂) s from rfl, ENNReal.toReal_add hp_a hp_b,
      ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, hw₂_real,
      (hν_part _ s).1, (hν_part _ s).1]
  refine ⟨μ, ν, hpair, ?_, ?_⟩
  · rintro ⟨f, hf_eq⟩
    have h0_1 : ((3 / 2 : ℝ) • e₀) ∉ ({0} : Set (EuclideanSpace ℝ (Fin 1))) := fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (mem_singleton_iff.mp h)
      simp [e₀] at hc
    have h0_2 : ((-(3 / 2 : ℝ)) • e₀) ∉ ({0} : Set (EuclideanSpace ℝ (Fin 1))) := fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (mem_singleton_iff.mp h)
      simp [e₀] at hc
    have hν0 : (ν {0}).toReal = 3⁻¹ := by
      rw [hν_eval]; simp only [mem_singleton, h0_1, h0_2, ite_true, ite_false]; norm_num
    rw [hf_eq] at hν0
    by_cases hmeas : AEMeasurable f μ
    · rw [Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton 0), hμ_eval] at hν0
      split_ifs at hν0 <;> norm_num at hν0
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hmeas (IsProbabilityMeasure.ne_zero μ),
        Measure.dirac_apply' _ (measurableSet_singleton 0)] at hν0
      by_cases hc : Classical.ofNonempty = (0 : EuclideanSpace ℝ (Fin 1)) <;> simp [hc] at hν0
  · rintro ⟨g, hg_eq⟩
    have hne : -e₀ ∉ ({e₀} : Set (EuclideanSpace ℝ (Fin 1))) := fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (mem_singleton_iff.mp h)
      simp [e₀] at hc; linarith
    have hμe : (μ {e₀}).toReal = 2⁻¹ := by
      rw [hμ_eval]; simp only [mem_singleton, hne, ite_true, ite_false]; norm_num
    rw [hg_eq] at hμe
    by_cases hmeas : AEMeasurable g ν
    · rw [Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton e₀), hν_eval] at hμe
      split_ifs at hμe <;> norm_num at hμe
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hmeas (IsProbabilityMeasure.ne_zero ν),
        Measure.dirac_apply' _ (measurableSet_singleton e₀)] at hμe
      by_cases hc : Classical.ofNonempty = e₀ <;> simp [hc] at hμe

private lemma wassersteinEDist_two_dirac_left_sq (x : EuclideanSpace ℝ (Fin 1))
    {ν : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    (TauCeti.wassersteinEDist 2 (Measure.dirac x) ν).toReal ^ 2 = ∫ y, ‖x - y‖ ^ 2 ∂ν := by
  have hr := TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (μ := ν)
    (f := fun y : EuclideanSpace ℝ (Fin 1) ↦ edist x y)
    two_ne_zero ENNReal.ofNat_ne_top measurable_edist_right.aemeasurable
  simp only [ENNReal.toReal_ofNat] at hr
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖x - y‖ ^ 2) ν :=
    ((memLp_const x).sub hν.memLp_id).norm.integrable_sq
  have hpow : TauCeti.wassersteinEDist 2 (Measure.dirac x) ν ^ (2 : ℝ) =
      ENNReal.ofReal (∫ y, ‖x - y‖ ^ 2 ∂ν) := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist, hr,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun y ↦ by
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        Real.rpow_two]
  have hto := congrArg ENNReal.toReal hpow
  rwa [← ENNReal.toReal_rpow, Real.rpow_two,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hto

private lemma wassersteinEDist_dirac_pythagoras {a : ℝ} (ha : a ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : μ ∈ transportDuals (Measure.dirac (a • e₀))) :
    (TauCeti.wassersteinEDist 2 (Measure.dirac (a • e₀))
      (canonicalDual (Measure.dirac (a • e₀)))).toReal ^ 2 +
      (TauCeti.wassersteinEDist 2 (Measure.dirac (a⁻¹ • e₀)) μ).toReal ^ 2 =
      (TauCeti.wassersteinEDist 2 (Measure.dirac (a • e₀)) μ).toReal ^ 2 := by
  obtain ⟨hprob, hmom, hmean⟩ := (mem_transportDuals_dirac_iff_hasFiniteMoment ha μ).mp hμ
  have hmean_vec : (∫ y : EuclideanSpace ℝ (Fin 1), y ∂μ) = a⁻¹ • e₀ := by
    ext i; rw [Subsingleton.elim i 0]
    have hp := ((EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm
      (hmom.memLp_id.integrable one_le_two)).symm
    simp only [EuclideanSpace.coe_proj, id_eq] at hp
    simp [e₀, hp, hmean]
  have hcent := ProbabilityTheory.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered
    (μ := μ) (memLp_const (a • e₀)) hmom.memLp_id
  simp only [id_eq, integral_const, probReal_univ, one_smul, hmean_vec, sub_self, zero_sub,
    norm_neg] at hcent
  have hc := canonicalDual_dirac_one_dim ha
  change canonicalDual (Measure.dirac (a • e₀)) = Measure.dirac (a⁻¹ • e₀) at hc
  rw [hc, wassersteinEDist_two_dirac_left_sq (a • e₀) (TauCeti.hasFiniteMoment_dirac 2 _),
    integral_dirac, wassersteinEDist_two_dirac_left_sq (a • e₀) hmom,
    wassersteinEDist_two_dirac_left_sq (a⁻¹ • e₀) hmom, hcent]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [norm_sub_rev]

/-- A nonzero point mass `δ_{a e₀}` on `ℝ¹` and its canonical dual `δ_{a⁻¹ e₀}` minimize the
2-Wasserstein distance among all transport duals of `δ_{a e₀}`. -/
theorem wassersteinEDist_dirac_canonicalDual_le {a : ℝ} (ha : a ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : μ ∈ transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1))) :
    (TauCeti.wassersteinEDist 2 (Measure.dirac (a • EuclideanSpace.single 0 1))
      (canonicalDual (Measure.dirac (a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))).toReal ≤
      (TauCeti.wassersteinEDist 2 (Measure.dirac (a • EuclideanSpace.single 0 1)) μ).toReal :=
  (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp
    (by linarith [wassersteinEDist_dirac_pythagoras ha hμ,
      sq_nonneg (TauCeti.wassersteinEDist 2 (Measure.dirac (a⁻¹ • e₀)) μ).toReal])

/-- Equality in `wassersteinEDist_dirac_canonicalDual_le` holds if and only if
`μ = Measure.dirac (a⁻¹ • e₀)`. -/
theorem wassersteinEDist_dirac_eq_canonicalDual_iff {a : ℝ} (ha : a ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : μ ∈ transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1))) :
    (TauCeti.wassersteinEDist 2 (Measure.dirac (a • EuclideanSpace.single 0 1)) μ).toReal =
      (TauCeti.wassersteinEDist 2 (Measure.dirac (a • EuclideanSpace.single 0 1))
        (canonicalDual (Measure.dirac (a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))).toReal ↔
      μ = Measure.dirac (a⁻¹ • EuclideanSpace.single 0 1) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h, canonicalDual_dirac_one_dim ha]⟩
  obtain ⟨hprob, hmom, -⟩ := (mem_transportDuals_dirac_iff_hasFiniteMoment ha μ).mp hμ
  have hzero : (TauCeti.wassersteinEDist 2 (Measure.dirac (a⁻¹ • e₀)) μ).toReal = 0 :=
    sq_eq_zero_iff.mp (by linarith [wassersteinEDist_dirac_pythagoras ha hμ, congrArg (· ^ 2) heq])
  have hne_top : TauCeti.wassersteinEDist 2 (Measure.dirac (a⁻¹ • e₀)) μ ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist _ _).mp hmom
  have hed0 : TauCeti.wassersteinEDist 2 (Measure.dirac (a⁻¹ • e₀)) μ = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right hne_top
  exact (TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero _ _ hed0).symm

/-- Two-point transport dual $\mu_{\lambda, a} = \frac{a^2 \lambda - 1}{a^2 \lambda}\delta_0 +
\frac{1}{a^2 \lambda}\delta_{a \lambda e_0}$ of `δ_{a e₀}` achieving prescribed second moment
`lam ≥ a⁻²`. -/
def diracMomentDual (a lam : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal ((a ^ 2 * lam - 1) / (a ^ 2 * lam)) • Measure.dirac 0 +
    ENNReal.ofReal (1 / (a ^ 2 * lam)) • Measure.dirac ((a * lam) • EuclideanSpace.single 0 1)

/-- Definitional equation for `MeasureTheory.diracMomentDual`. -/
theorem diracMomentDual_def (a lam : ℝ) :
    diracMomentDual a lam =
      ENNReal.ofReal ((a ^ 2 * lam - 1) / (a ^ 2 * lam)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / (a ^ 2 * lam)) •
          Measure.dirac ((a * lam) • EuclideanSpace.single 0 1) := rfl

/-- For `a ≠ 0` and `a⁻¹ ^ 2 ≤ lam`, `diracMomentDual a lam` belongs to
`transportDuals (δ_{a e₀})` with second moment `lam` and frame matrix `![![lam]]`. -/
theorem diracMomentDual_mem_transportDuals_and_moment {a lam : ℝ} (ha : a ≠ 0)
    (hlam : a⁻¹ ^ 2 ≤ lam) :
    diracMomentDual a lam ∈ transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1)) ∧
      (∫ x, ‖x‖ ^ 2 ∂diracMomentDual a lam) = lam ∧
      probFrameMatrix (diracMomentDual a lam) = Matrix.of ![![lam]] := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have h1le : 1 ≤ a ^ 2 * lam := by
    have hmul := mul_le_mul_of_nonneg_left hlam ha2.le
    rwa [inv_pow, mul_inv_cancel₀ ha2.ne'] at hmul
  have halam_pos : 0 < a ^ 2 * lam := zero_lt_one.trans_le h1le
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at halam_pos; exact lt_irrefl 0 halam_pos
  obtain ⟨hprob, hmom, hint⟩ := two_dirac_comb_props
    (div_nonneg (sub_nonneg.mpr h1le) halam_pos.le) (div_nonneg zero_le_one halam_pos.le)
    (by rw [← add_div, sub_add_cancel, div_self halam_pos.ne']) 0 ((a * lam) • e₀)
  rw [← diracMomentDual_def a lam] at hprob hmom hint
  have hmem : diracMomentDual a lam ∈ transportDuals (Measure.dirac (a • e₀)) := by
    rw [mem_transportDuals_dirac_iff_hasFiniteMoment ha]
    refine ⟨hprob, hmom, ?_⟩
    rw [hint (fun x ↦ x 0)]; simp [e₀]; field_simp [ha, hlam_ne]
  have hsq : (∫ x, ‖x‖ ^ 2 ∂diracMomentDual a lam) = lam := by
    rw [hint (fun x ↦ ‖x‖ ^ 2), norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
      norm_sq_fin_one]
    simp [e₀]; field_simp [ha]
  refine ⟨hmem, hsq, ?_⟩
  ext i j; fin_cases i; fin_cases j
  have htr := trace_probFrameMatrix_eq_integral_norm_sq hmom
  simp only [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, hsq] at htr
  simpa using htr

/-- For `a ∈ (0, 1]` and `a⁻¹ ^ 2 ≤ lam`, there exists a transport dual of `δ_{a e₀}` with second
moment `lam` and frame matrix `![![lam]]`. -/
theorem exists_mem_transportDuals_dirac_integral_norm_sq_eq {a lam : ℝ}
    (ha : a ∈ Set.Ioc 0 1) (hlam : a⁻¹ ^ 2 ≤ lam) :
    ∃ μ ∈ transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1)),
      (∫ x, ‖x‖ ^ 2 ∂μ) = lam ∧ probFrameMatrix μ = Matrix.of ![![lam]] :=
  ⟨diracMomentDual a lam, (diracMomentDual_mem_transportDuals_and_moment ha.1.ne' hlam).1,
    (diracMomentDual_mem_transportDuals_and_moment ha.1.ne' hlam).2⟩

private lemma abs_le_wassersteinEDist_dirac_zero_of_centered_pushforward
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} (hμ : IsProbFrame μ) (hmean : ∫ x, x ∂μ = 0)
    (α : ℝ) :
    |α| ≤ (TauCeti.wassersteinEDist 2
      (μ.map (dualPushforwardMap μ (fun _ ↦ α • e₀))) (Measure.dirac 0)).toReal := by
  have hprob := hμ.isProbabilityMeasure; have hmom := hμ.hasFiniteMoment
  have hmean0 : ∫ y, y 0 ∂μ = 0 := by
    have hp := ((EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm
      (hmom.memLp_id.integrable one_le_two)).symm
    simpa [hmean] using hp.symm
  set H := dualPushforwardMap μ (fun _ ↦ α • e₀)
  have hH_eq (x : EuclideanSpace ℝ (Fin 1)) :
      H x = (probFrameMatrix μ 0 0)⁻¹ • x + α • e₀ := by
    dsimp only [H, e₀]
    rw [dualPushforwardMap_const_one_dim hμ α x, hmean0, mul_zero, sub_zero, mul_one]
    ext i; rw [Subsingleton.elim i 0]; simp
  have hH_cont : Continuous H := by rw [funext hH_eq]; fun_prop
  let ν := μ.map H
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hH_cont.aemeasurable).mpr hprob
  have hmom_ν : TauCeti.HasFiniteMoment 2 ν :=
    hasFiniteMoment_two_of_memLp (memLp_dualPushforwardMap hmom (memLp_const _))
  have hmν : ∫ y, y ∂ν = α • e₀ := by
    dsimp only [ν]
    rw [integral_map hH_cont.aemeasurable (by fun_prop : Continuous fun y :
      EuclideanSpace ℝ (Fin 1) ↦ y).aestronglyMeasurable]
    simp_rw [hH_eq]
    rw [integral_add (f := fun x ↦ (probFrameMatrix μ 0 0)⁻¹ • x)
        ((hmom.memLp_id.integrable one_le_two).smul _) (integrable_const _),
      integral_smul, hmean, smul_zero, zero_add, integral_const, probReal_univ, one_smul]
  have hcent := ProbabilityTheory.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered
    (μ := ν) hmom_ν.memLp_id (memLp_const 0)
  simp only [id_eq, sub_zero, integral_const, smul_zero, hmν] at hcent
  have hw : (TauCeti.wassersteinEDist 2 ν (Measure.dirac 0)).toReal ^ 2 = ∫ y, ‖y‖ ^ 2 ∂ν := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist, wassersteinEDist_two_dirac_left_sq 0 hmom_ν]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [zero_sub, norm_neg]
  have hα_sq : ‖α • e₀‖ ^ 2 = |α| ^ 2 := by rw [norm_fin_one]; simp [e₀]
  exact (sq_le_sq₀ (abs_nonneg α) ENNReal.toReal_nonneg).mp (by
    rw [hw, hcent, hα_sq]
    linarith [integral_nonneg (μ := ν) fun y : EuclideanSpace ℝ (Fin 1) ↦ sq_nonneg ‖y - α • e₀‖])

/-- For any centered probabilistic frame `μ` on `EuclideanSpace ℝ (Fin 1)`, the set of transport
duals `D_μ` is NOT compact in the 2-Wasserstein metric space `WassersteinSpace 2`. -/
theorem not_isCompact_transportDuals_wassersteinSpace {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsProbFrame μ) (hmean : ∫ x, x ∂μ = 0) :
    ¬ IsCompact {ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) |
      ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))) ∈ transportDuals μ} := by
  intro hcomp
  let δ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) :=
    TauCeti.WassersteinSpace.mk (diracProba 0)
      (by simpa [diracProba] using TauCeti.hasFiniteMoment_dirac 2 (0 : EuclideanSpace ℝ (Fin 1)))
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall δ₀).mp hcomp.isBounded
  let α : ℝ := max R 0 + 1
  have := hμ.isProbabilityMeasure
  let H := dualPushforwardMap μ (fun _ ↦ α • e₀)
  have hH_lp : MemLp H 2 μ := memLp_dualPushforwardMap hμ.hasFiniteMoment (memLp_const _)
  let νP : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
    ⟨μ.map H, (Measure.isProbabilityMeasure_map_iff hH_lp.aestronglyMeasurable.aemeasurable).mpr
      ‹_›⟩
  let νW : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) :=
    TauCeti.WassersteinSpace.mk νP (hasFiniteMoment_two_of_memLp hH_lp)
  have hνW_coe : ((νW : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) = μ.map H :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk (p := 2) νP _)
  have hδ₀_coe : ((δ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) = Measure.dirac 0 :=
    congrArg ProbabilityMeasure.toMeasure
      (TauCeti.WassersteinSpace.coe_mk (p := 2) (diracProba 0) _)
  have hmem : νW ∈ {ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) |
      ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))) ∈ transportDuals μ} := by
    rw [Set.mem_ofPred_eq, hνW_coe]; exact dualPushforwardMap_mem_transportDuals hμ (memLp_const _)
  have hdist_le : dist νW δ₀ ≤ R := Metric.mem_closedBall.mp (hR hmem)
  rw [TauCeti.WassersteinSpace.dist_def, hνW_coe, hδ₀_coe] at hdist_le
  have hge := abs_le_wassersteinEDist_dirac_zero_of_centered_pushforward hμ hmean α
  rw [abs_of_pos (by positivity : 0 < α)] at hge
  linarith [le_max_left R 0]

/-- When a centered probabilistic frame `μ` on `EuclideanSpace ℝ (Fin 1)` has compact support,
there exists a strictly increasing sequence `α : ℕ → ℝ` tending to `+∞` such that the push-forward
transport duals `(H_{α k})_# μ` have pairwise disjoint supports and diverge in $W_2$. -/
theorem exists_disjoint_support_pushforward_transportDuals {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsProbFrame μ) (hmean : ∫ x, x ∂μ = 0) (hsupp : IsCompact (Measure.support μ)) :
    ∃ α : ℕ → ℝ, StrictMono α ∧ Tendsto α atTop atTop ∧
      (∀ k, μ.map (dualPushforwardMap μ (fun _ ↦ α k • EuclideanSpace.single 0 1)) ∈
        transportDuals μ) ∧
      Pairwise (fun i j ↦ Disjoint
        (Measure.support (μ.map (dualPushforwardMap μ (fun _ ↦ α i • EuclideanSpace.single 0 1))))
        (Measure.support (μ.map (dualPushforwardMap μ (fun _ ↦ α j • EuclideanSpace.single 0 1)))))
        ∧
      Tendsto (fun k ↦ (TauCeti.wassersteinEDist 2
        (μ.map (dualPushforwardMap μ (fun _ ↦ α k • EuclideanSpace.single 0 1)))
        (Measure.dirac 0)).toReal) atTop atTop := by
  have hprob := hμ.isProbabilityMeasure; have hmom := hμ.hasFiniteMoment
  have hS : (probFrameMatrix μ).PosDef := (posDef_probFrameMatrix_iff hprob hmom).mpr hμ
  have hlam_pos : 0 < probFrameMatrix μ 0 0 := by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_one] using
      hS.dotProduct_mulVec_pos (x := ![1]) (by intro h; simpa using congrFun h 0)
  have hmean0 : ∫ y, y 0 ∂μ = 0 := by
    have hp := ((EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm
      (hmom.memLp_id.integrable one_le_two)).symm
    simpa [hmean] using hp.symm
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hsupp.isBounded
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hsupp_R : Measure.support μ ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  let r : ℝ := (probFrameMatrix μ 0 0)⁻¹ * R
  have hr_nn : 0 ≤ r := mul_nonneg (inv_nonneg.mpr hlam_pos.le) hR_nn
  let D : ℝ := 2 * r + 1
  have hD_pos : 0 < D := by positivity
  let α : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * D
  have hα_lim : Tendsto α atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (b / D)
    refine ⟨N, fun k hk ↦ ?_⟩
    exact (div_lt_iff₀ hD_pos).mp (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hk)) |>.le
  have hsupp_ball (c : ℝ) :
      Measure.support (μ.map (dualPushforwardMap μ (fun _ ↦ c • e₀))) ⊆
        Metric.closedBall (c • e₀) r := by
    have hH_eq (x : EuclideanSpace ℝ (Fin 1)) :
        dualPushforwardMap μ (fun _ ↦ c • e₀) x =
          (probFrameMatrix μ 0 0)⁻¹ • x + c • e₀ := by
      dsimp only [e₀]
      rw [dualPushforwardMap_const_one_dim hμ c x, hmean0, mul_zero, sub_zero, mul_one]
      ext i; rw [Subsingleton.elim i 0]; simp
    have hH_meas : Measurable (dualPushforwardMap μ (fun _ ↦ c • e₀)) := by
      rw [funext hH_eq]; exact (by fun_prop : Continuous _).measurable
    refine Measure.support_subset_of_isClosed Metric.isClosed_closedBall ?_
    rw [mem_ae_iff, Measure.map_apply hH_meas Metric.isClosed_closedBall.measurableSet.compl]
    refine measure_mono_null ?_ (mem_ae_iff.mp (Measure.support_mem_ae (μ := μ)))
    intro x hx hxs
    apply hx; change dualPushforwardMap μ (fun _ ↦ c • e₀) x ∈ Metric.closedBall (c • e₀) r
    simp only [Metric.mem_closedBall, dist_eq_norm, hH_eq, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
    exact mul_le_mul_of_nonneg_left (by simpa using hsupp_R hxs) (inv_nonneg.mpr hlam_pos.le)
  refine ⟨α, fun i j hij ↦ mul_lt_mul_of_pos_right
    (by exact_mod_cast Nat.add_lt_add_right hij 1) hD_pos, hα_lim,
    fun k ↦ dualPushforwardMap_mem_transportDuals hμ (memLp_const _), ?_, ?_⟩
  · intro i j hij
    refine Disjoint.mono (hsupp_ball (α i)) (hsupp_ball (α j))
      (Metric.closedBall_disjoint_closedBall ?_)
    have hij_ge : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · exact (hij rfl).elim
      · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hdist : dist (α i • e₀) (α j • e₀) = |(i : ℝ) - (j : ℝ)| * D := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have he0 : ‖e₀‖ = 1 := by rw [norm_fin_one]; simp [e₀]
      rw [he0, mul_one]; dsimp only [α]
      rw [show ((i : ℝ) + 1) * D - ((j : ℝ) + 1) * D = ((i : ℝ) - (j : ℝ)) * D by ring,
        abs_mul, abs_of_pos hD_pos]
    rw [hdist]
    calc r + r < 1 * D := by dsimp [D]; linarith
      _ ≤ |(i : ℝ) - (j : ℝ)| * D := mul_le_mul_of_nonneg_right hij_ge hD_pos.le
  · refine tendsto_atTop_mono (fun k ↦ ?_) hα_lim
    have hα_nn : 0 ≤ α k := by dsimp [α]; positivity
    simpa only [abs_of_nonneg hα_nn] using
      abs_le_wassersteinEDist_dirac_zero_of_centered_pushforward hμ hmean (α k)

/-- Sequence of probability measures
$m_k = (1 - \lambda_k)\delta_0 + \lambda_k \delta_{(\lambda_k a)^{-1} e_0}$ with
$\lambda_k = (k + 2)^{-1} \in (0, 1)$, witnessing weak-star non-closedness of
`transportDuals (δ_{a e₀})`. -/
def diracSplitDualProba (a : ℝ) (k : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  ProbabilityMeasure.convexComb
    (a := ENNReal.ofReal (1 - ((k : ℝ) + 2)⁻¹)) (b := ENNReal.ofReal (((k : ℝ) + 2)⁻¹))
    (by
      have hle : ((k : ℝ) + 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle) (by positivity), sub_add_cancel,
        ENNReal.ofReal_one])
    (diracProba 0) (diracProba (((((k : ℝ) + 2)⁻¹ * a)⁻¹) • EuclideanSpace.single 0 1))

/-- Underlying `Measure` formula for `MeasureTheory.diracSplitDualProba`. -/
theorem diracSplitDualProba_toMeasure (a : ℝ) (k : ℕ) :
    ((diracSplitDualProba a k : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) =
      ENNReal.ofReal (1 - ((k : ℝ) + 2)⁻¹) • Measure.dirac 0 +
        ENNReal.ofReal (((k : ℝ) + 2)⁻¹) •
          Measure.dirac (((((k : ℝ) + 2)⁻¹ * a)⁻¹) • EuclideanSpace.single 0 1) := by
  rw [diracSplitDualProba, ProbabilityMeasure.toMeasure_convexComb]; rfl

/-- For `a ≠ 0`, every `diracSplitDualProba a k` belongs to `transportDuals (δ_{a e₀})`, the
sequence converges weakly to `diracProba 0`, its second moments diverge to `+∞`, and
`diracProba 0` does NOT belong to `transportDuals (δ_{a e₀})`. -/
theorem diracSplitDualProba_tendsto_and_notMem {a : ℝ} (ha : a ≠ 0) :
    (∀ k, ((diracSplitDualProba a k : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) ∈
      transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1))) ∧
    Tendsto (diracSplitDualProba a) atTop (𝓝 (diracProba 0)) ∧
    ((diracProba 0 : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) ∉
      transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1)) ∧
    Tendsto (fun k ↦ ∫ x, ‖x‖ ^ 2 ∂((diracSplitDualProba a k :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1))))
      atTop atTop := by
  have hprops (k : ℕ) := two_dirac_comb_props
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))
    (by positivity) (sub_add_cancel 1 (((k : ℝ) + 2)⁻¹)) 0
    (((((k : ℝ) + 2)⁻¹ * a)⁻¹) • e₀)
  refine ⟨fun k ↦ ?_, ?_, ?_, ?_⟩
  · rw [mem_transportDuals_dirac_iff_hasFiniteMoment ha, diracSplitDualProba_toMeasure]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    refine ⟨(hprops k).1, (hprops k).2.1, ?_⟩
    rw [(hprops k).2.2 (fun x ↦ x 0)]; simp [e₀]; field_simp [ha, hk2]
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have hint (k : ℕ) : (∫ x, g x ∂((diracSplitDualProba a k :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1)))) =
        (1 - ((k : ℝ) + 2)⁻¹) * g 0 +
          ((k : ℝ) + 2)⁻¹ * g (((((k : ℝ) + 2)⁻¹ * a)⁻¹) • e₀) := by
      rw [diracSplitDualProba_toMeasure]; exact (hprops k).2.2 (fun x ↦ g x)
    simp_rw [hint]
    have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt b
        refine ⟨N, fun k hk ↦ ?_⟩
        exact (hN.trans (by linarith [show (N : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])).le)
    have h1_lim : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) * g 0) atTop (𝓝 (g 0)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0).mul_const (g 0)
    have h2_lim : Tendsto
        (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ * g (((((k : ℝ) + 2)⁻¹ * a)⁻¹) • e₀)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hinv0.mul_const ‖g‖)
      have hk_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hk_pos]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) hk_pos.le
    have hdir : ∫ x, g x ∂((diracProba (0 : EuclideanSpace ℝ (Fin 1)) :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1))) =
        g 0 := by simp [diracProba]
    simpa [hdir] using h1_lim.add h2_lim
  · change Measure.dirac 0 ∉ transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1))
    rw [mem_transportDuals_dirac_iff_hasFiniteMoment ha]
    rintro ⟨-, -, h0⟩
    rw [integral_dirac, PiLp.zero_apply] at h0
    exact inv_ne_zero ha h0.symm
  · have hsq (k : ℕ) :
        (∫ x, ‖x‖ ^ 2 ∂((diracSplitDualProba a k :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1)))) =
          ((k : ℝ) + 2) / a ^ 2 := by
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      rw [diracSplitDualProba_toMeasure, (hprops k).2.2 (fun x ↦ ‖x‖ ^ 2), norm_zero,
        zero_pow two_ne_zero, mul_zero, zero_add, norm_sq_fin_one]
      simp [e₀]; field_simp [ha, hk2]
    simp_rw [hsq]
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (b * a ^ 2)
    refine ⟨N, fun k hk ↦ (le_div_iff₀ ha2).mpr ?_⟩
    exact (hN.trans (by linarith [show (N : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])).le

/-- For `a ≠ 0`, `{ν : ProbabilityMeasure _ | (ν : Measure _) ∈ transportDuals (δ_{a e₀})}` is NOT
closed in the weak topology on `ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))`. -/
theorem not_isClosed_transportDuals_probabilityMeasure {a : ℝ} (ha : a ≠ 0) :
    ¬ IsClosed {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) |
      (ν : Measure (EuclideanSpace ℝ (Fin 1))) ∈
        transportDuals (Measure.dirac (a • EuclideanSpace.single 0 1))} := by
  intro hclosed
  obtain ⟨hmem, hlim, hnot, -⟩ := diracSplitDualProba_tendsto_and_notMem ha
  exact hnot (hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem))

end OneDim

end MeasureTheory

end Papers.arxiv_2501_02602

end
