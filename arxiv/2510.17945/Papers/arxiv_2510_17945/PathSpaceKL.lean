module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Andric, "An Exact Quantile-Energy
   Equality for Terminal Halfspaces in Linear-Gaussian Control with a Discrete-Time Companion,
   KL/Schrodinger Links, and High-Precision Validation", arXiv:2510.17945 (v1),
   https://arxiv.org/abs/2510.17945v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17945.ContinuousControl
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Entropy
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import TauCeti.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Path-Space KL-Energy Identities, Schrödinger Bridge, and SDE Terminal Law

This module formalizes Section 5 (Proposition 1 and the Schrödinger bridge / minimal KL divergence
link) together with the continuous-time linear-Gaussian SDE variation-of-constants terminal law
bridge (equation (1)) of `arXiv:2510.17945v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_17945.controlGirsanovDrift`, `sum_sq_controlGirsanovDrift_eq`,
  `controlledPathMeasure` — Girsanov drift, pointwise quadratic-form identity, and tilted measure.
* `Papers.arxiv_2510_17945.klDiv_controlledPathMeasure_deterministic_memLp`,
  `toReal_klDiv_controlledPathMeasure_deterministic_memLp`,
  `toReal_klDiv_controlledPathMeasure_deterministic_memLp_of_posDef` — Proposition 1(i) for all
  deterministic $u \in L^2([0, T]; \mathbb{R}^m)$.
* `Papers.arxiv_2510_17945.klDiv_controlledPathMeasure_progressive_of_novikov`,
  `toReal_klDiv_controlledPathMeasure_progressive_of_novikov`,
  `toReal_klDiv_controlledPathMeasure_progressive` — Proposition 1(ii) for progressive controls.
* `Papers.arxiv_2510_17945.isLeast_klDiv_controlledPathMeasure_terminalHalfspace_memLp`,
  `sInf_klDiv_controlledPathMeasure_terminalHalfspace_memLp_eq`,
  `isLeast_klDiv_controlledPathMeasure_terminalHalfspace_lti_memLp` — Schrödinger bridge / minimal
  path-space KL divergence over deterministic $L^2$ controls.
* `Papers.arxiv_2510_17945.sdeNoiseIntegral`, `sdeTerminalState`, `hasLaw_sdeNoiseIntegral`,
  `hasLaw_sdeTerminalState_eq_terminalStateLaw`,
  `hasLaw_uncontrolledSdeTerminalState_controlledPathMeasure`,
  `measureReal_uncontrolledSdeTerminalState_terminalHalfspace_eq`,
  `hasLaw_uncontrolledSdeTerminalState_controlledPathMeasure_lti` — SDE terminal law bridge.

## Source correspondence

* Section 2.1 (`\eqref{eq:sde}`): `sdeNoiseIntegral`, `sdeTerminalState`,
  `hasLaw_sdeNoiseIntegral`, `hasLaw_sdeTerminalState_eq_terminalStateLaw`,
  `hasLaw_uncontrolledSdeTerminalState_controlledPathMeasure`,
  `measureReal_uncontrolledSdeTerminalState_terminalHalfspace_eq`,
  `hasLaw_uncontrolledSdeTerminalState_controlledPathMeasure_lti`.
* Section 5: `controlGirsanovDrift`, `sum_sq_controlGirsanovDrift_eq`,
  `controlledPathMeasure`, `klDiv_controlledPathMeasure_deterministic_memLp`,
  `toReal_klDiv_controlledPathMeasure_deterministic_memLp`,
  `klDiv_controlledPathMeasure_progressive_of_novikov`,
  `toReal_klDiv_controlledPathMeasure_progressive_of_novikov`,
  `toReal_klDiv_controlledPathMeasure_progressive`.
* Section 5 (Schrödinger bridge): `isLeast_klDiv_controlledPathMeasure_terminalHalfspace_memLp`,
  `sInf_klDiv_controlledPathMeasure_terminalHalfspace_memLp_eq`,
  `isLeast_klDiv_controlledPathMeasure_terminalHalfspace_lti_memLp`,
  `isLeast_klDiv_controlledPathMeasure_terminalHalfspace`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix TauCeti TauCeti.Real
  TauCeti.Probability
open scoped Topology NNReal ENNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2510_17945

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ## Section 1: Girsanov Drift, Pointwise Norm Identity, and Controlled Path Measure -/

section CoreDefinitions

/-- The Girsanov drift process $\theta_t(\omega) = (\Sigma^{-1/2} B u_t(\omega))_k$ associated
  with a control process $u$ and diffusion square root $\Sigma^{1/2}$. -/
def controlGirsanovDrift (B : Matrix n m ℝ) (S_half : Matrix n n ℝ)
    (u : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m)
    (k : n) (t : ℝ≥0) (ω : MultiWienerSpace n) : ℝ :=
  ((S_half⁻¹ * B).toEuclideanLin (u t ω)).ofLp k

/-- Unfolding lemma for `controlGirsanovDrift`. -/
theorem controlGirsanovDrift_def (B : Matrix n m ℝ) (S_half : Matrix n n ℝ)
    (u : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m)
    (k : n) (t : ℝ≥0) (ω : MultiWienerSpace n) :
    controlGirsanovDrift B S_half u k t ω = ((S_half⁻¹ * B).toEuclideanLin (u t ω)).ofLp k := by
  rfl

/-- For a symmetric diffusion square root $\Sigma^{1/2}$ with $\Sigma = \Sigma^{1/2}
  \Sigma^{1/2}$, the squared Euclidean norm of $\theta_t(\omega) = \Sigma^{-1/2} B u_t(\omega)$
  equals $\langle u_t(\omega), M u_t(\omega) \rangle$ with $M = B^\top \Sigma^{-1} B$. -/
theorem sum_sq_controlGirsanovDrift_eq (B : Matrix n m ℝ) {S_half : Matrix n n ℝ}
    (hSymm : S_half.IsSymm)
    (u : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m) (t : ℝ≥0) (ω : MultiWienerSpace n) :
    (∑ k : n, (controlGirsanovDrift B S_half u k t ω) ^ 2) =
      ⟪u t ω, (effortMatrix B (S_half * S_half)).toEuclideanLin (u t ω)⟫ := by
  let θ : EuclideanSpace ℝ n := (S_half⁻¹ * B).toEuclideanLin (u t ω)
  have hnorm : (∑ k : n, (controlGirsanovDrift B S_half u k t ω) ^ 2) = ⟪θ, θ⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [θ, controlGirsanovDrift_def, sq]
  rw [hnorm]
  have htrans : (S_half⁻¹ * B)ᵀ = Bᵀ * S_half⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSymm.eq]
  have hadj : (S_half⁻¹ * B).toEuclideanLin.adjoint = (Bᵀ * S_half⁻¹).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, htrans]
  have hmat : Bᵀ * S_half⁻¹ * (S_half⁻¹ * B) = effortMatrix B (S_half * S_half) := by
    rw [effortMatrix_def, Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
  rw [← LinearMap.adjoint_inner_right, hadj, ← LinearMap.comp_apply, ← toEuclideanLin_mul, hmat]

omit [Fintype m] [DecidableEq m] in
private theorem sqrt_posDef_props {S : Matrix n n ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).IsSymm ∧ CFC.sqrt S * CFC.sqrt S = S ∧ IsUnit (CFC.sqrt S).det := by
  have hsymm : (CFC.sqrt S).IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hmul : CFC.sqrt S * CFC.sqrt S = S := by
    simpa only [hsymm.eq] using hS.posSemidef.sqrt_mul_transpose_sqrt
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  rw [← hmul, Matrix.det_mul] at hSdet
  exact ⟨hsymm, hmul, isUnit_of_mul_isUnit_left hSdet⟩

omit [Fintype m] [DecidableEq m] in
private theorem posDef_mul_self_of_isSymm_isUnit_det {S_half : Matrix n n ℝ}
    (hSymm : S_half.IsSymm) (hUnit : IsUnit S_half.det) :
    (S_half * S_half).PosDef := by
  have h1 : S_half * S_half = S_halfᴴ * S_half := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSymm.eq]
  rw [h1]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.posSemidef_conjTranspose_mul_self S_half).isHermitian fun x hx ↦ ?_
  have hdot : star x ⬝ᵥ ((S_halfᴴ * S_half) *ᵥ x) = star (S_half *ᵥ x) ⬝ᵥ (S_half *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [hdot]
  refine (Matrix.dotProduct_star_self_pos_iff (v := S_half *ᵥ x)).mpr fun hzero ↦ hx ?_
  rw [← Matrix.one_mulVec x, ← Matrix.nonsing_inv_mul _ hUnit, ← Matrix.mulVec_mulVec, hzero,
    Matrix.mulVec_zero]

/-- Canonical positive-definite square-root version of `sum_sq_controlGirsanovDrift_eq`. -/
theorem sum_sq_controlGirsanovDrift_sqrt_eq (B : Matrix n m ℝ) {S : Matrix n n ℝ}
    (hS : S.PosDef) (u : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m)
    (t : ℝ≥0) (ω : MultiWienerSpace n) :
    (∑ k : n, (controlGirsanovDrift B (CFC.sqrt S) u k t ω) ^ 2) =
      ⟪u t ω, (effortMatrix B S).toEuclideanLin (u t ω)⟫ := by
  obtain ⟨hsymm, hmul, _⟩ := sqrt_posDef_props hS
  simpa only [hmul] using sum_sq_controlGirsanovDrift_eq B hsymm u t ω

/-- The Girsanov-tilted path-space probability measure $\mathbb{P}_u$ on `MultiWienerSpace n`
  induced by a control process $u$ over horizon $T$. -/
def controlledPathMeasure (B : Matrix n m ℝ) (S_half : Matrix n n ℝ)
    (u : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m) (T : ℝ≥0) :
    Measure (MultiWienerSpace n) :=
  multiGirsanovMeasure (controlGirsanovDrift B S_half u) T

/-- Unfolding lemma for `controlledPathMeasure`. -/
theorem controlledPathMeasure_def (B : Matrix n m ℝ) (S_half : Matrix n n ℝ)
    (u : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m) (T : ℝ≥0) :
    controlledPathMeasure B S_half u T =
      multiGirsanovMeasure (controlGirsanovDrift B S_half u) T := by
  rfl

end CoreDefinitions

/-! ## Section 2: Proposition 1(i) — Deterministic $L^2$ Path-Space KL-Energy Identity -/

section DeterministicKL

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem setIntegral_nnvolume_Ioc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (T : ℝ≥0) (hf : Measurable f) :
    (∫ s in Set.Ioc 0 T, f (s : ℝ) ∂nnvolume) = ∫ t in (0 : ℝ)..(T : ℝ), f t := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg]
  have hmap : (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (T : ℝ)) =
      (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Ioc (0 : ℝ) (T : ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T := by
    ext s; simp [Set.mem_Ioc]
  have h1 : (∫ t in Ioc (0 : ℝ) (T : ℝ), f t) =
      ∫ t in Ioc (0 : ℝ) (T : ℝ), f t ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by rw [← hmap]
  rw [h1, setIntegral_map measurableSet_Ioc hf.aestronglyMeasurable
    NNReal.continuous_coe.aemeasurable, hpre]

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
private theorem memLp_nnvolume_Ioc_of_memLp_Icc {u : ℝ → EuclideanSpace ℝ m}
    (hu_meas : Measurable u) {T : ℝ≥0}
    (hu_L2 : MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :
    MemLp (fun s : ℝ≥0 ↦ if s ∈ Set.Ioc 0 T then u (s : ℝ) else 0) 2 nnvolume := by
  let u_T (s : ℝ≥0) : EuclideanSpace ℝ m := if s ∈ Set.Ioc 0 T then u (s : ℝ) else 0
  have hu_T_meas : Measurable u_T :=
    (hu_meas.comp NNReal.continuous_coe.measurable).ite measurableSet_Ioc measurable_const
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hu_T_meas.aestronglyMeasurable]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T := by
    ext s; simp [Set.mem_Ioc]
  have hlin : (∫⁻ s : ℝ≥0, ‖u_T s‖ₑ ^ (2 : ℝ≥0∞).toReal ∂nnvolume) =
      ∫⁻ r in Ioc (0 : ℝ) (T : ℝ), ‖u r‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume := by
    have h1 : (∫⁻ s : ℝ≥0, ‖u_T s‖ₑ ^ (2 : ℝ≥0∞).toReal ∂nnvolume) =
        ∫⁻ s in Set.Ioc 0 T, ‖u (s : ℝ)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂nnvolume := by
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun s ↦ ?_
      dsimp only [u_T]; by_cases hs : s ∈ Set.Ioc 0 T <;> simp [hs]
    have hmap : (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (T : ℝ)) =
        (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Ioc (0 : ℝ) (T : ℝ)) := by
      rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]
    rw [h1, hmap, setLIntegral_map measurableSet_Ioc
      (hu_meas.eNorm.pow_const _) NNReal.continuous_coe.measurable, hpre]
  rw [hlin]
  have hfin : eLpNorm u 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) < ⊤ := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hu_L2.eLpNorm_lt_top
  rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hu_meas.aestronglyMeasurable] at hfin

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
private theorem memLp_Icc_of_bdd_Ioc {u : ℝ → EuclideanSpace ℝ m} (hu_meas : Measurable u)
    {T : ℝ≥0} {K : ℝ} (hu_bdd : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ‖u s‖ ≤ K) :
    MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact MemLp.of_bound hu_meas.aestronglyMeasurable K
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hu_bdd s hs)

private theorem measurable_and_memLp_controlGirsanovDrift_deterministic
    (B : Matrix n m ℝ) (S_half : Matrix n n ℝ) {u : ℝ → EuclideanSpace ℝ m}
    (hu_meas : Measurable u) {T : ℝ≥0}
    (hu_L2 : MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :
    let u_T : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m :=
      fun t _ ↦ if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0
    (∀ k : n, Measurable (fun s : ℝ≥0 ↦ controlGirsanovDrift B S_half u_T k s 0)) ∧
    (∀ k : n, ∀ t : ℝ≥0,
      MemLp (fun s : ℝ≥0 ↦ controlGirsanovDrift B S_half u_T k s 0) 2 (timeMeasure t)) := by
  intro u_T
  let L := (S_half⁻¹ * B).toEuclideanLin.toContinuousLinearMap
  have hu_T_L2 := memLp_nnvolume_Ioc_of_memLp_Icc hu_meas hu_L2
  have hu_T_meas : Measurable (fun s : ℝ≥0 ↦ u_T s 0) :=
    (hu_meas.comp NNReal.continuous_coe.measurable).ite measurableSet_Ioc measurable_const
  have hmeas (k : n) : Measurable (fun s : ℝ≥0 ↦ controlGirsanovDrift B S_half u_T k s 0) :=
    ((PiLp.continuous_ofLp 2 _).measurable.eval.comp L.continuous.measurable).comp hu_T_meas
  refine ⟨hmeas, fun k t ↦ ?_⟩
  have hfull : MemLp (fun s : ℝ≥0 ↦ controlGirsanovDrift B S_half u_T k s 0) 2 nnvolume := by
    refine (hu_T_L2.norm.const_mul ‖L‖).mono' (hmeas k).aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [controlGirsanovDrift_def, Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (L (u_T s 0)) k).trans (L.le_opNorm (u_T s 0))
  exact hfull.mono_measure (by rw [timeMeasure_def, ← nnvolume_def]; exact Measure.restrict_le_self)

/-- **Proposition 1(i) — Deterministic $L^2$ Path-Space KL-Energy Identity (`ℝ≥0∞` form)**:
  for a symmetric diffusion square root $\Sigma^{1/2}$ with $\Sigma = \Sigma^{1/2} \Sigma^{1/2}$
  and any deterministic measurable control $u \in L^2([0, T]; \mathbb{R}^m)$,
  $D_{\mathrm{KL}}(\mathbb{P}_u \,\|\, \mathbb{P}_0) = \mathrm{ENNReal.ofReal}(E(u))$. -/
theorem klDiv_controlledPathMeasure_deterministic_memLp
    (B : Matrix n m ℝ) {S_half : Matrix n n ℝ} (hSymm : S_half.IsSymm)
    {u : ℝ → EuclideanSpace ℝ m} (hu_meas : Measurable u) {T : ℝ≥0}
    (hu_L2 : MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :
    InformationTheory.klDiv
      (controlledPathMeasure B S_half
        (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦ if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0) T)
      (multiWienerMeasure n) =
      ENNReal.ofReal (controlEnergy (effortMatrix B (S_half * S_half)) (T : ℝ) u) := by
  let u_T : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m :=
    fun t _ ↦ if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0
  let h : n → ℝ≥0 → ℝ := fun k s ↦ controlGirsanovDrift B S_half u_T k s 0
  obtain ⟨hm, hL2⟩ :=
    measurable_and_memLp_controlGirsanovDrift_deterministic B S_half hu_meas hu_L2
  have hH_eq : controlGirsanovDrift B S_half u_T = fun k s (_ : MultiWienerSpace n) ↦ h k s := by
    ext k s ω; rfl
  rw [controlledPathMeasure_def, hH_eq, klDiv_multiGirsanovMeasure_deterministic_eq h hm hL2 T]
  congr 1; rw [controlEnergy_def]; congr 1
  have hint (k : n) : IntegrableOn (fun s : ℝ≥0 ↦ (h k s) ^ 2) (Set.Ioc 0 T) nnvolume := by
    have h2 := (hL2 k T).integrable_sq; rwa [timeMeasure_def, ← nnvolume_def] at h2
  rw [← integral_finsetSum Finset.univ fun k _ ↦ hint k]
  have hcongr : (∫ s in Set.Ioc 0 T, (∑ k : n, (h k s) ^ 2) ∂nnvolume) =
      ∫ s in Set.Ioc 0 T,
        ⟪u (s : ℝ), (effortMatrix B (S_half * S_half)).toEuclideanLin (u (s : ℝ))⟫ ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      change (∑ k : n, (controlGirsanovDrift B S_half u_T k s 0) ^ 2) = _
      rw [sum_sq_controlGirsanovDrift_eq B hSymm u_T s 0]; simp only [u_T, hs, ↓reduceIte]
  rw [hcongr]
  have hq_meas : Measurable
      (fun r : ℝ ↦ ⟪u r, (effortMatrix B (S_half * S_half)).toEuclideanLin (u r)⟫) :=
    (Continuous.inner continuous_id
      (effortMatrix B (S_half * S_half)).toEuclideanLin.toContinuousLinearMap.continuous
      ).measurable.comp hu_meas
  exact setIntegral_nnvolume_Ioc_eq_intervalIntegral T hq_meas

/-- **Proposition 1(i) — Deterministic $L^2$ Path-Space KL-Energy Identity (real form)**. -/
theorem toReal_klDiv_controlledPathMeasure_deterministic_memLp
    (B : Matrix n m ℝ) {S_half : Matrix n n ℝ} (hSymm : S_half.IsSymm)
    {u : ℝ → EuclideanSpace ℝ m} (hu_meas : Measurable u) {T : ℝ≥0}
    (hu_L2 : MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :
    (InformationTheory.klDiv
      (controlledPathMeasure B S_half
        (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦ if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0) T)
      (multiWienerMeasure n)).toReal =
      controlEnergy (effortMatrix B (S_half * S_half)) (T : ℝ) u := by
  rw [klDiv_controlledPathMeasure_deterministic_memLp B hSymm hu_meas hu_L2]
  refine ENNReal.toReal_ofReal ?_
  rw [controlEnergy_def]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg T.coe_nonneg fun s _ ↦ ?_)
  rw [← sum_sq_controlGirsanovDrift_eq B hSymm (fun _ _ ↦ u s) 0 0]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- **Proposition 1(i) ($\Sigma \succ 0$ canonical square-root real form)**. -/
theorem toReal_klDiv_controlledPathMeasure_deterministic_memLp_of_posDef
    (B : Matrix n m ℝ) {S : Matrix n n ℝ} (hS : S.PosDef)
    {u : ℝ → EuclideanSpace ℝ m} (hu_meas : Measurable u) {T : ℝ≥0}
    (hu_L2 : MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :
    (InformationTheory.klDiv
      (controlledPathMeasure B (CFC.sqrt S)
        (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦ if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0) T)
      (multiWienerMeasure n)).toReal =
      controlEnergy (effortMatrix B S) (T : ℝ) u := by
  obtain ⟨hsymm, hmul, _⟩ := sqrt_posDef_props hS
  simpa only [hmul] using
    toReal_klDiv_controlledPathMeasure_deterministic_memLp B hsymm hu_meas hu_L2

/-- **Bounded deterministic special case of Proposition 1(i)**. -/
theorem toReal_klDiv_controlledPathMeasure_deterministic
    (B : Matrix n m ℝ) {S_half : Matrix n n ℝ} (hSymm : S_half.IsSymm)
    {u : ℝ → EuclideanSpace ℝ m} (hu_meas : Measurable u) {T : ℝ≥0} {K : ℝ}
    (hu_bdd : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ‖u s‖ ≤ K) :
    (InformationTheory.klDiv
      (controlledPathMeasure B S_half
        (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦ if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0) T)
      (multiWienerMeasure n)).toReal =
      controlEnergy (effortMatrix B (S_half * S_half)) (T : ℝ) u :=
  toReal_klDiv_controlledPathMeasure_deterministic_memLp B hSymm hu_meas
    (memLp_Icc_of_bdd_Ioc hu_meas hu_bdd)

end DeterministicKL

/-! ## Section 3: Proposition 1(ii) — Progressive Path-Space KL-Energy Identity -/

section ProgressiveKL

/-- Almost everywhere under `multiWienerMeasure n`, `multiQuadVar` of the control Girsanov drift
  equals the pathwise time integral $\int_0^T \langle u_s(\omega), M u_s(\omega) \rangle \, ds$. -/
theorem multiQuadVar_controlGirsanovDrift_ae_eq
    (B : Matrix n m ℝ) {S_half : Matrix n n ℝ} (hSymm : S_half.IsSymm)
    {u : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m}
    (hu : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration n) (multiWienerMeasure n)
      (controlGirsanovDrift B S_half u k)) (T : ℝ≥0) :
    multiQuadVar (controlGirsanovDrift B S_half u) T =ᵐ[multiWienerMeasure n]
      fun ω ↦ ∫ s in Set.Ioc 0 T,
        ⟪u s ω, (effortMatrix B (S_half * S_half)).toEuclideanLin (u s ω)⟫ ∂nnvolume := by
  have hall : ∀ᵐ ω ∂(multiWienerMeasure n), ∀ k : n,
      IntegrableOn (fun s ↦ (controlGirsanovDrift B S_half u k s ω) ^ 2)
        (Set.Ioc 0 T) nnvolume :=
    ae_all_iff.mpr fun k ↦ (hu k).ae_integrableOn_sq.mono fun ω hω ↦ hω T
  filter_upwards [hall] with ω hω
  rw [multiQuadVar_apply]; simp_rw [itoQuadVar_apply]
  rw [← integral_finsetSum Finset.univ fun k _ ↦ hω k]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
    sum_sq_controlGirsanovDrift_eq B hSymm u s ω

/-- **Proposition 1(ii) — Progressive Path-Space KL-Energy Identity (`ℝ≥0∞` form)**:
  under Novikov's condition and finite expected $M$-energy under $\mathbb{P}_u$,
  $D_{\mathrm{KL}}(\mathbb{P}_u \,\|\, \mathbb{P}_0) = \mathrm{ENNReal.ofReal}\!\left(
  \frac{1}{2}\,\mathbb{E}_{\mathbb{P}_u}\!\left[\int_0^T \langle u_s, M u_s \rangle \,
  ds\right]\right)$. -/
theorem klDiv_controlledPathMeasure_progressive_of_novikov
    (B : Matrix n m ℝ) {S_half : Matrix n n ℝ} (hSymm : S_half.IsSymm)
    {u : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m}
    (hu : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration n) (multiWienerMeasure n)
      (controlGirsanovDrift B S_half u k)) {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * ∫ s in Set.Ioc 0 T,
        ⟪u s ω, (effortMatrix B (S_half * S_half)).toEuclideanLin (u s ω)⟫ ∂nnvolume))
      (multiWienerMeasure n))
    (hInt : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T,
        ⟪u s ω, (effortMatrix B (S_half * S_half)).toEuclideanLin (u s ω)⟫ ∂nnvolume)
      (controlledPathMeasure B S_half u T)) :
    InformationTheory.klDiv (controlledPathMeasure B S_half u T) (multiWienerMeasure n) =
      ENNReal.ofReal ((1 / 2) * ∫ ω, (∫ s in Set.Ioc 0 T,
          ⟪u s ω, (effortMatrix B (S_half * S_half)).toEuclideanLin (u s ω)⟫ ∂nnvolume)
        ∂(controlledPathMeasure B S_half u T)) := by
  let H := controlGirsanovDrift B S_half u
  let Q := multiGirsanovMeasure H T
  have hae_P : multiQuadVar H T =ᵐ[multiWienerMeasure n]
      fun ω ↦ ∫ s in Set.Ioc 0 T,
        ⟪u s ω, (effortMatrix B (S_half * S_half)).toEuclideanLin (u s ω)⟫ ∂nnvolume :=
    multiQuadVar_controlGirsanovDrift_ae_eq B hSymm hu T
  have hNov' : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure n) :=
    hNov.congr (hae_P.symm.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hae_Q : multiQuadVar H T =ᵐ[Q]
      fun ω ↦ ∫ s in Set.Ioc 0 T,
        ⟪u s ω, (effortMatrix B (S_half * S_half)).toEuclideanLin (u s ω)⟫ ∂nnvolume :=
    (multiGirsanovMeasure_absolutelyContinuous H T).ae_le hae_P
  rw [controlledPathMeasure_def,
    klDiv_multiGirsanovMeasure_eq_of_integrable hu hNov' (hInt.congr hae_Q.symm),
    integral_congr_ae hae_Q]

/-- **Proposition 1(ii) — Progressive Path-Space KL-Energy Identity (real form)**. -/
theorem toReal_klDiv_controlledPathMeasure_progressive_of_novikov
    (B : Matrix n m ℝ) {S_half : Matrix n n ℝ} (hSymm : S_half.IsSymm)
    {u : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m}
    (hu : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration n) (multiWienerMeasure n)
      (controlGirsanovDrift B S_half u k)) {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * ∫ s in Set.Ioc 0 T,
        ⟪u s ω, (effortMatrix B (S_half * S_half)).toEuclideanLin (u s ω)⟫ ∂nnvolume))
      (multiWienerMeasure n))
    (hInt : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T,
        ⟪u s ω, (effortMatrix B (S_half * S_half)).toEuclideanLin (u s ω)⟫ ∂nnvolume)
      (controlledPathMeasure B S_half u T)) :
    (InformationTheory.klDiv (controlledPathMeasure B S_half u T) (multiWienerMeasure n)).toReal =
      (1 / 2) * ∫ ω, (∫ s in Set.Ioc 0 T,
          ⟪u s ω, (effortMatrix B (S_half * S_half)).toEuclideanLin (u s ω)⟫ ∂nnvolume)
        ∂(controlledPathMeasure B S_half u T) := by
  rw [klDiv_controlledPathMeasure_progressive_of_novikov B hSymm hu hNov hInt]
  refine ENNReal.toReal_ofReal (mul_nonneg (by norm_num) ?_)
  refine integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Ioc fun s _ ↦ ?_
  rw [← sum_sq_controlGirsanovDrift_eq B hSymm u s ω]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- **Proposition 1(ii) ($\Sigma \succ 0$ canonical square-root real form)**. -/
theorem toReal_klDiv_controlledPathMeasure_progressive_of_novikov_of_posDef
    (B : Matrix n m ℝ) {S : Matrix n n ℝ} (hS : S.PosDef)
    {u : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m}
    (hu : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration n) (multiWienerMeasure n)
      (controlGirsanovDrift B (CFC.sqrt S) u k)) {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * ∫ s in Set.Ioc 0 T,
        ⟪u s ω, (effortMatrix B S).toEuclideanLin (u s ω)⟫ ∂nnvolume))
      (multiWienerMeasure n))
    (hInt : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T,
        ⟪u s ω, (effortMatrix B S).toEuclideanLin (u s ω)⟫ ∂nnvolume)
      (controlledPathMeasure B (CFC.sqrt S) u T)) :
    (InformationTheory.klDiv
      (controlledPathMeasure B (CFC.sqrt S) u T) (multiWienerMeasure n)).toReal =
      (1 / 2) * ∫ ω,
        (∫ s in Set.Ioc 0 T, ⟪u s ω, (effortMatrix B S).toEuclideanLin (u s ω)⟫ ∂nnvolume)
        ∂(controlledPathMeasure B (CFC.sqrt S) u T) := by
  obtain ⟨hsymm, hmul, _⟩ := sqrt_posDef_props hS
  simpa only [hmul] using toReal_klDiv_controlledPathMeasure_progressive_of_novikov B hsymm hu
    (by simpa only [hmul] using hNov) (by simpa only [hmul] using hInt)

/-- **Uniformly bounded progressive special case of Proposition 1(ii)**. -/
theorem toReal_klDiv_controlledPathMeasure_progressive
    (B : Matrix n m ℝ) {S_half : Matrix n n ℝ} (hSymm : S_half.IsSymm)
    {u : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m}
    (hu : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration n) (multiWienerMeasure n)
      (controlGirsanovDrift B S_half u k)) {T : ℝ≥0} {K : ℝ}
    (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |controlGirsanovDrift B S_half u k s ω| ≤ K) :
    (InformationTheory.klDiv (controlledPathMeasure B S_half u T) (multiWienerMeasure n)).toReal =
      (1 / 2) * ∫ ω, (∫ s in Set.Ioc 0 T,
          ⟪u s ω, (effortMatrix B (S_half * S_half)).toEuclideanLin (u s ω)⟫ ∂nnvolume)
        ∂(controlledPathMeasure B S_half u T) := by
  rw [controlledPathMeasure_def, klDiv_multiGirsanovMeasure_eq_of_bdd_on_Ioc hu hbdd,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (integral_nonneg fun ω ↦ multiQuadVar_nonneg _ T ω))]
  congr 1
  exact integral_congr_ae ((multiGirsanovMeasure_absolutelyContinuous _ T).ae_le
    (multiQuadVar_controlGirsanovDrift_ae_eq B hSymm hu T))

end ProgressiveKL

/-! ## Section 4: Schrödinger Bridge / Minimal Path-Space KL Divergence -/

section SchrodingerBridge

omit [Fintype n] [DecidableEq n] in
private theorem integrableOn_Icc_of_memLp_Icc
    {T : ℝ} (M : Matrix m m ℝ) {u : ℝ → EuclideanSpace ℝ m}
    (hu_L2 : MemLp u 2 (volume.restrict (Icc 0 T))) :
    IntegrableOn u (Icc 0 T) ∧
      IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hu_L2.integrable one_le_two, ?_⟩
  let L := M.toEuclideanLin.toContinuousLinearMap
  have hmeas : AEStronglyMeasurable (fun s ↦ ⟪u s, L (u s)⟫) (volume.restrict (Icc 0 T)) :=
    (Continuous.inner continuous_id L.continuous).comp_aestronglyMeasurable
      hu_L2.aestronglyMeasurable
  refine (hu_L2.norm.integrable_sq.const_mul ‖L‖).mono' hmeas (.of_forall fun s ↦ ?_)
  calc ‖⟪u s, L (u s)⟫‖ ≤ ‖u s‖ * ‖L (u s)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u s‖ * (‖L‖ * ‖u s‖) := mul_le_mul_of_nonneg_left (L.le_opNorm (u s)) (norm_nonneg _)
    _ = ‖L‖ * ‖u s‖ ^ 2 := by ring

/-- **Schrödinger Bridge / Minimal Path-Space KL Divergence over All Deterministic $L^2$ Controls**:
  the minimum of $D_{\mathrm{KL}}(\mathbb{P}_u \,\|\, \mathbb{P}_0)$ over all deterministic
  measurable $u \in L^2([0, T]; \mathbb{R}^m)$ achieving
  $\mathbb{P}_u(\langle w, X_T \rangle \ge a) = p_1$ is attained by the Moore-Penrose
  matched-filter control $u^+$ and equals $(\Phi^{-1}(p_1) - \Phi^{-1}(p_0))^2 / (2 R_T^2(w))$. -/
theorem isLeast_klDiv_controlledPathMeasure_terminalHalfspace_memLp
    {T : ℝ≥0} {Ψ : ℝ → ℝ → Matrix n n ℝ} (hΨ : Continuous fun t ↦ Ψ (T : ℝ) t)
    (B : Matrix n m ℝ) {S_half : Matrix n n ℝ} (hSymm : S_half.IsSymm)
    (hUnit : IsUnit S_half.det) (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ (S_half * S_half) (T : ℝ)).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B
      (effortMatrix B (S_half * S_half)) (T : ℝ)).toEuclideanLin w⟫) :
    IsLeast ((fun u : ℝ → EuclideanSpace ℝ m ↦ (InformationTheory.klDiv
            (controlledPathMeasure B S_half
              (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦
                if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0) T)
            (multiWienerMeasure n)).toReal) ''
        {u : ℝ → EuclideanSpace ℝ m |
          Measurable u ∧ MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))) ∧
            terminalHalfspaceProb Ψ B (S_half * S_half) (T : ℝ) x₀ w a u = p₁})
      (minControlEnergyFormula
        (pseudoControllabilityGramian Ψ B (effortMatrix B (S_half * S_half)) (T : ℝ))
        (terminalCovariance Ψ (S_half * S_half) (T : ℝ)) w
        (terminalHalfspaceProb Ψ B (S_half * S_half) (T : ℝ) x₀ w a 0) p₁) := by
  let S := S_half * S_half; let M := effortMatrix B S
  have hS_posDef := posDef_mul_self_of_isSymm_isUnit_det hSymm hUnit
  have hM_psd := posSemidef_effortMatrix B hS_posDef.posSemidef
  have hBM := mul_moorePenrosePseudoInv_mul_effortMatrix B hS_posDef
  have hV_psd := posSemidef_terminalCovariance Ψ hS_posDef.posSemidef T.coe_nonneg hΨ
  let p₀ := terminalHalfspaceProb Ψ B S (T : ℝ) x₀ w a 0
  let u_star := pseudoMatchedFilterControl Ψ B M (terminalCovariance Ψ S (T : ℝ)) (T : ℝ) w p₀ p₁
  have hu_cont :=
    continuous_pseudoMatchedFilterControl Ψ B M (terminalCovariance Ψ S (T : ℝ)) (T : ℝ) w p₀ p₁ hΨ
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).image hu_cont
    |>.isBounded.exists_norm_le
  have hu_star_L2 := memLp_Icc_of_bdd_Ioc hu_cont.measurable (T := T) (K := max C 0) fun s hs ↦
    (hC (u_star s) ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩).trans (le_max_left C 0)
  have hstar_kl : (InformationTheory.klDiv
        (controlledPathMeasure B S_half (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦
            if t ∈ Set.Ioc 0 T then u_star (t : ℝ) else 0) T) (multiWienerMeasure n)).toReal =
      minControlEnergyFormula (pseudoControllabilityGramian Ψ B M (T : ℝ))
        (terminalCovariance Ψ S (T : ℝ)) w p₀ p₁ := by
    rw [toReal_klDiv_controlledPathMeasure_deterministic_memLp B hSymm hu_cont.measurable
      hu_star_L2]
    exact controlEnergy_pseudoMatchedFilterControl Ψ B
      (Matrix.isHermitian_iff_isSymm.mp hM_psd.isHermitian)
      (terminalCovariance Ψ S (T : ℝ)) (T : ℝ) w p₀ p₁ hΨ hwV hwW
  refine ⟨⟨u_star, ⟨hu_cont.measurable, hu_star_L2,
    terminalHalfspaceProb_pseudoMatchedFilterControl Ψ B S M (T : ℝ) x₀ w a hΨ hV_psd hwV hwW hp₁⟩,
    hstar_kl⟩, ?_⟩
  rintro _ ⟨u, ⟨hu_meas, hu_L2, hu_prob⟩, rfl⟩
  dsimp only
  rw [toReal_klDiv_controlledPathMeasure_deterministic_memLp B hSymm hu_meas hu_L2]
  obtain ⟨hu_int, huM_int⟩ := integrableOn_Icc_of_memLp_Icc M hu_L2
  exact minControlEnergyFormula_le_controlEnergy_singular
    Ψ B S hM_psd hBM T.coe_nonneg hΨ x₀ w a hp₁ hV_psd hwV hwW hu_int huM_int hu_prob

/-- **Infimum form of the $L^2$ Schrödinger Bridge / Minimal Path-Space KL Divergence**. -/
theorem sInf_klDiv_controlledPathMeasure_terminalHalfspace_memLp_eq
    {T : ℝ≥0} {Ψ : ℝ → ℝ → Matrix n n ℝ} (hΨ : Continuous fun t ↦ Ψ (T : ℝ) t)
    (B : Matrix n m ℝ) {S_half : Matrix n n ℝ} (hSymm : S_half.IsSymm)
    (hUnit : IsUnit S_half.det) (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ (S_half * S_half) (T : ℝ)).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B
      (effortMatrix B (S_half * S_half)) (T : ℝ)).toEuclideanLin w⟫) :
    sInf ((fun u : ℝ → EuclideanSpace ℝ m ↦ (InformationTheory.klDiv
            (controlledPathMeasure B S_half
              (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦
                if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0) T)
            (multiWienerMeasure n)).toReal) ''
        {u : ℝ → EuclideanSpace ℝ m |
          Measurable u ∧ MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))) ∧
            terminalHalfspaceProb Ψ B (S_half * S_half) (T : ℝ) x₀ w a u = p₁}) =
      minControlEnergyFormula
        (pseudoControllabilityGramian Ψ B (effortMatrix B (S_half * S_half)) (T : ℝ))
        (terminalCovariance Ψ (S_half * S_half) (T : ℝ)) w
        (terminalHalfspaceProb Ψ B (S_half * S_half) (T : ℝ) x₀ w a 0) p₁ :=
  (isLeast_klDiv_controlledPathMeasure_terminalHalfspace_memLp
    hΨ B hSymm hUnit x₀ w a hp₁ hwV hwW).csInf_eq

/-- **LTI Schrödinger Bridge / Minimal Path-Space KL Divergence Corollary** directly in terms of
  $(A, B, \Sigma)$ with $\Sigma \succ 0$ (using $\Sigma^{1/2} = \mathrm{CFC.sqrt}(\Sigma)$). -/
theorem isLeast_klDiv_controlledPathMeasure_terminalHalfspace_lti_memLp
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {S : Matrix n n ℝ} (hS : S.PosDef)
    {T : ℝ≥0} (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hwV : 0 < ⟪w, (ltiTerminalCovariance A S (T : ℝ)).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian (ltiTransition A) B
      (effortMatrix B S) (T : ℝ)).toEuclideanLin w⟫) :
    IsLeast ((fun u : ℝ → EuclideanSpace ℝ m ↦ (InformationTheory.klDiv
            (controlledPathMeasure B (CFC.sqrt S)
              (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦
                if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0) T)
            (multiWienerMeasure n)).toReal) ''
        {u : ℝ → EuclideanSpace ℝ m |
          Measurable u ∧ MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))) ∧
            terminalHalfspaceProb (ltiTransition A) B S (T : ℝ) x₀ w a u = p₁})
      (minControlEnergyFormula
        (pseudoControllabilityGramian (ltiTransition A) B (effortMatrix B S) (T : ℝ))
        (ltiTerminalCovariance A S (T : ℝ)) w
        (terminalHalfspaceProb (ltiTransition A) B S (T : ℝ) x₀ w a 0) p₁) := by
  obtain ⟨hsymm, hmul, hunit⟩ := sqrt_posDef_props hS
  have hres := isLeast_klDiv_controlledPathMeasure_terminalHalfspace_memLp
    (continuous_ltiTransition A (T : ℝ)) B hsymm hunit
    x₀ w a hp₁ (by simpa only [hmul, ltiTerminalCovariance_def] using hwV)
    (by simpa only [hmul] using hwW)
  simpa only [hmul, ltiTerminalCovariance_def] using hres

/-- **Bounded deterministic Schrödinger Bridge / Minimal Path-Space KL Divergence Corollary**. -/
theorem isLeast_klDiv_controlledPathMeasure_terminalHalfspace
    {T : ℝ≥0} {Ψ : ℝ → ℝ → Matrix n n ℝ} (hΨ : Continuous fun t ↦ Ψ (T : ℝ) t)
    (B : Matrix n m ℝ) {S_half : Matrix n n ℝ} (hSymm : S_half.IsSymm)
    (hUnit : IsUnit S_half.det) (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ (S_half * S_half) (T : ℝ)).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B
      (effortMatrix B (S_half * S_half)) (T : ℝ)).toEuclideanLin w⟫) :
    IsLeast ((fun u : ℝ → EuclideanSpace ℝ m ↦ (InformationTheory.klDiv
            (controlledPathMeasure B S_half
              (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦
                if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0) T)
            (multiWienerMeasure n)).toReal) ''
        {u : ℝ → EuclideanSpace ℝ m |
          Measurable u ∧ (∃ K ≥ 0, ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ‖u s‖ ≤ K) ∧
            terminalHalfspaceProb Ψ B (S_half * S_half) (T : ℝ) x₀ w a u = p₁})
      (minControlEnergyFormula
        (pseudoControllabilityGramian Ψ B (effortMatrix B (S_half * S_half)) (T : ℝ))
        (terminalCovariance Ψ (S_half * S_half) (T : ℝ)) w
        (terminalHalfspaceProb Ψ B (S_half * S_half) (T : ℝ) x₀ w a 0) p₁) := by
  let S := S_half * S_half; let M := effortMatrix B S
  have hS_posDef := posDef_mul_self_of_isSymm_isUnit_det hSymm hUnit
  have hM_psd := posSemidef_effortMatrix B hS_posDef.posSemidef
  have hV_psd := posSemidef_terminalCovariance Ψ hS_posDef.posSemidef T.coe_nonneg hΨ
  let p₀ := terminalHalfspaceProb Ψ B S (T : ℝ) x₀ w a 0
  let u_star := pseudoMatchedFilterControl Ψ B M (terminalCovariance Ψ S (T : ℝ)) (T : ℝ) w p₀ p₁
  have hu_cont :=
    continuous_pseudoMatchedFilterControl Ψ B M (terminalCovariance Ψ S (T : ℝ)) (T : ℝ) w p₀ p₁ hΨ
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).image hu_cont
    |>.isBounded.exists_norm_le
  have hstar_bdd : ∃ K ≥ 0, ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ‖u_star s‖ ≤ K :=
    ⟨max C 0, le_max_right C 0, fun s hs ↦
      (hC (u_star s) ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩).trans (le_max_left C 0)⟩
  refine ⟨⟨u_star, ⟨hu_cont.measurable, hstar_bdd,
    terminalHalfspaceProb_pseudoMatchedFilterControl Ψ B S M (T : ℝ) x₀ w a hΨ hV_psd hwV hwW hp₁⟩,
    ?_⟩, ?_⟩
  · obtain ⟨K, _, hKbdd⟩ := hstar_bdd
    dsimp only
    rw [toReal_klDiv_controlledPathMeasure_deterministic B hSymm hu_cont.measurable hKbdd]
    exact controlEnergy_pseudoMatchedFilterControl Ψ B
      (Matrix.isHermitian_iff_isSymm.mp hM_psd.isHermitian)
      (terminalCovariance Ψ S (T : ℝ)) (T : ℝ) w p₀ p₁ hΨ hwV hwW
  · have hleast := isLeast_klDiv_controlledPathMeasure_terminalHalfspace_memLp
      hΨ B hSymm hUnit x₀ w a hp₁ hwV hwW
    rintro _ ⟨u, ⟨hu_meas, ⟨K, _, hu_bdd⟩, hu_prob⟩, rfl⟩
    exact hleast.2 ⟨u, ⟨hu_meas, memLp_Icc_of_bdd_Ioc hu_meas hu_bdd, hu_prob⟩, rfl⟩

end SchrodingerBridge

/-! ## Section 5: Continuous-Time SDE Variation-of-Constants Terminal Law Bridge -/

section SDETerminalLaw

omit [DecidableEq n] in
/-- The stochastic convolution noise integral
  $\int_0^T \Psi(T, s) \Sigma^{1/2} \, dW_s(\omega) \in \mathbb{R}^n$ on `MultiWienerSpace n`,
  evaluated coordinatewise via `multiItoIntegral`. -/
def sdeNoiseIntegral (Ψ : ℝ → ℝ → Matrix n n ℝ) (S_half : Matrix n n ℝ)
    (T : ℝ≥0) (ω : MultiWienerSpace n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun i : n ↦
    multiItoIntegral (fun (k : n) (s : ℝ≥0) (_ : MultiWienerSpace n) ↦
      (Ψ (T : ℝ) (s : ℝ) * S_half) i k) T ω

omit [DecidableEq n] in
/-- Unfolding lemma for `sdeNoiseIntegral`. -/
theorem sdeNoiseIntegral_def (Ψ : ℝ → ℝ → Matrix n n ℝ) (S_half : Matrix n n ℝ) (T : ℝ≥0) :
    sdeNoiseIntegral Ψ S_half T = fun ω ↦ WithLp.toLp 2 fun i : n ↦
      multiItoIntegral (fun (k : n) (s : ℝ≥0) (_ : MultiWienerSpace n) ↦
        (Ψ (T : ℝ) (s : ℝ) * S_half) i k) T ω := by
  rfl

omit [DecidableEq n] in
/-- Coordinate evaluation of `sdeNoiseIntegral`. -/
@[simp, grind =] theorem sdeNoiseIntegral_apply (Ψ : ℝ → ℝ → Matrix n n ℝ) (S_half : Matrix n n ℝ)
    (T : ℝ≥0) (ω : MultiWienerSpace n) (i : n) :
    (sdeNoiseIntegral Ψ S_half T ω).ofLp i =
      multiItoIntegral (fun (k : n) (s : ℝ≥0) (_ : MultiWienerSpace n) ↦
        (Ψ (T : ℝ) (s : ℝ) * S_half) i k) T ω := by
  rfl

/-- The variation-of-constants terminal state of the linear-Gaussian SDE
  $dX_t = A X_t\,dt + B u_t\,dt + \Sigma^{1/2}\,dW_t$, $X_0 = x_0$:
  $X_T(\omega) = \Psi(T, 0) x_0 + \int_0^T \Psi(T, s) B u_s \, ds
    + \int_0^T \Psi(T, s) \Sigma^{1/2} \, dW_s(\omega)$. -/
def sdeTerminalState (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S_half : Matrix n n ℝ)
    (T : ℝ≥0) (x₀ : EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m)
    (ω : MultiWienerSpace n) : EuclideanSpace ℝ n :=
  (Ψ (T : ℝ) 0).toEuclideanLin x₀ + terminalMeanShift Ψ B (T : ℝ) u +
    sdeNoiseIntegral Ψ S_half T ω

/-- Unfolding lemma for `sdeTerminalState`. -/
theorem sdeTerminalState_def (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S_half : Matrix n n ℝ)
    (T : ℝ≥0) (x₀ : EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m) :
    sdeTerminalState Ψ B S_half T x₀ u = fun ω ↦
      (Ψ (T : ℝ) 0).toEuclideanLin x₀ + terminalMeanShift Ψ B (T : ℝ) u +
        sdeNoiseIntegral Ψ S_half T ω := by
  rfl

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem integrableOn_nnvolume_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Set.Ioc 0 T) nnvolume := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hf).isBounded.exists_norm_le
  exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
    hf.aestronglyMeasurable (max C 0) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      (hC _ ⟨s, ⟨zero_le, hs.2⟩, rfl⟩).trans (le_max_left C 0))

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem integrableOn_mul_of_continuous {f g : ℝ → ℝ} {T : ℝ≥0} (hf : Continuous f)
    (hg : IntegrableOn g (Ioc (0 : ℝ) (T : ℝ))) :
    IntegrableOn (fun r ↦ f r * g r) (Ioc (0 : ℝ) (T : ℝ)) := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).image hf).isBounded.exists_norm_le
  refine (hg.norm.const_mul (max C 0)).mono' (hf.aestronglyMeasurable.mul hg.1)
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hC _ ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩).trans (le_max_left C 0)) (norm_nonneg _))

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem brownianIntegrable_of_continuous_det {f : ℝ → ℝ} (hf : Continuous f) :
    BrownianIntegrable (multiWienerFiltration n) (multiWienerMeasure n)
      (fun (s : ℝ≥0) (_ : MultiWienerSpace n) ↦ f (s : ℝ)) := by
  have hcont : Continuous (fun s : ℝ≥0 ↦ f (s : ℝ)) := hf.comp NNReal.continuous_coe
  refine brownianIntegrable_deterministic hcont.measurable fun S ↦ ?_
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).image hcont).isBounded.exists_norm_le
  refine MemLp.of_bound hcont.aestronglyMeasurable (max C 0) ?_
  have hae : ∀ᵐ s ∂timeMeasure S, s ∈ Set.Ioc 0 S := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  exact hae.mono fun s hs ↦ (hC (f (s : ℝ)) ⟨s, ⟨zero_le, hs.2⟩, rfl⟩).trans (le_max_left C 0)

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem brownianIntegrable_finsetSum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ≥0 → MultiWienerSpace n → ℝ)
    (hf : ∀ i ∈ s, BrownianIntegrable (multiWienerFiltration n) (multiWienerMeasure n) (f i)) :
    BrownianIntegrable (multiWienerFiltration n) (multiWienerMeasure n)
      (fun t ω ↦ ∑ i ∈ s, f i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (brownianIntegrable_of_continuous_det (n := n) (f := fun _ ↦ (0 : ℝ)) continuous_const)
  | @insert i s hi ih =>
    have heq : (fun t ω ↦ ∑ j ∈ insert i s, f j t ω) =
        f i + fun t ω ↦ ∑ j ∈ s, f j t ω := by ext t ω; simp [Finset.sum_insert hi]
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem measurable_sdeNoiseIntegral {Ψ : ℝ → ℝ → Matrix n n ℝ} (S_half : Matrix n n ℝ)
    {T : ℝ≥0} (hΨ : Continuous fun s ↦ Ψ (T : ℝ) s) :
    Measurable (sdeNoiseIntegral Ψ S_half T) := by
  have hK : Continuous (fun s ↦ Ψ (T : ℝ) s * S_half) := hΨ.mul continuous_const
  have hc (k : n) : ∀ᵐ ω ∂(multiWienerMeasure n), Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  rw [sdeNoiseIntegral_def]
  refine (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hcoord : (fun ω ↦ multiItoIntegral
      (fun k (s : ℝ≥0) _ ↦ (Ψ (T : ℝ) (s : ℝ) * S_half) i k) T ω) =
      fun ω ↦ ∑ k : n, (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
        (fun (s : ℝ≥0) _ ↦ (Ψ (T : ℝ) (s : ℝ) * S_half) i k) T ω := by
    ext ω; exact multiItoIntegral_apply _ T ω
  rw [hcoord]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hf : Continuous (fun s ↦ (Ψ (T : ℝ) s * S_half) i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp hK)
  exact (((isFilteredPreBrownianReal_multiWienerCoord k).isStronglyPredictable_itoIntegral (hc k)
    (brownianIntegrable_of_continuous_det hf)).stronglyAdapted T).mono
      ((multiWienerFiltration n).le T) |>.measurable

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem itoIntegral_finset_sum_ae_eq {ι : Type*} (s : Finset ι) (k : n)
    (f : ι → ℝ≥0 → MultiWienerSpace n → ℝ)
    (hf : ∀ i ∈ s, BrownianIntegrable (multiWienerFiltration n) (multiWienerMeasure n) (f i))
    (T : ℝ≥0) :
    (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
        (fun t ω ↦ ∑ i ∈ s, f i t ω) T =ᵐ[multiWienerMeasure n]
      fun ω ↦ ∑ i ∈ s, (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral (f i) T ω := by
  classical
  have hc : ∀ᵐ ω ∂(multiWienerMeasure n), Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  induction s using Finset.induction_on with
  | empty =>
    have h0 :=
      ((isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral_zero_indist hc).ae_eq_eval T
    filter_upwards [h0] with ω hω
    have hzero : (fun (_ : ℝ≥0) (_ : MultiWienerSpace n) ↦ (0 : ℝ)) = 0 := rfl
    simp only [Finset.sum_empty, hzero]; exact hω
  | @insert i s hi ih =>
    have hfs_each : ∀ j ∈ s, BrownianIntegrable (multiWienerFiltration n) (multiWienerMeasure n)
        (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd := ((isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral_add_indist hc
      (hf i (Finset.mem_insert_self i s)) (brownianIntegrable_finsetSum s f hfs_each)).ae_eq_eval T
    filter_upwards [hadd, ih hfs_each] with ω hω hih
    have hfn : (fun t ω' ↦ ∑ j ∈ insert i s, f j t ω') =
        (f i + fun t ω' ↦ ∑ j ∈ s, f j t ω') := by ext t ω'; simp [Finset.sum_insert hi]
    rw [hfn, hω]; simp only [Pi.add_apply, Finset.sum_insert hi, hih]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem posSemidef_mul_transpose_self (A : Matrix n n ℝ) : (A * Aᵀ).PosSemidef := by
  have h : A * Aᵀ = (Aᵀ)ᴴ * Aᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self Aᵀ

omit [Fintype m] [DecidableEq m] in
private theorem inner_toEuclideanLin_eq_dotProduct (A : Matrix n n ℝ)
    (x y : EuclideanSpace ℝ n) :
    ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl

/-- **Gaussian Law of the Continuous-Time SDE Stochastic Convolution**:
  for continuous $s \mapsto \Psi(T, s)$ and any matrix $\Sigma^{1/2}$,
  $\int_0^T \Psi(T, s) \Sigma^{1/2} \, dW_s \sim \mathcal{N}(0, V_T)$ with
  $V_T = \int_0^T \Psi(T, s) \Sigma^{1/2} (\Sigma^{1/2})^\top \Psi(T, s)^\top \, ds$. -/
theorem hasLaw_sdeNoiseIntegral
    {Ψ : ℝ → ℝ → Matrix n n ℝ} (S_half : Matrix n n ℝ) {T : ℝ≥0}
    (hΨ : Continuous fun s ↦ Ψ (T : ℝ) s) :
    HasLaw (sdeNoiseIntegral Ψ S_half T)
      (multivariateGaussian 0 (terminalCovariance Ψ (S_half * S_halfᵀ) (T : ℝ)))
      (multiWienerMeasure n) := by
  let P := multiWienerMeasure n; let Z := sdeNoiseIntegral Ψ S_half T
  let VT := terminalCovariance Ψ (S_half * S_halfᵀ) (T : ℝ)
  have hZ_meas : Measurable Z := measurable_sdeNoiseIntegral S_half hΨ
  refine ⟨hZ_meas.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  have hVT_psd := posSemidef_terminalCovariance Ψ (posSemidef_mul_transpose_self S_half)
    T.coe_nonneg hΨ
  refine Measure.ext_of_charFun (funext fun θ ↦ ?_)
  rw [charFun_multivariateGaussian hVT_psd θ, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub]
  let K (s : ℝ) : Matrix n n ℝ := Ψ (T : ℝ) s * S_half
  have hK_cont : Continuous K := hΨ.mul continuous_const
  let H_θ (k : n) (s : ℝ≥0) (_ : MultiWienerSpace n) : ℝ := ∑ i : n, θ.ofLp i * K (s : ℝ) i k
  have hH_cont (k : n) : Continuous (fun s : ℝ ↦ ∑ i : n, θ.ofLp i * K s i k) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_apply k).comp ((continuous_apply i).comp hK_cont))
  have hH_bi (k : n) := brownianIntegrable_of_continuous_det (n := n) (hH_cont k)
  let hB := isFilteredIndepPreBrownian_multiWiener n
  have hc (k : n) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hinner_ae : (fun ω ↦ ⟪θ, Z ω⟫) =ᵐ[P] fun ω ↦ multiLocalItoIntegral hB H_θ T ω := by
    have hlin (k : n) : (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral (H_θ k) T
        =ᵐ[P] fun ω ↦ ∑ i : n, θ.ofLp i *
          (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
            (fun (s : ℝ≥0) _ ↦ K (s : ℝ) i k) T ω := by
      have hsum := itoIntegral_finset_sum_ae_eq Finset.univ k
        (fun i (s : ℝ≥0) _ ↦ θ.ofLp i * K (s : ℝ) i k)
        (fun i _ ↦ brownianIntegrable_of_continuous_det (n := n)
          (continuous_const.mul ((continuous_apply k).comp ((continuous_apply i).comp hK_cont)))) T
      have hmul : ∀ᵐ ω ∂P, ∀ i : n, (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
            (fun (s : ℝ≥0) _ ↦ θ.ofLp i * K (s : ℝ) i k) T ω = θ.ofLp i *
          (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
            (fun (s : ℝ≥0) _ ↦ K (s : ℝ) i k) T ω :=
        ae_all_iff.mpr fun i ↦
          ((isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral_const_mul_indist (hc k)
            (brownianIntegrable_of_continuous_det (n := n)
              ((continuous_apply k).comp ((continuous_apply i).comp hK_cont)))
            (θ.ofLp i)).ae_eq_eval T
      filter_upwards [hsum, hmul] with ω hω1 hω2
      rw [hω1]; exact Finset.sum_congr rfl fun i _ ↦ hω2 i
    filter_upwards [ae_all_iff.mpr hlin,
      (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hH_bi).ae_eq_eval T] with ω hω hlocω
    rw [hlocω, indepMultiIto_apply, PiLp.inner_apply]
    have hstep : (∑ i : n, ⟪θ.ofLp i, (Z ω).ofLp i⟫) = ∑ i : n, ∑ k : n, θ.ofLp i *
        (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
          (fun (s : ℝ≥0) _ ↦ K (s : ℝ) i k) T ω :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, mul_comm, sdeNoiseIntegral_apply,
          multiItoIntegral_apply, Finset.mul_sum]
    rw [hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (hω k).symm
  let v : ℝ := θ.ofLp ⬝ᵥ (VT *ᵥ θ.ofLp)
  have hqv_eq (ω : MultiWienerSpace n) : multiItoQuadVar H_θ T ω = v := by
    rw [multiItoQuadVar_apply]; simp_rw [itoQuadVar_apply]
    have hterm_int (k : n) :
        IntegrableOn (fun s : ℝ≥0 ↦ (H_θ k s ω) ^ 2) (Set.Ioc 0 T) nnvolume :=
      integrableOn_nnvolume_of_continuous (((hH_cont k).comp NNReal.continuous_coe).pow 2) T
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    have hpt (s : ℝ) : (∑ k : n, (∑ i : n, θ.ofLp i * K s i k) ^ 2) =
        ⟪θ, (Ψ (T : ℝ) s * (S_half * S_halfᵀ) * (Ψ (T : ℝ) s)ᵀ).toEuclideanLin θ⟫ := by
      have hKmul : Ψ (T : ℝ) s * (S_half * S_halfᵀ) * (Ψ (T : ℝ) s)ᵀ = K s * (K s)ᵀ := by
        simp only [K, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hKmul, inner_toEuclideanLin_eq_dotProduct]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        sq, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hF_cont : Continuous (fun s : ℝ ↦
        Ψ (T : ℝ) s * (S_half * S_halfᵀ) * (Ψ (T : ℝ) s)ᵀ) := by fun_prop
    have hq_cont : Continuous (fun s : ℝ ↦
        ⟪θ, (Ψ (T : ℝ) s * (S_half * S_halfᵀ) * (Ψ (T : ℝ) s)ᵀ).toEuclideanLin θ⟫) := by
      have heq : (fun s : ℝ ↦
          ⟪θ, (Ψ (T : ℝ) s * (S_half * S_halfᵀ) * (Ψ (T : ℝ) s)ᵀ).toEuclideanLin θ⟫) =
          fun s ↦ ∑ i : n, ∑ j : n,
            θ.ofLp i * (Ψ (T : ℝ) s * (S_half * S_halfᵀ) * (Ψ (T : ℝ) s)ᵀ) i j * θ.ofLp j := by
        ext s; rw [inner_toEuclideanLin_eq_dotProduct]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hF_cont))).mul
          continuous_const
    have hcongr_qv : (∫ a in Set.Ioc 0 T, (∑ k : n, (H_θ k a ω) ^ 2) ∂nnvolume) =
        ∫ a in Set.Ioc 0 T,
          ⟪θ, (Ψ (T : ℝ) (a : ℝ) * (S_half * S_halfᵀ) * (Ψ (T : ℝ) (a : ℝ))ᵀ).toEuclideanLin θ⟫
          ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun a _ ↦ hpt (a : ℝ)
    rw [hcongr_qv, setIntegral_nnvolume_Ioc_eq_intervalIntegral T hq_cont.measurable,
      ← inner_matrixIntervalIntegral
        (intervalIntegrable_matrix_entries_of_continuous hF_cont 0 (T : ℝ)) θ θ,
      ← terminalCovariance_def, inner_toEuclideanLin_eq_dotProduct]
  have hexp1 := (hB.integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one hc
    (fun k ↦ (hH_bi k).locallyBrownianIntegrable) T (M := v)
    (.of_forall fun ω ↦ (hqv_eq ω).le) 1).2
  have hchar : charFun (P.map Z) θ =
      ∫ ω, Complex.exp (Complex.I * (multiLocalItoIntegral hB H_θ T ω : ℂ)) ∂P := by
    rw [charFun_apply, integral_map hZ_meas.aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ n ↦
        Complex.exp ((⟪x, θ⟫ : ℂ) * Complex.I)).aestronglyMeasurable]
    exact integral_congr_ae (hinner_ae.mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [real_inner_comm, hω, mul_comm])
  have hfactor : (∫ ω, Complex.exp (Complex.I * (multiLocalItoIntegral hB H_θ T ω : ℂ)) ∂P) *
      Complex.exp ((v : ℂ) / 2) = 1 := by
    rw [← integral_mul_const]
    have hcongr : (fun ω ↦ Complex.exp (Complex.I * (multiLocalItoIntegral hB H_θ T ω : ℂ)) *
        Complex.exp ((v : ℂ) / 2)) =
        fun ω ↦ Complex.exp (Complex.I * (1 : ℝ) * (multiLocalItoIntegral hB H_θ T ω : ℂ) +
          ((1 : ℝ) : ℂ) ^ 2 / 2 * (multiItoQuadVar H_θ T ω : ℂ)) := by
      ext ω; rw [hqv_eq ω, ← Complex.exp_add]; congr 1
      simp only [Complex.ofReal_one, one_pow, mul_one]; ring
    rw [hcongr]; exact hexp1
  rw [hchar]
  calc ∫ ω, Complex.exp (Complex.I * (multiLocalItoIntegral hB H_θ T ω : ℂ)) ∂P
      = ((∫ ω, Complex.exp (Complex.I * (multiLocalItoIntegral hB H_θ T ω : ℂ)) ∂P) *
          Complex.exp ((v : ℂ) / 2)) * Complex.exp (-((v : ℂ) / 2)) := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (-(((θ.ofLp ⬝ᵥ (VT *ᵥ θ.ofLp) : ℝ) : ℂ) / 2)) := by rw [hfactor, one_mul]

/-- **Continuous-Time SDE Variation-of-Constants Terminal Law Bridge (eq. (1))**:
  under `multiWienerMeasure n`, the driven variation-of-constants terminal state
  `sdeTerminalState Ψ B S_half T x₀ u` has exact law
  `terminalStateLaw Ψ B (S_half * S_half) T x₀ u`. -/
theorem hasLaw_sdeTerminalState_eq_terminalStateLaw
    {Ψ : ℝ → ℝ → Matrix n n ℝ} (B : Matrix n m ℝ) {S_half : Matrix n n ℝ} (hSymm : S_half.IsSymm)
    {T : ℝ≥0} (hΨ : Continuous fun s ↦ Ψ (T : ℝ) s)
    (x₀ : EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m) :
    HasLaw (sdeTerminalState Ψ B S_half T x₀ u)
      (terminalStateLaw Ψ B (S_half * S_half) (T : ℝ) x₀ u) (multiWienerMeasure n) := by
  let P := multiWienerMeasure n
  let μ_shift := (Ψ (T : ℝ) 0).toEuclideanLin x₀ + terminalMeanShift Ψ B (T : ℝ) u
  let VT := terminalCovariance Ψ (S_half * S_half) (T : ℝ)
  have hS_eq : S_half * S_halfᵀ = S_half * S_half := by rw [hSymm.eq]
  have hnoise : HasLaw (sdeNoiseIntegral Ψ S_half T) (multivariateGaussian 0 VT) P := by
    simpa only [hS_eq] using hasLaw_sdeNoiseIntegral S_half hΨ
  have hVT_psd := posSemidef_terminalCovariance Ψ (hS_eq ▸ posSemidef_mul_transpose_self S_half)
    T.coe_nonneg hΨ
  have hmeas : Measurable (sdeTerminalState Ψ B S_half T x₀ u) := by
    rw [sdeTerminalState_def]
    exact (measurable_const_add μ_shift).comp (measurable_sdeNoiseIntegral S_half hΨ)
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hcomp : P.map (sdeTerminalState Ψ B S_half T x₀ u) =
      (multivariateGaussian 0 VT).map (fun z ↦ μ_shift + z) := by
    rw [← hnoise.map_eq,
      Measure.map_map (measurable_const_add μ_shift) (measurable_sdeNoiseIntegral S_half hΨ)]; rfl
  rw [hcomp, terminalStateLaw_def]
  have : IsProbabilityMeasure ((multivariateGaussian 0 VT).map (fun z ↦ μ_shift + z)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_add μ_shift).aemeasurable).mpr
      inferInstance
  refine Measure.ext_of_charFun (funext fun θ ↦ ?_)
  rw [charFun_map_const_add, charFun_multivariateGaussian hVT_psd θ,
    charFun_multivariateGaussian hVT_psd θ, ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1; rw [real_inner_comm]; ring

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem contDiff_ibp_integral_Ioc {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {g : ℝ → ℝ} {T : ℝ≥0} (hg : IntegrableOn g (Ioc (0 : ℝ) (T : ℝ))) :
    φ (T : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), g r) -
      (∫ s in Ioc (0 : ℝ) (T : ℝ), deriv φ s * (∫ r in Ioc (0 : ℝ) s, g r)) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), φ r * g r := by
  have hφ_cont := hφ.continuous; have hφ'_cont := hφ.continuous_deriv le_rfl
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (T : ℝ))
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ → ℝ → ℝ := fun s r ↦ if r ≤ s then deriv φ s * g r else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    ((hφ'_cont.measurable.comp measurable_fst).aestronglyMeasurable.mul
      (hg.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).indicator
      (measurableSet_le measurable_snd measurable_fst)
      |>.congr (.of_forall fun p ↦ by simp [F, Function.uncurry, Set.indicator])
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).image hφ'_cont)
    |>.isBounded.exists_norm_le
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine ((integrable_const (max C 0)).mul_prod hg.norm).mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with ⟨s, r⟩ hs
    dsimp only [Function.uncurry, F]; split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hC _ ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩).trans (le_max_left C 0)) (norm_nonneg _)
    · rw [norm_zero]; exact mul_nonneg (le_max_right C 0) (norm_nonneg _)
  have hLHS : (∫ s, (∫ r, F s r ∂μ) ∂μ) =
      ∫ s in Ioc (0 : ℝ) (T : ℝ), deriv φ s * (∫ r in Ioc (0 : ℝ) s, g r) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hstep : (∫ r in Ioc (0 : ℝ) (T : ℝ), F s r) = ∫ r in Ioc (0 : ℝ) s, deriv φ s * g r := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only [F]; by_cases hr1 : r ∈ Ioc (0 : ℝ) (T : ℝ)
      · by_cases hr2 : r ≤ s
        · simp [hr1, hr2, (⟨hr1.1, hr2⟩ : r ∈ Ioc (0 : ℝ) s)]
        · have hn : r ∉ Ioc (0 : ℝ) s := fun h ↦ hr2 h.2; simp [hr1, hr2, hn]
      · have hn : r ∉ Ioc (0 : ℝ) s := fun h ↦ hr1 ⟨h.1, h.2.trans hs.2⟩; simp [hr1, hn]
    rw [hstep, integral_const_mul]
  have hRHS : (∫ r, (∫ s, F s r ∂μ) ∂μ) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), (φ (T : ℝ) - φ r) * g r := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hstep : (∫ s in Ioc (0 : ℝ) (T : ℝ), F s r) = ∫ s in Ioc r (T : ℝ), deriv φ s * g r := by
      have hae : (fun s ↦ F s r) =ᵐ[μ] (Ioc r (T : ℝ)).indicator (fun s ↦ deriv φ s * g r) := by
        have hne : ∀ᵐ s ∂μ, s ≠ r := by
          rw [ae_iff]; exact measure_mono_null (fun s hs ↦ by simpa using hs) (measure_singleton r)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with s hs hsne
        dsimp only [F]; by_cases hrs : r < s
        · simp [hrs.le, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hrs, hs.2⟩)]
        · have hnle : ¬ r ≤ s := fun h ↦ hrs (lt_of_le_of_ne h hsne.symm)
          have hnm : s ∉ Ioc r (T : ℝ) := fun h ↦ hrs h.1
          simp [hnle, Set.indicator_of_notMem hnm]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left hr.1.le)]
    rw [hstep, integral_mul_const, ← intervalIntegral.integral_of_le hr.2,
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hφ.differentiable one_ne_zero x)
        (hφ'_cont.intervalIntegrable r (T : ℝ))]
  have hsub : (∫ r in Ioc (0 : ℝ) (T : ℝ), (φ (T : ℝ) - φ r) * g r) =
      φ (T : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), g r) - ∫ r in Ioc (0 : ℝ) (T : ℝ), φ r * g r := by
    have heq : (fun r ↦ (φ (T : ℝ) - φ r) * g r) = fun r ↦ φ (T : ℝ) * g r - φ r * g r := by
      ext r; ring
    rw [heq, integral_sub (hg.const_mul _) (integrableOn_mul_of_continuous hφ_cont hg),
      integral_const_mul]
  linarith [hLHS ▸ hRHS ▸ integral_integral_swap hF_int, hsub]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem multiItoIntegral_contDiff_ae_eq {φ : n → ℝ → ℝ}
    (hφ : ∀ k, ContDiff ℝ 1 (φ k)) (T : ℝ≥0) :
    multiItoIntegral (fun k (s : ℝ≥0) (_ : MultiWienerSpace n) ↦ φ k (s : ℝ)) T
      =ᵐ[multiWienerMeasure n]
      fun ω ↦ ∑ k : n, (φ k (T : ℝ) * multiWienerCoord k T ω -
        ∫ s in Set.Ioc 0 T, deriv (φ k) (s : ℝ) * multiWienerCoord k s ω ∂nnvolume) := by
  have hh_cont (k : n) : Continuous (fun s : ℝ≥0 ↦ φ k (s : ℝ)) :=
    (hφ k).continuous.comp NNReal.continuous_coe
  have hh_L2 (k : n) (S : ℝ≥0) : MemLp (fun s : ℝ≥0 ↦ φ k (s : ℝ)) 2 (timeMeasure S) := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).image (hh_cont k))
      |>.isBounded.exists_norm_le
    refine MemLp.of_bound (hh_cont k).aestronglyMeasurable (max C 0) ?_
    have hae : ∀ᵐ s ∂timeMeasure S, s ∈ Set.Ioc 0 S := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    exact hae.mono fun s hs ↦ (hC (φ k (s : ℝ)) ⟨s, ⟨zero_le, hs.2⟩, rfl⟩).trans (le_max_left C 0)
  filter_upwards [multiStochasticExp_deterministic_ae_eq (fun k ↦ (hh_cont k).measurable) hh_L2 T,
    multiStochasticExp_contDiff_deterministic_ae_eq hφ T] with ω hω1 hω2
  linarith [Real.exp_injective (hω1.symm.trans hω2)]

/-- **Girsanov Path-Measure SDE Terminal Law Bridge**:
  for an entrywise $C^1$ state transition kernel $s \mapsto \Psi(T, s)$, a symmetric nonsingular
  diffusion square root $\Sigma^{1/2}$, and any deterministic measurable
  $u \in L^2([0, T]; \mathbb{R}^m)$, under the Girsanov-tilted path measure $\mathbb{P}_u$
  the uncontrolled SDE terminal state $X_T^{(0)}(\omega) = \Psi(T, 0) x_0 +
  \int_0^T \Psi(T, s) \Sigma^{1/2} \, dW_s(\omega)$ has exact distribution
  `terminalStateLaw Ψ B (S_half * S_half) T x₀ u`. -/
theorem hasLaw_uncontrolledSdeTerminalState_controlledPathMeasure
    {Ψ : ℝ → ℝ → Matrix n n ℝ} (B : Matrix n m ℝ) {S_half : Matrix n n ℝ}
    (hSymm : S_half.IsSymm) (hUnit : IsUnit S_half.det)
    {T : ℝ≥0} (hΨ : ∀ i j, ContDiff ℝ 1 (fun s ↦ Ψ (T : ℝ) s i j))
    (x₀ : EuclideanSpace ℝ n) {u : ℝ → EuclideanSpace ℝ m}
    (hu_meas : Measurable u) (hu_L2 : MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :
    HasLaw (sdeTerminalState Ψ B S_half T x₀ 0)
      (terminalStateLaw Ψ B (S_half * S_half) (T : ℝ) x₀ u)
      (controlledPathMeasure B S_half
        (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦
          if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0) T) := by
  let P := multiWienerMeasure n
  let u_T : ℝ≥0 → MultiWienerSpace n → EuclideanSpace ℝ m :=
    fun t _ ↦ if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0
  let H := controlGirsanovDrift B S_half u_T
  let Q := controlledPathMeasure B S_half u_T T
  let h : n → ℝ≥0 → ℝ := fun k s ↦ H k s 0
  have hΨ_cont : Continuous (fun s ↦ Ψ (T : ℝ) s) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (hΨ i j).continuous
  obtain ⟨hm, hL2⟩ :=
    measurable_and_memLp_controlGirsanovDrift_deterministic B S_half hu_meas hu_L2
  have hloc (k : n) : LocallyBrownianIntegrable (multiWienerFiltration n) P (H k) :=
    (brownianIntegrable_deterministic (hm k) (hL2 k)).locallyBrownianIntegrable
  have hqv_const (ω : MultiWienerSpace n) :
      multiQuadVar H T ω = ∑ k : n, ∫ s in Set.Ioc 0 T, (h k s) ^ 2 ∂nnvolume := by
    rw [multiQuadVar_apply]; exact Finset.sum_congr rfl fun k _ ↦ itoQuadVar_apply (H k) T ω
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω)) P :=
    (integrable_const _).congr (.of_forall fun ω ↦ by dsimp only; rw [hqv_const])
  have hcont (k : n) (ω : MultiWienerSpace n) :
      Continuous (fun t ↦ multiGirsanovDrift H T k t ω) := by
    have hL1 (S : ℝ≥0) : IntegrableOn (h k) (Set.Ioc 0 S) nnvolume := by
      have : IsFiniteMeasure (timeMeasure S) :=
        ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
      have h1 := (hL2 k S).integrable one_le_two; rwa [timeMeasure_def, ← nnvolume_def] at h1
    have hcut (t : ℝ≥0) : (∫ s in Set.Ioc 0 (min t T), H k s ω ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, h k s ∂nnvolume := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := min t T)) (min_le_left t T),
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hL1 t).mono_set (Set.Ioc_subset_Ioc_right (min_le_left t T)))
          ((hL1 t).mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := min t T))))]
      have h2 : ∫ s in Set.Ioc (min t T) t, h k s ∂nnvolume = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          have hnot : s ∉ Set.Ioc 0 T := fun hsT ↦ hs.1.not_ge (le_min hs.2 hsT.2)
          dsimp only [h, H, u_T]; rw [controlGirsanovDrift_def]; split_ifs; simp
      rw [h2, add_zero]; rfl
    simp_rw [multiGirsanovDrift_apply, hcut]
    exact (continuous_multiWienerCoord k ω).sub (continuous_integral_Ioc_of_forall_integrable hL1)
  let Φ := multiWienerOfContinuous (multiGirsanovDrift H T) hcont
  have hQ_map : Q.map Φ = P :=
    map_multiGirsanovDrift_eq_multiWienerMeasure_of_novikov hloc hNov hcont
  have hΦ_meas : Measurable Φ := measurable_multiWienerOfContinuous hcont fun k t ↦
    ((stronglyAdapted_multiGirsanovDrift (fun j ↦ (hloc j).isStronglyPredictable) T k t).mono
      ((multiWienerFiltration n).le t)).measurable
  let K (s : ℝ) : Matrix n n ℝ := Ψ (T : ℝ) s * S_half
  have hK_c1 (i k : n) : ContDiff ℝ 1 (fun s : ℝ ↦ K s i k) := by
    have heq : (fun s : ℝ ↦ K s i k) = fun s ↦ ∑ j : n, Ψ (T : ℝ) s i j * S_half j k := by
      ext s; simp [K, Matrix.mul_apply]
    rw [heq]; exact ContDiff.sum fun j _ ↦ (hΨ i j).mul contDiff_const
  let Fpath (ω : MultiWienerSpace n) : EuclideanSpace ℝ n :=
    WithLp.toLp 2 fun i : n ↦ ∑ k : n, (K (T : ℝ) i k * multiWienerCoord k T ω -
      ∫ s in Set.Ioc 0 T, deriv (fun r ↦ K r i k) (s : ℝ) * multiWienerCoord k s ω ∂nnvolume)
  have hFpath_ae_P : sdeNoiseIntegral Ψ S_half T =ᵐ[P] Fpath :=
    (ae_all_iff.mpr fun i ↦ multiItoIntegral_contDiff_ae_eq (fun k ↦ hK_c1 i k) T).mono
      fun ω hω ↦ by ext i; exact hω i
  have hFpath_ae_Q : sdeNoiseIntegral Ψ S_half T =ᵐ[Q] Fpath :=
    (multiGirsanovMeasure_absolutelyContinuous H T).ae_le hFpath_ae_P
  have hFpath_meas : Measurable Fpath := by
    refine (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
    refine (measurable_const.mul
      ((adapted_multiWienerCoord k T).mono ((multiWienerFiltration n).le T) le_rfl)).sub ?_
    have hd : Measurable (fun p : ℝ≥0 × MultiWienerSpace n ↦ deriv (fun r ↦ K r i k) (p.1 : ℝ)) :=
      (((hK_c1 i k).continuous_deriv le_rfl).comp NNReal.continuous_coe).measurable.comp
        measurable_fst
    have hW_joint : Measurable (fun p : ℝ≥0 × MultiWienerSpace n ↦
        multiWienerCoord k p.1 p.2) :=
      ((StronglyAdapted.isStronglyPredictable_of_continuous
        (fun t ↦ (adapted_multiWienerCoord k t).stronglyMeasurable)
        (continuous_multiWienerCoord k)).mono (multiWienerFiltration n).predictable_le_prod
        ).measurable
    exact (hd.mul hW_joint).stronglyMeasurable.integral_prod_left.measurable
  have hfin_Icc : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) (T : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hu_Icc : IntegrableOn u (Icc (0 : ℝ) (T : ℝ)) := hu_L2.integrable one_le_two
  have hu1 : IntegrableOn u (Ioc (0 : ℝ) (T : ℝ)) := hu_Icc.congr_set_ae Ioc_ae_eq_Icc
  have hshift_pt (ω : MultiWienerSpace n) :
      Fpath ω = Fpath (Φ ω) + terminalMeanShift Ψ B (T : ℝ) u := by
    ext i; simp only [Fpath, PiLp.add_apply]
    let θ (k : n) (r : ℝ) : ℝ := ((S_half⁻¹ * B).toEuclideanLin (u r)).ofLp k
    have hθ_int (k : n) : IntegrableOn (θ k) (Ioc (0 : ℝ) (T : ℝ)) :=
      ((ContinuousLinearMap.proj (R := ℝ) k).comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap.comp
          (S_half⁻¹ * B).toEuclideanLin.toContinuousLinearMap)).integrable_comp hu1
    have hW_split (k : n) (s : ℝ≥0) (hs : s ≤ T) :
        multiWienerCoord k s ω =
          multiWienerCoord k s (Φ ω) + ∫ r in Ioc (0 : ℝ) (s : ℝ), θ k r := by
      have hΦs := multiWienerCoord_multiWienerOfContinuous (multiGirsanovDrift H T) hcont k s ω
      rw [multiGirsanovDrift_zero, sub_zero, multiGirsanovDrift_apply, min_eq_left hs] at hΦs
      have hnn : (∫ r in Set.Ioc 0 s, H k r ω ∂nnvolume) = ∫ r in Ioc (0 : ℝ) (s : ℝ), θ k r := by
        have hcongr : (∫ r in Set.Ioc 0 s, H k r ω ∂nnvolume) =
            ∫ r in Set.Ioc 0 s, θ k (r : ℝ) ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
            have hrT : r ∈ Set.Ioc 0 T := ⟨hr.1, hr.2.trans hs⟩
            dsimp only [H, θ, u_T]; rw [controlGirsanovDrift_def]; split_ifs; rfl
        have hmeas_g : Measurable (θ k) :=
          ((PiLp.continuous_ofLp 2 _).measurable.eval.comp
            (S_half⁻¹ * B).toEuclideanLin.toContinuousLinearMap.continuous.measurable).comp hu_meas
        rw [hcongr, setIntegral_nnvolume_Ioc_eq_intervalIntegral s hmeas_g,
          intervalIntegral.integral_of_le s.coe_nonneg]
      linarith
    have hcoord_diff (k : n) :
        (K (T : ℝ) i k * multiWienerCoord k T ω -
          ∫ s in Set.Ioc 0 T, deriv (fun r ↦ K r i k) (s : ℝ) * multiWienerCoord k s ω ∂nnvolume) -
        (K (T : ℝ) i k * multiWienerCoord k T (Φ ω) -
          ∫ s in Set.Ioc 0 T,
            deriv (fun r ↦ K r i k) (s : ℝ) * multiWienerCoord k s (Φ ω) ∂nnvolume) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), K r i k * θ k r := by
      have hint_W (ω' : MultiWienerSpace n) :
          IntegrableOn (fun s : ℝ≥0 ↦
            deriv (fun r ↦ K r i k) (s : ℝ) * multiWienerCoord k s ω')
            (Set.Ioc 0 T) nnvolume :=
        integrableOn_nnvolume_of_continuous
          ((((hK_c1 i k).continuous_deriv le_rfl).comp NNReal.continuous_coe).mul
            (continuous_multiWienerCoord k ω')) T
      have hsub_int : (∫ s in Set.Ioc 0 T,
              deriv (fun r ↦ K r i k) (s : ℝ) * multiWienerCoord k s ω ∂nnvolume) -
            (∫ s in Set.Ioc 0 T,
              deriv (fun r ↦ K r i k) (s : ℝ) * multiWienerCoord k s (Φ ω) ∂nnvolume) =
          ∫ s in Ioc (0 : ℝ) (T : ℝ), deriv (fun r ↦ K r i k) s * ∫ r in Ioc (0 : ℝ) s, θ k r := by
        rw [← integral_sub (hint_W ω) (hint_W (Φ ω))]
        let gind : ℝ → ℝ := (Ioc (0 : ℝ) (T : ℝ)).indicator (θ k)
        have hgind_int : Integrable gind volume :=
          (integrable_indicator_iff measurableSet_Ioc).mpr (hθ_int k)
        have hprim_eq (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (T : ℝ)) :
            (∫ r in Ioc (0 : ℝ) s, θ k r) = ∫ r in (0 : ℝ)..s, gind r := by
          rw [intervalIntegral.integral_of_le hs.1.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
            (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr.1, hr.2.trans hs.2⟩) (θ k)).symm
        have hcongr1 : (∫ s in Set.Ioc 0 T,
              (deriv (fun r ↦ K r i k) (s : ℝ) * multiWienerCoord k s ω -
                deriv (fun r ↦ K r i k) (s : ℝ) * multiWienerCoord k s (Φ ω)) ∂nnvolume) =
            ∫ s in Set.Ioc 0 T,
              deriv (fun r ↦ K r i k) (s : ℝ) * (∫ r in (0 : ℝ)..(s : ℝ), gind r) ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            rw [hW_split k s hs.2, hprim_eq (s : ℝ) ⟨NNReal.coe_pos.mpr hs.1,
              NNReal.coe_le_coe.mpr hs.2⟩]; ring
        have hprod_cont : Continuous
            (fun s : ℝ ↦ deriv (fun r ↦ K r i k) s * ∫ r in (0 : ℝ)..s, gind r) :=
          ((hK_c1 i k).continuous_deriv le_rfl).mul
            (intervalIntegral.continuous_primitive (fun _ _ ↦ hgind_int.intervalIntegrable) 0)
        rw [hcongr1, setIntegral_nnvolume_Ioc_eq_intervalIntegral T hprod_cont.measurable,
          intervalIntegral.integral_of_le T.coe_nonneg]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hprim_eq s hs]
      rw [← contDiff_ibp_integral_Ioc (hK_c1 i k) (hθ_int k), hW_split k T le_rfl]
      linarith [hsub_int]
    have hmean_i : (terminalMeanShift Ψ B (T : ℝ) u).ofLp i =
        ∑ k : n, ∫ r in Ioc (0 : ℝ) (T : ℝ), K r i k * θ k r := by
      rw [← integral_finsetSum Finset.univ fun k _ ↦
        integrableOn_mul_of_continuous (hK_c1 i k).continuous (hθ_int k)]
      have hpt (r : ℝ) : (∑ k : n, K r i k * θ k r) =
          ((Ψ (T : ℝ) r * B).toEuclideanLin (u r)).ofLp i := by
        have hmul : K r * (S_half⁻¹ * B) = Ψ (T : ℝ) r * B := by
          simp only [K, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S_half S_half⁻¹ B, Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mul]
        have h1 : (K r).toEuclideanLin ((S_half⁻¹ * B).toEuclideanLin (u r)) =
            (Ψ (T : ℝ) r * B).toEuclideanLin (u r) := by
          rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hmul]
        rw [← h1]; rfl
      rw [setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ hpt r,
        ← intervalIntegral.integral_of_le T.coe_nonneg, terminalMeanShift_def]
      have hint_vec : IntervalIntegrable (fun r ↦ (Ψ (T : ℝ) r * B).toEuclideanLin (u r))
          volume 0 (T : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
        have hcoord_int (j : n) :
            IntegrableOn (fun r ↦ ((Ψ (T : ℝ) r * B).toEuclideanLin (u r)).ofLp j)
              (Ioc (0 : ℝ) (T : ℝ)) := by
          have hsum_j : (fun r ↦ ((Ψ (T : ℝ) r * B).toEuclideanLin (u r)).ofLp j) =
              fun r ↦ ∑ l : m, (Ψ (T : ℝ) r * B) j l * (u r).ofLp l := by ext r; rfl
          rw [hsum_j]
          refine MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ ?_
          have hjl_cont : Continuous (fun r : ℝ ↦ (Ψ (T : ℝ) r * B) j l) := by
            have heq : (fun r : ℝ ↦ (Ψ (T : ℝ) r * B) j l) =
                fun r ↦ ∑ p : n, Ψ (T : ℝ) r j p * B p l := by ext r; simp [Matrix.mul_apply]
            rw [heq]
            exact continuous_finsetSum Finset.univ fun p _ ↦
              (hΨ j p).continuous.mul continuous_const
          exact integrableOn_mul_of_continuous hjl_cont
            (((ContinuousLinearMap.proj (R := ℝ) l).comp
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).toContinuousLinearMap
              ).integrable_comp hu1)
        have hdecomp : (fun r ↦ (Ψ (T : ℝ) r * B).toEuclideanLin (u r)) =
            fun r ↦ ∑ j : n, ((Ψ (T : ℝ) r * B).toEuclideanLin (u r)).ofLp j •
              EuclideanSpace.single j (1 : ℝ) := by
          ext r j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hdecomp]
        exact MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hcoord_int j).smul_const _
      exact ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap)
        |>.intervalIntegral_comp_comm hint_vec |>.symm
    rw [hmean_i]
    have hsum_diff :
        (∑ k : n, (K (T : ℝ) i k * multiWienerCoord k T ω -
          ∫ s in Set.Ioc 0 T, deriv (fun r ↦ K r i k) (s : ℝ) * multiWienerCoord k s ω ∂nnvolume)) -
        (∑ k : n, (K (T : ℝ) i k * multiWienerCoord k T (Φ ω) -
          ∫ s in Set.Ioc 0 T,
            deriv (fun r ↦ K r i k) (s : ℝ) * multiWienerCoord k s (Φ ω) ∂nnvolume)) =
        ∑ k : n, ∫ r in Ioc (0 : ℝ) (T : ℝ), K r i k * θ k r := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hcoord_diff k
    linarith
  have hX0_meas : Measurable (sdeTerminalState Ψ B S_half T x₀ 0) := by
    rw [sdeTerminalState_def]
    exact (measurable_const_add _).comp (measurable_sdeNoiseIntegral S_half hΨ_cont)
  refine ⟨hX0_meas.aemeasurable, ?_⟩
  have hX0_ae_Q : sdeTerminalState Ψ B S_half T x₀ 0 =ᵐ[Q]
      fun ω ↦ (Ψ (T : ℝ) 0).toEuclideanLin x₀ + terminalMeanShift Ψ B (T : ℝ) u + Fpath (Φ ω) :=
    hFpath_ae_Q.mono fun ω hω ↦ by
      rw [sdeTerminalState_def]; dsimp only; rw [terminalMeanShift_zero, add_zero, hω, hshift_pt ω]
      abel
  have hXu_ae_P : sdeTerminalState Ψ B S_half T x₀ u =ᵐ[P]
      fun ω ↦ (Ψ (T : ℝ) 0).toEuclideanLin x₀ + terminalMeanShift Ψ B (T : ℝ) u + Fpath ω :=
    hFpath_ae_P.mono fun ω hω ↦ by rw [sdeTerminalState_def]; dsimp only; rw [hω]
  have hF_add_meas : Measurable (fun ω' ↦ (Ψ (T : ℝ) 0).toEuclideanLin x₀ +
      terminalMeanShift Ψ B (T : ℝ) u + Fpath ω') := (measurable_const_add _).comp hFpath_meas
  calc Q.map (sdeTerminalState Ψ B S_half T x₀ 0)
      = Q.map (fun ω ↦ (Ψ (T : ℝ) 0).toEuclideanLin x₀ + terminalMeanShift Ψ B (T : ℝ) u +
          Fpath (Φ ω)) := Measure.map_congr hX0_ae_Q
    _ = (Q.map Φ).map (fun ω' ↦ (Ψ (T : ℝ) 0).toEuclideanLin x₀ +
          terminalMeanShift Ψ B (T : ℝ) u + Fpath ω') := (Measure.map_map hF_add_meas hΦ_meas).symm
    _ = P.map (fun ω' ↦ (Ψ (T : ℝ) 0).toEuclideanLin x₀ +
          terminalMeanShift Ψ B (T : ℝ) u + Fpath ω') := by rw [hQ_map]
    _ = P.map (sdeTerminalState Ψ B S_half T x₀ u) := Measure.map_congr hXu_ae_P.symm
    _ = terminalStateLaw Ψ B (S_half * S_half) (T : ℝ) x₀ u :=
        (hasLaw_sdeTerminalState_eq_terminalStateLaw B hSymm hΨ_cont x₀ u).map_eq

/-- **Girsanov Terminal Halfspace Probability Bridge**:
  under $\mathbb{P}_u$, the probability that $X_T^{(0)} \in \{x \mid a \le \langle w, x \rangle\}$
  equals `terminalHalfspaceProb Ψ B (S_half * S_half) T x₀ w a u`. -/
theorem measureReal_uncontrolledSdeTerminalState_terminalHalfspace_eq
    {Ψ : ℝ → ℝ → Matrix n n ℝ} (B : Matrix n m ℝ) {S_half : Matrix n n ℝ}
    (hSymm : S_half.IsSymm) (hUnit : IsUnit S_half.det)
    {T : ℝ≥0} (hΨ : ∀ i j, ContDiff ℝ 1 (fun s ↦ Ψ (T : ℝ) s i j))
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {u : ℝ → EuclideanSpace ℝ m}
    (hu_meas : Measurable u) (hu_L2 : MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :
    (controlledPathMeasure B S_half
      (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦ if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0) T).real
        {ω | sdeTerminalState Ψ B S_half T x₀ 0 ω ∈ terminalHalfspace w a} =
      terminalHalfspaceProb Ψ B (S_half * S_half) (T : ℝ) x₀ w a u := by
  have hΨ_cont : Continuous (fun s ↦ Ψ (T : ℝ) s) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (hΨ i j).continuous
  have hlaw := hasLaw_uncontrolledSdeTerminalState_controlledPathMeasure
    B hSymm hUnit hΨ x₀ hu_meas hu_L2
  have hhalf_meas : MeasurableSet (terminalHalfspace w a) := by
    rw [terminalHalfspace_def]
    exact measurableSet_Ici.preimage (innerSL ℝ w).continuous.measurable
  have hX0_meas : Measurable (sdeTerminalState Ψ B S_half T x₀ 0) := by
    rw [sdeTerminalState_def]
    exact (measurable_const_add _).comp (measurable_sdeNoiseIntegral S_half hΨ_cont)
  rw [terminalHalfspaceProb_def, ← hlaw.map_eq,
    MeasureTheory.map_measureReal_apply hX0_meas hhalf_meas]; rfl

/-- **LTI Girsanov SDE Terminal Law Bridge** directly in terms of $(A, B, \Sigma)$ with
  $\Sigma \succ 0$ and $\Sigma^{1/2} = \mathrm{CFC.sqrt}(\Sigma)$. -/
theorem hasLaw_uncontrolledSdeTerminalState_controlledPathMeasure_lti
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {S : Matrix n n ℝ} (hS : S.PosDef)
    {T : ℝ≥0} (x₀ : EuclideanSpace ℝ n) {u : ℝ → EuclideanSpace ℝ m}
    (hu_meas : Measurable u) (hu_L2 : MemLp u 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :
    HasLaw (sdeTerminalState (ltiTransition A) B (CFC.sqrt S) T x₀ 0)
      (terminalStateLaw (ltiTransition A) B S (T : ℝ) x₀ u)
      (controlledPathMeasure B (CFC.sqrt S)
        (fun (t : ℝ≥0) (_ : MultiWienerSpace n) ↦
          if t ∈ Set.Ioc 0 T then u (t : ℝ) else 0) T) := by
  have hΨ : ∀ i j, ContDiff ℝ 1 (fun s ↦ ltiTransition A (T : ℝ) s i j) := by
    open scoped Matrix.Norms.Frobenius in
    have hmat : ContDiff ℝ 1 (fun s : ℝ ↦ ltiTransition A (T : ℝ) s) := by
      have hfun : (fun s : ℝ ↦ ltiTransition A (T : ℝ) s) =
          fun s ↦ NormedSpace.exp (((T : ℝ) - s) • A) := by
        funext s; exact ltiTransition_def A (T : ℝ) s
      rw [hfun]
      exact (NormedSpace.contDiff_exp (𝕂 := ℝ) (A := Matrix n n ℝ) (k := 1)).comp
        ((contDiff_const.sub contDiff_id).smul contDiff_const)
    intro i j
    open scoped Matrix.Norms.Frobenius in
    exact (ContinuousLinearMap.proj (R := ℝ) j).contDiff.comp
      ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp hmat)
  obtain ⟨hsymm, hmul, hunit⟩ := sqrt_posDef_props hS
  simpa only [hmul] using
    hasLaw_uncontrolledSdeTerminalState_controlledPathMeasure B hsymm hunit hΨ x₀ hu_meas hu_L2

end SDETerminalLaw

end Papers.arxiv_2510_17945
