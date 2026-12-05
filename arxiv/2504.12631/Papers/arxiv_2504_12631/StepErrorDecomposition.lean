module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12631.ExpApproximation
public import Papers.arxiv_2504_12631.SdeAndScheme
public import Papers.arxiv_2504_12631.BrownianGridModulus
public import Mathlib.Order.PartialSups

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticIntegration.Elementary

/-!
# Stepwise Error Decomposition and Pathwise Reduction for Lemma 2

Formalizes the four-term stepwise discretization error decomposition `stepErrA`--`stepErrD`
(`E^a_k`, `E^b_k`, `E^c_k`, `E^d_k`), the exact grid telescoping identity comparing `expEMIterate`
with `auxProcess`, and the six-term continuous-time pathwise $L^2$ upper bound on `[0, T]` under
standard Lean axioms.

## Main declarations

* `stepErrA`, `stepErrB`, `stepErrC`, `stepErrD`: stepwise error terms `E^a_k`, `E^b_k`, `E^c_k`,
  `E^d_k` in Appendix C.
* `expEMIterate_succ_sub_eulerVec_eq`: exact one-step algebraic identity for
  `x̂_{k+1} - x̂_k - expEMEulerVec`.
* `auxProcess_zero_ae_eq_of_lipschitz`, `expEMIterate_sub_auxProcess_gridPt`: grid-point
  telescoping identity `x̂_m - x_δ(t_m) = ∑_{k < m} (E^a_k + E^b_k + E^c_k + E^d_k)`.
* `bddAbove_norm_expEMPath_sub_auxProcess_ae`, `sq_sSup_norm_expEMPath_sub_auxProcess_le_ae`:
  almost-sure boundedness and six-term pathwise bound on `(sup_{0 ≤ t ≤ T} ‖x̂(t) - x_δ(t)‖)²`.

## Source correspondence

* Appendix C (`lem:2`) of Wang and Solo (arXiv:2504.12631v1).

## Formalization Notes

* Repairs minor Appendix C display slips in `main.tex`: line 561 omits `1/2` on `∑ Π(α_j, α_j)`;
  line 568 prints `Π(α_j, α_k)` for `Π(α_j, α_{j'})`; and lines 569--570 omit the factor `2` in
  the drift-diffusion cross term `δ ∑_j ΔW_j Π(u, α_j)` and attach a spurious `∑_j ... ε_{j,k}`
  to the deterministic `δ²` term `(1/2) δ² Π(u, u)`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2504_12631

/-! ### 1. Stepwise error terms and exact algebraic decomposition -/
section StepErrorDefs
variable {n m d : ℕ} {Ω : Type*} (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
  (αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
  (α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)))
    (W : Fin d → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (M : ℕ)
  (x₀ : Ω → EuclideanSpace ℝ (Fin (n + m)))

/-- Third-order exponential Taylor remainder `E^a_k`. -/
def stepErrA (k : ℕ) (ω₀ : Ω) : EuclideanSpace ℝ (Fin (n + m)) :=
  let xH := expEMIterate h αs α W T M x₀ k ω₀
  let v := expEMTanVec h αs (stratToItoDrift α) α (gridStep T M : ℝ)
    (fun j : Fin d ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) xH
  geoExp h xH v - xH - v - (1 / 2 : ℝ) • secondFundamentalForm h xH v v
theorem stepErrA_def : stepErrA h αs α W T M x₀ = fun k ω₀ ↦
    let xH := expEMIterate h αs α W T M x₀ k ω₀
    let v := expEMTanVec h αs (stratToItoDrift α) α (gridStep T M : ℝ)
      (fun j : Fin d ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) xH
    geoExp h xH v - xH - v - (1 / 2 : ℝ) • secondFundamentalForm h xH v v := by rfl
@[simp, grind =] theorem stepErrA_apply (k : ℕ) (ω₀ : Ω) : stepErrA h αs α W T M x₀ k ω₀ =
    let xH := expEMIterate h αs α W T M x₀ k ω₀
    let v := expEMTanVec h αs (stratToItoDrift α) α (gridStep T M : ℝ)
      (fun j : Fin d ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) xH
    geoExp h xH v - xH - v - (1 / 2 : ℝ) • secondFundamentalForm h xH v v := by rfl

/-- Diagonal Brownian quadratic-variation curvature remainder `E^b_k`. -/
def stepErrB (k : ℕ) (ω₀ : Ω) : EuclideanSpace ℝ (Fin (n + m)) :=
  let δ := (gridStep T M : ℝ); let xH := expEMIterate h αs α W T M x₀ k ω₀
  (1 / 2 : ℝ) • ∑ j : Fin d, ((W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) ^ 2 - δ) •
    secondFundamentalForm h xH (α j xH) (α j xH)
theorem stepErrB_def : stepErrB h αs α W T M x₀ = fun k ω₀ ↦
    let δ := (gridStep T M : ℝ); let xH := expEMIterate h αs α W T M x₀ k ω₀
    (1 / 2 : ℝ) • ∑ j : Fin d, ((W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) ^ 2 - δ) •
      secondFundamentalForm h xH (α j xH) (α j xH) := by rfl
@[simp, grind =] theorem stepErrB_apply (k : ℕ) (ω₀ : Ω) : stepErrB h αs α W T M x₀ k ω₀ =
    let δ := (gridStep T M : ℝ); let xH := expEMIterate h αs α W T M x₀ k ω₀
    (1 / 2 : ℝ) • ∑ j : Fin d, ((W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) ^ 2 - δ) •
      secondFundamentalForm h xH (α j xH) (α j xH) := by rfl

/-- Off-diagonal Brownian cross-product curvature remainder `E^c_k`. -/
def stepErrC (k : ℕ) (ω₀ : Ω) : EuclideanSpace ℝ (Fin (n + m)) :=
  let xH := expEMIterate h αs α W T M x₀ k ω₀
  let ΔW j := W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀
  (1 / 2 : ℝ) • ∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j,
    (ΔW j * ΔW j') • secondFundamentalForm h xH (α j xH) (α j' xH)
theorem stepErrC_def : stepErrC h αs α W T M x₀ = fun k ω₀ ↦
    let xH := expEMIterate h αs α W T M x₀ k ω₀
    let ΔW j := W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀
    (1 / 2 : ℝ) • ∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j,
      (ΔW j * ΔW j') • secondFundamentalForm h xH (α j xH) (α j' xH) := by rfl
@[simp, grind =] theorem stepErrC_apply (k : ℕ) (ω₀ : Ω) : stepErrC h αs α W T M x₀ k ω₀ =
    let xH := expEMIterate h αs α W T M x₀ k ω₀
    let ΔW j := W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀
    (1 / 2 : ℝ) • ∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j,
      (ΔW j * ΔW j') • secondFundamentalForm h xH (α j xH) (α j' xH) := by rfl

/-- Higher-order drift-diffusion curvature remainder `E^d_k`. -/
def stepErrD (k : ℕ) (ω₀ : Ω) : EuclideanSpace ℝ (Fin (n + m)) :=
  let δ := (gridStep T M : ℝ); let xH := expEMIterate h αs α W T M x₀ k ω₀
  let u := αs xH + stratToItoTanDrift h α xH
  δ • ∑ j : Fin d, (W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) •
    secondFundamentalForm h xH u (α j xH) + ((1 / 2 : ℝ) * δ ^ 2) • secondFundamentalForm h xH u u
theorem stepErrD_def : stepErrD h αs α W T M x₀ = fun k ω₀ ↦
    let δ := (gridStep T M : ℝ); let xH := expEMIterate h αs α W T M x₀ k ω₀
    let u := αs xH + stratToItoTanDrift h α xH
    δ • ∑ j : Fin d, (W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) •
      secondFundamentalForm h xH u (α j xH) +
      ((1 / 2 : ℝ) * δ ^ 2) • secondFundamentalForm h xH u u := by rfl
@[simp, grind =] theorem stepErrD_apply (k : ℕ) (ω₀ : Ω) : stepErrD h αs α W T M x₀ k ω₀ =
    let δ := (gridStep T M : ℝ); let xH := expEMIterate h αs α W T M x₀ k ω₀
    let u := αs xH + stratToItoTanDrift h α xH
    δ • ∑ j : Fin d, (W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) •
      secondFundamentalForm h xH u (α j xH) +
      ((1 / 2 : ℝ) * δ ^ 2) • secondFundamentalForm h xH u u := by rfl

/-- One-step algebraic decomposition comparing `x̂_{k+1} - x̂_k` with `expEMEulerVec`. -/
theorem expEMIterate_succ_sub_eulerVec_eq {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
      {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    (hr : IsRegularZeroLocus h) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (M : ℕ) {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))} (k : ℕ) {ω₀ : Ω}
      (hx₀ : x₀ ω₀ ∈ zeroLocus h) :
    expEMIterate h αs α W T M x₀ (k + 1) ω₀ - expEMIterate h αs α W T M x₀ k ω₀ -
        expEMEulerVec αs (stratToItoDrift α) α (gridStep T M : ℝ)
          (fun j ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀)
          (expEMIterate h αs α W T M x₀ k ω₀) =
      stepErrA h αs α W T M x₀ k ω₀ + stepErrB h αs α W T M x₀ k ω₀ +
        stepErrC h αs α W T M x₀ k ω₀ + stepErrD h αs α W T M x₀ k ω₀ := by
  set δ := (gridStep T M : ℝ); set xH := expEMIterate h αs α W T M x₀ k ω₀
  set ΔW : Fin d → ℝ := fun j ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀
  set v := expEMTanVec h αs (stratToItoDrift α) α δ ΔW xH
  set u := αs xH + stratToItoTanDrift h α xH; set B := secondFundamentalForm h xH
  have hx := expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M hx₀ k
  have hh : ContDiffAt ℝ 2 h xH := hr.contDiff.contDiffAt.of_le (by norm_num)
  have hv : v = δ • u + ∑ j : Fin d, ΔW j • α j xH := by
    dsimp only [v, u]; rw [expEMTanVec_eq_of_mem_tangentSpace δ ΔW
      (htan.αs_mem_tangentSpace hx) (htan.α_mem_tangentSpace hx), stratToItoTanDrift_def]
  have heul : expEMEulerVec αs (stratToItoDrift α) α δ ΔW xH - v =
      (1 / 2 : ℝ) • ∑ j : Fin d, δ • B (α j xH) (α j xH) := by
    rw [expEMEulerVec_apply, hv, stratToItoDrift_eq_tan_add_norm h α xH,
      stratToItoNormDrift_eq_half_sum_secondFundamentalForm hr hx (hα_diff xH hx)
        (fun y hy j ↦ htan.α_mem_tangentSpace hy j)]
    dsimp only [u, B]; rw [smul_add, smul_add, smul_add, smul_comm δ (1 / 2 : ℝ), smul_sum]; abel
  have hs1 : ∀ j, B (α j xH) u = B u (α j xH) := fun j ↦ secondFundamentalForm_symm hh _ _
  have hs2 : ∀ j j', B (α j' xH) (α j xH) = B (α j xH) (α j' xH) :=
    fun j j' ↦ secondFundamentalForm_symm hh _ _
  have hB : B v v = (δ ^ 2) • B u u + (2 * δ) • ∑ j : Fin d, ΔW j • B u (α j xH) +
      ((∑ j : Fin d, (ΔW j) ^ 2 • B (α j xH) (α j xH)) + ∑ j : Fin d,
        ∑ j' ∈ Finset.univ.erase j, (ΔW j * ΔW j') • B (α j xH) (α j' xH)) := by
    rw [hv]; simp only [map_add, map_smul, map_sum, FunLike.coe_add, FunLike.coe_smul,
      FunLike.coe_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hs1, hs2, smul_add,
      Finset.sum_add_distrib, smul_sum, smul_smul, sq]
    rw [← add_assoc, add_assoc ((δ * δ) • B u u), (Finset.sum_add_distrib ..).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [← add_smul, show δ * ΔW j + ΔW j * δ = 2 * δ * ΔW j by ring])]
    congr 1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.add_sum_erase Finset.univ
      (fun j' ↦ (ΔW j * ΔW j') • B (α j xH) (α j' xH)) (Finset.mem_univ j)).symm
  rw [expEMIterate_succ, expEMStep_def, stepErrA_apply, stepErrB_apply, stepErrC_apply,
    stepErrD_apply]; dsimp only
  rw [show geoExp h xH v - xH - expEMEulerVec αs (stratToItoDrift α) α δ ΔW xH =
      (geoExp h xH v - xH - v - (1 / 2 : ℝ) • B v v) +
        ((1 / 2 : ℝ) • B v v - (expEMEulerVec αs (stratToItoDrift α) α δ ΔW xH - v)) by abel,
    heul, hB, show ∑ j : Fin d, ((ΔW j) ^ 2 - δ) • B (α j xH) (α j xH) =
      (∑ j : Fin d, (ΔW j) ^ 2 • B (α j xH) (α j xH)) -
        ∑ j : Fin d, δ • B (α j xH) (α j xH) by simp [sub_smul],
    smul_add, smul_add, smul_add, smul_sub, smul_smul, smul_smul,
    show ((1 / 2 : ℝ) * (2 * δ)) = δ by ring]; abel
end StepErrorDefs

/-! ### 2. Grid telescoping and continuous-time 6-term pathwise inequality -/
section TelescopingAndPathwise
variable {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
  {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
  {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}

/-- Strong measurability of a `ContinuousOn` function on `zeroLocus h` evaluated along
`expEMIterate`. -/
theorem stronglyMeasurable_comp_expEMIterate_on {F : Type*} [TopologicalSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] [Zero F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] (hr : IsRegularZeroLocus h) {L : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hW_ad : ∀ j, Adapted ℱ (W j)) {f : EuclideanSpace ℝ (Fin (n + m)) → F}
      (hf : ContinuousOn f (zeroLocus h))
    (k : ℕ) :
    StronglyMeasurable[ℱ (gridPt T M k)] (fun ω₀ ↦ f (expEMIterate h αs α W T M x₀ k ω₀)) := by
  classical
  have hsm := expEMIterate_stronglyMeasurable_of_lipschitz hr hL T M hx₀_mem hx₀ hW_ad k
  have hm := ContinuousOn.measurable_piecewise hf (continuous_const (y := (0 : F))).continuousOn
    hr.isClosed_zeroLocus.measurableSet
  rw [show (fun ω₀ ↦ f (expEMIterate h αs α W T M x₀ k ω₀)) = fun ω₀ ↦
      (zeroLocus h).piecewise f (0 : EuclideanSpace ℝ (Fin (n + m)) → F)
        (expEMIterate h αs α W T M x₀ k ω₀) from
    funext fun ω₀ ↦ (Set.piecewise_eq_of_mem _ _ _
      (expEMIterate_mem_zeroLocus T M (hx₀_mem ω₀) k)).symm]
  exact (hm.comp hsm.measurable).stronglyMeasurable

/-- At time `0`, `auxProcess` agrees `P`-a.e. with `x₀` under `HasCoeffLipschitz` and
`HasCoeffBound`, without requiring $L^2$ integrability of `x₀`. -/
theorem auxProcess_zero_ae_eq_of_lipschitz [IsProbabilityMeasure P] (hr : IsRegularZeroLocus h)
    {L C : ℝ} (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) :
    auxProcess h αs α ℱ W P hW T M x₀ 0 =ᵐ[P] x₀ := by
  let xHat := expEMIterate h αs α W T M x₀
  have hbi : ∀ i : Fin (n + m), ∀ j : Fin d, BrownianIntegrable ℱ P
      (simpleHolding (gridPt T M) M (fun k ω' ↦ α j (xHat k ω') i)) := fun i j ↦ by
    have hsm := fun k ↦ stronglyMeasurable_comp_expEMIterate_on hr hL T M hx₀_mem hx₀
      (fun j' ↦ (hW j').adapted)
      ((PiLp.continuous_apply 2 (fun _ : Fin (n + m) ↦ ℝ) i).comp_continuousOn
        (hL.continuousOn_α j)) k
    exact brownianIntegrable_simpleHolding (fun k _ ↦ hsm k) fun k _ ↦
      MemLp.of_bound ((hsm k).mono (ℱ.le _)).aestronglyMeasurable C (.of_forall fun ω' ↦ by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (α j (xHat k ω')) i).trans
          (hC.norm_α_le (expEMIterate_mem_zeroLocus T M (hx₀_mem ω') k) j))
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    (hW j).itoIntegral_zero_ae_eq (hW_cont j) (hbi i j)] with ω₀ hω
  ext i; rw [auxProcess_apply, Set.Ioc_self, MeasureTheory.setIntegral_empty, add_zero,
    Finset.sum_eq_zero fun j _ ↦ hω i j, add_zero]

/-- Grid-point telescoping identity for `x̂_m - x_δ(t_m)` (`P`-a.s. for all `m' ≤ M`). -/
theorem expEMIterate_sub_auxProcess_gridPt [IsProbabilityMeasure P] (hr : IsRegularZeroLocus h)
    (htan : IsTangentCoeff h αs α) (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    {L C : ℝ} (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) :
    ∀ᵐ ω₀ ∂P, ∀ m' ≤ M, expEMIterate h αs α W T M x₀ m' ω₀ -
        auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M m') ω₀ =
      ∑ k ∈ Finset.range m', (stepErrA h αs α W T M x₀ k ω₀ + stepErrB h αs α W T M x₀ k ω₀ +
        stepErrC h αs α W T M x₀ k ω₀ + stepErrD h αs α W T M x₀ k ω₀) := by
  filter_upwards [auxProcess_zero_ae_eq_of_lipschitz (hW := hW) hr hL hC T M hx₀_mem hx₀ hW_cont,
    auxProcess_gridPt_step (hW := hW) hr hL hC T M hx₀_mem hx₀ hW_cont] with ω₀ h0 hstep m' hm'
  induction m' with
  | zero => simp [h0]
  | succ k ih =>
    have hk : k < M := Nat.lt_of_succ_le hm'
    rw [show expEMIterate h αs α W T M x₀ (k + 1) ω₀ -
        auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M (k + 1)) ω₀ =
        (expEMIterate h αs α W T M x₀ k ω₀ -
          auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M k) ω₀) +
        (expEMIterate h αs α W T M x₀ (k + 1) ω₀ - expEMIterate h αs α W T M x₀ k ω₀ -
          (auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M (k + 1)) ω₀ -
            auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M k) ω₀)) by abel,
      ih hk.le, hstep k hk, expEMIterate_succ_sub_eulerVec_eq hr htan hα_diff W T M k (hx₀_mem ω₀),
      Finset.sum_range_succ]

/-- Product identity `(M : ℝ) * (gridStep T M : ℝ) = (T : ℝ)` when `0 < M`. -/
theorem mul_gridStep_eq (T : ℝ≥0) {M : ℕ} (hM : 0 < M) :
    (M : ℝ) * (gridStep T M : ℝ) = (T : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (gridPt_self (T := T) hM.ne')
  rwa [gridPt_def, NNReal.coe_mul, NNReal.coe_natCast] at h

/-- Norm bound on `expEMEulerVec` at points in `zeroLocus h` under `HasCoeffBound`. -/
theorem norm_eulerVec_le {C δ : ℝ} (hC : HasCoeffBound h αs (stratToItoDrift α) α C)
    (hδ : 0 ≤ δ) (ΔW : Fin d → ℝ) {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ zeroLocus h) :
    ‖expEMEulerVec αs (stratToItoDrift α) α δ ΔW x‖ ≤ 2 * C * δ + C * ∑ j : Fin d, |ΔW j| := by
  rw [expEMEulerVec_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg hδ]
    have hsum : ‖αs x + stratToItoDrift α x‖ ≤ 2 * C :=
      (norm_add_le _ _).trans (by linarith [hC.norm_αs_le hx, hC.norm_αd_le hx])
    exact (mul_le_mul_of_nonneg_left hsum hδ).trans_eq (by ring)
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (Finset.mul_sum _ _ _).symm)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC.norm_α_le hx j) (abs_nonneg _)

/-- For `0 < T`, `0 < M`, and `t < T`, `gridIndex T M t < M` and
`t ∈ [gridPt T M (gridIndex T M t), gridPt T M (gridIndex T M t + 1))`. -/
theorem gridIndex_lt_and_mem_Ico {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) {t : ℝ≥0}
    (ht : t < T) : gridIndex T M t < M ∧
      t ∈ Set.Ico (gridPt T M (gridIndex T M t)) (gridPt T M (gridIndex T M t + 1)) := by
  have hne : ¬ (T = 0 ∨ M = 0) := by rintro (rfl | rfl) <;> simp_all
  have hδ : (0 : ℝ) < (gridStep T M : ℝ) := NNReal.coe_pos.2 (gridStep_pos hT hM)
  let q := Nat.floor ((t : ℝ) / (gridStep T M : ℝ))
  have hqM : q < M := (Nat.floor_lt (by positivity)).2 ((div_lt_iff₀ hδ).2 (by
    rw [mul_gridStep_eq T hM]; exact NNReal.coe_lt_coe.2 ht))
  rw [show gridIndex T M t = q by simp [gridIndex_def, hne, q, min_eq_left hqM.le]]
  refine ⟨hqM, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, gridPt_def, NNReal.coe_mul, NNReal.coe_natCast]
    exact (le_div_iff₀ hδ).1 (Nat.floor_le (by positivity))
  · rw [← NNReal.coe_lt_coe, gridPt_def, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add,
      Nat.cast_one]
    exact (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)

private lemma norm_path_sub_le_ae [IsProbabilityMeasure P] (hr : IsRegularZeroLocus h)
    (htan : IsTangentCoeff h αs α) (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    {L C : ℝ} (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) :
    ∀ᵐ ω₀ ∂P, ∀ t ∈ Set.Icc 0 T,
      ‖expEMPath h αs α W T M x₀ t ω₀ - auxProcess h αs α ℱ W P hW T M x₀ t ω₀‖ ≤
        partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrA h αs α W T M x₀ k ω'‖) M ω₀ +
        partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrB h αs α W T M x₀ k ω'‖) M ω₀ +
        partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrC h αs α W T M x₀ k ω'‖) M ω₀ +
        partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrD h αs α W T M x₀ k ω'‖) M ω₀ +
        2 * C * (gridStep T M : ℝ) + C * ∑ j : Fin d, gridOsc (W j) T M ω₀ := by
  filter_upwards [ae_all_iff.mpr hW_cont,
    expEMIterate_sub_auxProcess_gridPt (hW := hW) hr htan hα_diff hL hC T M hx₀_mem hx₀ hW_cont,
    ae_all_iff.mpr fun k : Fin M ↦ auxProcess_step_formula_of_lipschitz
      (hW := hW) hr hL hC T k.2 hx₀_mem hx₀ hW_cont] with ω₀ hcont htel hstep t ht
  let pE (E : ℕ → Ω → EuclideanSpace ℝ (Fin (n + m))) :=
    partialSups (fun m₁ ω' ↦ ‖∑ k ∈ Finset.range m₁, E k ω'‖) M ω₀
  have hp : ∀ (E : ℕ → Ω → EuclideanSpace ℝ (Fin (n + m))) {m'}, m' ≤ M → ‖∑ k ∈ Finset.range m',
    E k ω₀‖ ≤ pE E :=
    fun E _ hm' ↦ le_partialSups_of_le (fun m₁ ω' ↦ ‖∑ k ∈ Finset.range m₁, E k ω'‖) hm' ω₀
  have hgrid : ∀ m' ≤ M, ‖expEMIterate h αs α W T M x₀ m' ω₀ -
      auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M m') ω₀‖ ≤
      pE (stepErrA h αs α W T M x₀) + pE (stepErrB h αs α W T M x₀) +
        pE (stepErrC h αs α W T M x₀) + pE (stepErrD h αs α W T M x₀) := fun m' hm' ↦ by
    rw [htel m' hm']; simp only [Finset.sum_add_distrib]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hp _ hm') (hp _ hm'))) (hp _ hm'))) (hp _ hm'))
  obtain h_eq | ht_lt := ht.2.eq_or_lt
  · have hM_bd := hgrid M le_rfl; rw [gridPt_self hM.ne'] at hM_bd
    rw [h_eq, expEMPath_self_eq hT hM ω₀]
    have hosc_nn : 0 ≤ C * ∑ j : Fin d, gridOsc (W j) T M ω₀ :=
      mul_nonneg hC.pos.le (Finset.sum_nonneg fun j _ ↦ gridOsc_nonneg (W j) T M ω₀)
    linarith [show (0 : ℝ) ≤ 2 * C * (gridStep T M : ℝ) by positivity [hC.pos]]
  · obtain ⟨hk, ht_Ico⟩ := gridIndex_lt_and_mem_Ico hT hM ht_lt
    set k := gridIndex T M t; set xHat := expEMIterate h αs α W T M x₀ k ω₀
    have hx := expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem ω₀) k
    have hstep_k := hstep ⟨k, hk⟩ t ⟨ht_Ico.1, ht_Ico.2.le⟩; dsimp only at hstep_k
    rw [expEMPath_eq_iterate_of_mem_Ico hT hM hk ht_Ico ω₀, hstep_k,
      show ∀ a b c e : EuclideanSpace ℝ (Fin (n + m)), a - (b + c + e) =
        (a - b) - c - e by intros; abel]
    have hhi : (t : ℝ) ≤ (gridPt T M (k + 1) : ℝ) := NNReal.coe_le_coe.2 ht_Ico.2.le
    rw [gridPt_add_one, NNReal.coe_add] at hhi
    have hdt : 0 ≤ (t : ℝ) - (gridPt T M k : ℝ) := sub_nonneg.2 (NNReal.coe_le_coe.2 ht_Ico.1)
    have heul_bd := norm_eulerVec_le hC hdt (fun j ↦ W j t ω₀ - W j (gridPt T M k) ω₀) hx
    rw [expEMEulerVec_apply] at heul_bd
    have hosc : ∑ j : Fin d, |W j t ω₀ - W j (gridPt T M k) ω₀| ≤
        ∑ j : Fin d, gridOsc (W j) T M ω₀ := Finset.sum_le_sum fun j _ ↦ by
      simpa only [gridPt_def, gridStep_def] using gridOsc_ge_abs_sub (hcont j) ⟨k, hk⟩
        ⟨by simpa only [gridPt_def, gridStep_def] using ht_Ico.1,
         by simpa only [gridPt_def, gridStep_def] using ht_Ico.2.le⟩
    have hmul : 2 * C * ((t : ℝ) - (gridPt T M k : ℝ)) ≤ 2 * C * (gridStep T M : ℝ) :=
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hhi) (by positivity [hC.pos])
    have hsum_bd := (norm_sub_le (xHat - auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M k) ω₀)
        (((t : ℝ) - (gridPt T M k : ℝ)) • (αs xHat + stratToItoDrift α xHat) +
          ∑ j : Fin d, (W j t ω₀ - W j (gridPt T M k) ω₀) • α j xHat))
    linarith [heul_bd, hmul, mul_le_mul_of_nonneg_left hosc hC.pos.le, hgrid k hk.le,
      show ‖xHat - auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M k) ω₀ -
          ((t : ℝ) - (gridPt T M k : ℝ)) • (αs xHat + stratToItoDrift α xHat) -
          ∑ j : Fin d, (W j t ω₀ - W j (gridPt T M k) ω₀) • α j xHat‖ =
        ‖xHat - auxProcess h αs α ℱ W P hW T M x₀ (gridPt T M k) ω₀ -
          (((t : ℝ) - (gridPt T M k : ℝ)) • (αs xHat + stratToItoDrift α xHat) +
            ∑ j : Fin d, (W j t ω₀ - W j (gridPt T M k) ω₀) • α j xHat)‖ from
        congrArg norm (by abel)]

/-- Almost-sure boundedness of `t ↦ ‖expEMPath(t) - auxProcess(t)‖` on `[0, T]`. -/
theorem bddAbove_norm_expEMPath_sub_auxProcess_ae [IsProbabilityMeasure P]
    (hr : IsRegularZeroLocus h) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x) {L C : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) :
    ∀ᵐ ω₀ ∂P, BddAbove ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
      auxProcess h αs α ℱ W P hW T M x₀ t ω₀‖) '' Set.Icc 0 T) := by
  filter_upwards [norm_path_sub_le_ae (hW := hW) hr htan hα_diff hL hC hT hM hx₀_mem hx₀ hW_cont]
    with ω₀ hbd
  exact ⟨partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrA h αs α W T M x₀ k ω'‖) M ω₀ +
      partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrB h αs α W T M x₀ k ω'‖) M ω₀ +
      partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrC h αs α W T M x₀ k ω'‖) M ω₀ +
      partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrD h αs α W T M x₀ k ω'‖) M ω₀ +
      2 * C * (gridStep T M : ℝ) + C * ∑ j : Fin d, gridOsc (W j) T M ω₀,
    fun _ ⟨t, ht, hme⟩ ↦ hme ▸ hbd t ht⟩

/-- Six-term continuous-time pathwise bound on `(sup_{0 ≤ t ≤ T} ‖x̂(t) - x_δ(t)‖)²` (`P`-a.s.). -/
theorem sq_sSup_norm_expEMPath_sub_auxProcess_le_ae [IsProbabilityMeasure P]
    (hr : IsRegularZeroLocus h) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x) {L C : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) :
    ∀ᵐ ω₀ ∂P, (sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
        auxProcess h αs α ℱ W P hW T M x₀ t ω₀‖) '' Set.Icc 0 T)) ^ 2 ≤
      6 * ((partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrA h αs α W T M x₀ k ω'‖)
            M ω₀) ^ 2 +
          (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrB h αs α W T M x₀ k ω'‖)
            M ω₀) ^ 2 +
          (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrC h αs α W T M x₀ k ω'‖)
            M ω₀) ^ 2 +
          (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrD h αs α W T M x₀ k ω'‖)
            M ω₀) ^ 2 +
          (2 * C * (gridStep T M : ℝ)) ^ 2 + C ^ 2 * (∑ j : Fin d, gridOsc (W j) T M ω₀) ^ 2) := by
  filter_upwards [norm_path_sub_le_ae (hW := hW) hr htan hα_diff hL hC hT hM hx₀_mem hx₀ hW_cont]
    with ω₀ hbd
  let S := (fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
    auxProcess h αs α ℱ W P hW T M x₀ t ω₀‖) '' Set.Icc 0 T
  have hsup_nn : 0 ≤ sSup S := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have hsup_le : sSup S ≤
      partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrA h αs α W T M x₀ k ω'‖) M ω₀ +
      partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrB h αs α W T M x₀ k ω'‖) M ω₀ +
      partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrC h αs α W T M x₀ k ω'‖) M ω₀ +
      partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrD h αs α W T M x₀ k ω'‖) M ω₀ +
      2 * C * (gridStep T M : ℝ) + C * ∑ j : Fin d, gridOsc (W j) T M ω₀ :=
    csSup_le ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hbd t ht)
  have hsix : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ, (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) ^ 2 ≤
      6 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 + x₆ ^ 2) := fun x₁ x₂ x₃ x₄ x₅ x₆ ↦ by
    nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
      sq_nonneg (x₁ - x₅), sq_nonneg (x₁ - x₆), sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄),
      sq_nonneg (x₂ - x₅), sq_nonneg (x₂ - x₆), sq_nonneg (x₃ - x₄), sq_nonneg (x₃ - x₅),
      sq_nonneg (x₃ - x₆), sq_nonneg (x₄ - x₅), sq_nonneg (x₄ - x₆), sq_nonneg (x₅ - x₆)]
  exact ((sq_le_sq₀ hsup_nn (hsup_nn.trans hsup_le)).2 hsup_le).trans
    ((hsix _ _ _ _ _ _).trans_eq (by ring))

end TelescopingAndPathwise

end Papers.arxiv_2504_12631
