/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Francesca Cavallini,
   Svetlana Dubinkina, Gabriel J. Lord, "Neural Field Equations with random data",
   arXiv:2505.16343, https://arxiv.org/abs/2505.16343. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16343.ProjectedFiniteDimNoise

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Intended-Domain Non-Vacuity Witnesses

Constructs concrete, non-degenerate intended-domain objects for *Neural Field Equations with random
data* (`arXiv:2505.16343`) on the compact spatial domain `D = closedBall 0 1 ⊆ ℝ¹` (with positive
Lebesgue measure), time interval `J = [0, 1]`, and a non-degenerate two-point uniform probability
space `Ω = Bool`, jointly verifying the hypotheses of all main well-posedness, `L^p`-regularity,
finite-dimensional noise, and spatial-projection theorems across both phase spaces
`X ∈ {C(D), L²(D)}` and both linear (`L = 1`) and nonlinear (`L = 0`) models under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2505_16343.nonVacDomain`: compact spatial domain `closedBall 0 1 ⊆ ℝ¹`.
* `Papers.arxiv_2505_16343.coinMeasure`, `Papers.arxiv_2505_16343.coinCoord`: non-degenerate
  two-point uniform probability measure on `Bool` with distinct positive realizations `1` and `2`.
* `Papers.arxiv_2505_16343.witnessKernel`, `Papers.arxiv_2505_16343.witnessFiring`,
  `Papers.arxiv_2505_16343.witnessForcing`, `Papers.arxiv_2505_16343.witnessInit`,
  `Papers.arxiv_2505_16343.witnessSubspace`, `Papers.arxiv_2505_16343.witnessProj`:
  non-degenerate random data and nontrivial idempotent spatial projector on `C(D)` and `L²(D)`.
* `Papers.arxiv_2505_16343.nonvac_wellPosedness_and_regularity`: joint instantiation of
  `exists_unique_nrnfSolution`, `lpRegularity_linear`, `lpRegularity_nonlinear`,
  `finDimNoise_linear`, `finDimNoise_nonlinear`, `cor_uLRho_linear`, and `cor_uLRho_nonlinear`.
* `Papers.arxiv_2505_16343.nonvac_spatialProjection_and_regularity`: joint instantiation of
  `exists_unique_nrnfProjSolution`, `exists_uniform_bounds_nrnfProjSolution`,
  `lpRegularity_proj_linear`, `lpRegularity_proj_nonlinear`, `finDimNoise_proj_linear`,
  `finDimNoise_proj_nonlinear`, `cor_uLRho_proj_linear`, and `cor_uLRho_proj_nonlinear`.

## Source correspondence

* Intended-domain joint-satisfiability verification for the domain through finite-dimensional noise
  hypotheses and main theorems (Theorems 4.2, 4.6, 6.2, 6.3; Lemmas 5.2, 6.5; Corollaries 5.3, 6.6).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

namespace Papers.arxiv_2505_16343

/-! ### Section 1: Concrete Spatial Domain, Probability Space, and Random Data -/

section ConcreteObjects

/-- Concrete compact spatial domain `D = closedBall 0 1 ⊆ ℝ¹` (`hyp:domain`). -/
def nonVacDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1

instance instCompactSpaceNonVacDomain : CompactSpace nonVacDomain :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

instance instNonemptyNonVacDomain : Nonempty nonVacDomain :=
  ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

theorem domainMeasure_nonVacDomain_pos :
    0 < (domainMeasure nonVacDomain).real Set.univ := by
  have hvol : 0 < volume nonVacDomain :=
    Metric.measure_closedBall_pos volume 0 zero_lt_one
  have hfin : volume nonVacDomain ≠ ∞ :=
    (isCompact_of_compactSpace nonVacDomain).measure_lt_top.ne
  rw [Measure.real, domainMeasure_univ_eq_volume]
  exact ENNReal.toReal_pos hvol.ne' hfin

/-- Uniform probability measure on `Bool`: `(1/2) δ_true + (1/2) δ_false`. -/
def coinMeasure : Measure Bool :=
  ((1 : ℝ≥0∞) / 2) • Measure.dirac true + ((1 : ℝ≥0∞) / 2) • Measure.dirac false

instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure :=
  ⟨by simp [coinMeasure, ENNReal.inv_two_add_inv_two]⟩

/-- Non-constant real random variable on `Bool` taking distinct values `2` and `1`. -/
def coinCoord (b : Bool) : ℝ := if b then 2 else 1

theorem coinCoord_true : coinCoord true = 2 := by rw [coinCoord]; rfl

theorem coinCoord_false : coinCoord false = 1 := by rw [coinCoord]; rfl

theorem coinCoord_mem_Icc (b : Bool) : coinCoord b ∈ Set.Icc (1 : ℝ) 2 := by
  cases b <;> simp [coinCoord]

/-- Constant-one element of `PhaseSpace nonVacDomain c`. -/
def witnessUnitVec (c : PhaseChoice) : PhaseSpace nonVacDomain c :=
  match c with
  | .cont => ContinuousMap.const nonVacDomain (1 : ℝ)
  | .l2 => (memLp_const (1 : ℝ) (p := (2 : ℝ≥0∞)) (μ := domainMeasure nonVacDomain)).toLp
      (fun _ ↦ 1)

theorem witnessUnitVec_ne_zero (c : PhaseChoice) : witnessUnitVec c ≠ 0 := by
  cases c with
  | cont =>
      intro h
      have h0 := DFunLike.congr_fun h ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      simp [witnessUnitVec] at h0
  | l2 =>
      intro h
      have hconst_zero : (fun _ : nonVacDomain ↦ (1 : ℝ)) =ᵐ[domainMeasure nonVacDomain] 0 := by
        have h1 := (memLp_const (1 : ℝ) (p := (2 : ℝ≥0∞))
          (μ := domainMeasure nonVacDomain)).coeFn_toLp
        have h0 : (witnessUnitVec .l2 : nonVacDomain → ℝ) =ᵐ[domainMeasure nonVacDomain] 0 := by
          rw [h]; exact Lp.coeFn_zero ℝ 2 (domainMeasure nonVacDomain)
        exact h1.symm.trans h0
      have hne : domainMeasure nonVacDomain Set.univ ≠ 0 := by
        intro h0
        have hpos := domainMeasure_nonVacDomain_pos
        rw [Measure.real, h0, ENNReal.toReal_zero] at hpos
        exact lt_irrefl 0 hpos
      have hmeas_ne : (domainMeasure nonVacDomain) {x : nonVacDomain | (1 : ℝ) ≠ 0} = 0 :=
        hconst_zero
      simp [hne] at hmeas_ne

/-- Non-zero random synaptic kernel on `nonVacDomain`, scaled by `coinCoord`. -/
def witnessKernel (c : PhaseChoice) (b : Bool) : KernelSpace nonVacDomain c :=
  match c with
  | .cont =>
      coinCoord b • kernelContOfContinuousCLM (ContinuousMap.const (nonVacDomain × nonVacDomain) 1)
  | .l2 =>
      coinCoord b • kernelL2OfLinftyCLM
        ((memLp_const (1 : ℝ) (p := ∞)
          (μ := (domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain))).toLp (fun _ ↦ 1))

private theorem witnessKernel_base_ne_zero (c : PhaseChoice) :
    witnessKernel c false ≠ 0 := by
  cases c with
  | cont =>
      intro h
      have h1 : kernelContOfContinuousCLM
          (ContinuousMap.const (nonVacDomain × nonVacDomain) (1 : ℝ)) = 0 := by
        simpa [witnessKernel, coinCoord] using h
      have hx0 : nonVacDomain := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      have happly : ContinuousMap.toLp 1 (domainMeasure nonVacDomain) ℝ
          ((ContinuousMap.const (nonVacDomain × nonVacDomain) (1 : ℝ)).curry hx0) = 0 := by
        rw [← kernelContOfContinuousCLM_apply]
        simpa using DFunLike.congr_fun h1 hx0
      have hconst_zero : (fun _ : nonVacDomain ↦ (1 : ℝ)) =ᵐ[domainMeasure nonVacDomain] 0 := by
        have hcoe : (ContinuousMap.toLp 1 (domainMeasure nonVacDomain) ℝ
            ((ContinuousMap.const (nonVacDomain × nonVacDomain) (1 : ℝ)).curry hx0) :
            nonVacDomain → ℝ) =ᵐ[domainMeasure nonVacDomain] fun _ ↦ (1 : ℝ) :=
          ContinuousMap.coeFn_toLp (domainMeasure nonVacDomain)
            ((ContinuousMap.const (nonVacDomain × nonVacDomain) (1 : ℝ)).curry hx0)
        have h0 : (ContinuousMap.toLp 1 (domainMeasure nonVacDomain) ℝ
            ((ContinuousMap.const (nonVacDomain × nonVacDomain) (1 : ℝ)).curry hx0) :
            nonVacDomain → ℝ) =ᵐ[domainMeasure nonVacDomain] 0 := by
          rw [happly]; exact Lp.coeFn_zero ℝ 1 (domainMeasure nonVacDomain)
        exact hcoe.symm.trans h0
      have hne : domainMeasure nonVacDomain Set.univ ≠ 0 := by
        intro h0
        have hpos := domainMeasure_nonVacDomain_pos
        rw [Measure.real, h0, ENNReal.toReal_zero] at hpos
        exact lt_irrefl 0 hpos
      have hmeas_ne : (domainMeasure nonVacDomain) {x : nonVacDomain | (1 : ℝ) ≠ 0} = 0 :=
        hconst_zero
      simp [hne] at hmeas_ne
  | l2 =>
      intro h
      have h1 : kernelL2OfLinftyCLM
          ((memLp_const (1 : ℝ) (p := ∞)
            (μ := (domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain))).toLp
              (fun _ ↦ 1)) = 0 := by
        simpa [witnessKernel, coinCoord] using h
      have hprod_ne : ((domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain))
          Set.univ ≠ 0 := by
        rw [← Set.univ_prod_univ, Measure.prod_prod]
        have hpos := domainMeasure_nonVacDomain_pos
        have hne : domainMeasure nonVacDomain Set.univ ≠ 0 := by
          intro h0; rw [Measure.real, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
        exact mul_ne_zero hne hne
      have hzero : (fun _ : nonVacDomain × nonVacDomain ↦ (1 : ℝ)) =ᵐ[
          (domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain)] 0 := by
        have hmem := memLp_const (1 : ℝ) (p := ∞)
          (μ := (domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain))
        have hcoe := hmem.coeFn_toLp
        have htop : (hmem.toLp (fun _ ↦ 1) : nonVacDomain × nonVacDomain → ℝ) =ᵐ[
            (domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain)]
            (kernelL2OfLinftyCLM (hmem.toLp (fun _ ↦ 1)) :
              nonVacDomain × nonVacDomain → ℝ) := by
          have hmem2 := MemLp.mono_exponent (Lp.memLp (hmem.toLp (fun _ ↦ 1)))
            (show (2 : ℝ≥0∞) ≤ ∞ from le_top)
          exact hmem2.coeFn_toLp.symm
        have h0 : (kernelL2OfLinftyCLM (hmem.toLp (fun _ ↦ 1)) :
            nonVacDomain × nonVacDomain → ℝ) =ᵐ[
            (domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain)] 0 := by
          rw [h1]
          exact Lp.coeFn_zero ℝ 2 ((domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain))
        exact hcoe.symm.trans (htop.trans h0)
      have hmeas_zero : ((domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain))
          {p : nonVacDomain × nonVacDomain | (1 : ℝ) ≠ 0} = 0 := hzero
      simp [hprod_ne] at hmeas_zero

theorem witnessKernel_ne_zero (c : PhaseChoice) (b : Bool) : witnessKernel c b ≠ 0 := by
  cases b with
  | false => exact witnessKernel_base_ne_zero c
  | true =>
      have hne := witnessKernel_base_ne_zero c
      have htwo : witnessKernel c true = (2 : ℝ) • witnessKernel c false := by
        cases c <;> simp [witnessKernel, coinCoord]
      rw [htwo]
      exact smul_ne_zero two_ne_zero hne

theorem witnessKernel_true_ne_false (c : PhaseChoice) :
    witnessKernel c true ≠ witnessKernel c false := by
  have htwo : witnessKernel c true = (2 : ℝ) • witnessKernel c false := by
    cases c <;> simp [witnessKernel, coinCoord]
  intro heq
  rw [htwo] at heq
  have hsub : ((2 : ℝ) - 1) • witnessKernel c false = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  norm_num at hsub
  exact witnessKernel_base_ne_zero c hsub

private def arctanBCF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨Real.arctan, Real.continuous_arctan⟩ Real.pi
    fun x y ↦ by
      change |Real.arctan x - Real.arctan y| ≤ Real.pi
      have hx : |Real.arctan x| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
      have hy : |Real.arctan y| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan y).le, (Real.arctan_lt_pi_div_two y).le⟩
      linarith [abs_sub (Real.arctan x) (Real.arctan y)]

private def arctanDerivBCF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ (1 + x ^ 2)⁻¹,
      (continuous_const.add (continuous_pow 2)).inv₀ fun x ↦
        ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x))⟩
    1 fun x y ↦ by
      change |(1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹| ≤ 1
      have hx0 : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
      have hy0 : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
      have hx1 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have hy1 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      rw [abs_le]
      constructor <;> linarith

/-- Base sigmoidal firing rate `f₀(u) = arctan(u) ∈ BC¹(ℝ)`. -/
def arctanFiring : BoundedContDiffOne where
  toBCF := arctanBCF
  derivBCF := arctanDerivBCF
  hasDerivAt x := by
    change HasDerivAt Real.arctan (1 + x ^ 2)⁻¹ x
    simpa only [one_div] using Real.hasDerivAt_arctan x

/-- Non-degenerate nonlinear random firing rate `f(u, b) = coinCoord b * arctan(u)`. -/
def witnessFiring (b : Bool) : BoundedContDiffOne :=
  coinCoord b • arctanFiring

theorem witnessFiring_ne_zero (b : Bool) : witnessFiring b ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  change coinCoord b * Real.arctan 1 = 0 at h1
  have hpos : 0 < coinCoord b := by cases b <;> norm_num [coinCoord]
  have harc : Real.arctan 1 ≠ 0 := by rw [Real.arctan_one]; positivity
  exact mul_ne_zero hpos.ne' harc h1

theorem witnessFiring_true_ne_false : witnessFiring true ≠ witnessFiring false := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  change 2 * Real.arctan 1 = 1 * Real.arctan 1 at h1
  have harc : Real.arctan 1 ≠ 0 := by rw [Real.arctan_one]; positivity
  have : Real.arctan 1 = 0 := by linarith
  exact harc this

/-- Non-zero time-varying random forcing `g(t, b) = coinCoord b * (1 + t) • 1` on `[0, 1]`. -/
def witnessForcing (c : PhaseChoice) (b : Bool) :
    C(Set.Icc (0 : ℝ) 1, PhaseSpace nonVacDomain c) :=
  ⟨fun t ↦ (coinCoord b * (1 + (t : ℝ))) • witnessUnitVec c,
    ((continuous_const.mul (continuous_const.add continuous_subtype_val)).smul continuous_const)⟩

/-- Non-zero random initial condition `v(b) = coinCoord b • 1`. -/
def witnessInit (c : PhaseChoice) (b : Bool) : PhaseSpace nonVacDomain c :=
  coinCoord b • witnessUnitVec c

/-! ### Section 2: Nontrivial Idempotent Spatial Projector -/

/-- One-dimensional approximating subspace `X_n = span {1} ⊂ PhaseSpace nonVacDomain c`. -/
def witnessSubspace (c : PhaseChoice) : Submodule ℝ (PhaseSpace nonVacDomain c) :=
  Submodule.span ℝ {witnessUnitVec c}

/-- Nontrivial continuous linear idempotent projector onto `witnessSubspace c`:
point evaluation at `0 ∈ D` for `C(D)` and orthogonal projection onto constants for `L²(D)`. -/
def witnessProj (c : PhaseChoice) :
    PhaseSpace nonVacDomain c →L[ℝ] PhaseSpace nonVacDomain c :=
  match c with
  | .cont =>
      let eval0 : C(nonVacDomain, ℝ) →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun u ↦ u ⟨0, Metric.mem_closedBall_self zero_le_one⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          1 fun u ↦ by
            change ‖u ⟨0, Metric.mem_closedBall_self zero_le_one⟩‖ ≤ 1 * ‖u‖
            rw [one_mul]
            exact u.norm_coe_le_norm ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      eval0.smulRight (witnessUnitVec .cont)
  | .l2 =>
      let volInv : ℝ := ((domainMeasure nonVacDomain).real Set.univ)⁻¹
      (volInv • innerSL ℝ (witnessUnitVec .l2)).smulRight (witnessUnitVec .l2)

private theorem inner_witnessUnitVec_self :
    ⟪witnessUnitVec .l2, witnessUnitVec .l2⟫ = (domainMeasure nonVacDomain).real Set.univ := by
  rw [L2.inner_def]
  have hcoe := (memLp_const (1 : ℝ) (p := (2 : ℝ≥0∞))
    (μ := domainMeasure nonVacDomain)).coeFn_toLp
  have hint : (fun x : nonVacDomain ↦
      inner ℝ ((witnessUnitVec .l2 : nonVacDomain → ℝ) x)
        ((witnessUnitVec .l2 : nonVacDomain → ℝ) x)) =ᵐ[domainMeasure nonVacDomain]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hcoe] with x hx
    rw [show (witnessUnitVec .l2 : nonVacDomain → ℝ) x = 1 from hx]
    simp
  rw [integral_congr_ae hint, integral_const, smul_eq_mul, mul_one]

theorem witnessProj_mem (c : PhaseChoice) (x : PhaseSpace nonVacDomain c) :
    witnessProj c x ∈ witnessSubspace c := by
  cases c with
  | cont => exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  | l2 => exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem witnessProj_unitVec (c : PhaseChoice) :
    witnessProj c (witnessUnitVec c) = witnessUnitVec c := by
  cases c with
  | cont =>
      ext x
      simp [witnessProj, witnessUnitVec]
  | l2 =>
      have hvol_pos := domainMeasure_nonVacDomain_pos
      change (((domainMeasure nonVacDomain).real Set.univ)⁻¹ *
        ⟪witnessUnitVec .l2, witnessUnitVec .l2⟫) • witnessUnitVec .l2 = witnessUnitVec .l2
      rw [inner_witnessUnitVec_self, inv_mul_cancel₀ hvol_pos.ne', one_smul]

theorem witnessProj_idem (c : PhaseChoice) :
    (witnessProj c).comp (witnessProj c) = witnessProj c := by
  cases c with
  | cont =>
      ext u x
      simp [witnessProj, witnessUnitVec]
  | l2 =>
      have hvol_pos := domainMeasure_nonVacDomain_pos
      ext u : 1
      change witnessProj .l2 (witnessProj .l2 u) = witnessProj .l2 u
      have hdef : ∀ v, witnessProj .l2 v =
          (((domainMeasure nonVacDomain).real Set.univ)⁻¹ *
            ⟪witnessUnitVec .l2, v⟫) • witnessUnitVec .l2 := fun _ ↦ rfl
      rw [hdef (witnessProj .l2 u), hdef u, inner_smul_right, inner_witnessUnitVec_self]
      congr 1
      field_simp [hvol_pos.ne']

theorem witnessProj_ne_zero (c : PhaseChoice) : witnessProj c ≠ 0 := by
  intro h
  have h1 := congrArg (fun T ↦ T (witnessUnitVec c)) h
  rw [witnessProj_unitVec, zero_apply] at h1
  exact witnessUnitVec_ne_zero c h1

private theorem domainMeasure_ball_pos_of_subset {x₀ : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball x₀ r ⊆ nonVacDomain) :
    0 < domainMeasure nonVacDomain {x : nonVacDomain | (x : EuclideanSpace ℝ (Fin 1)) ∈
      Metric.ball x₀ r} := by
  have hvol_pos : 0 < volume (Metric.ball x₀ r) := Metric.measure_ball_pos volume x₀ hr
  have hhemb : MeasurableEmbedding (Subtype.val : nonVacDomain → EuclideanSpace ℝ (Fin 1)) :=
    MeasurableEmbedding.subtype_coe (isCompact_of_compactSpace nonVacDomain).isClosed.measurableSet
  change 0 < (volume : Measure (EuclideanSpace ℝ (Fin 1))).comap Subtype.val _
  rw [hhemb.comap_apply]
  refine lt_of_lt_of_le hvol_pos (measure_mono ?_)
  intro y hy
  exact ⟨⟨y, hsub hy⟩, hy, rfl⟩

theorem witnessProj_ne_id (c : PhaseChoice) :
    witnessProj c ≠ ContinuousLinearMap.id ℝ (PhaseSpace nonVacDomain c) := by
  intro h
  cases c with
  | cont =>
      let e1 : nonVacDomain := ⟨EuclideanSpace.single 0 1, by
        rw [nonVacDomain, Metric.mem_closedBall, dist_zero_right]
        simp⟩
      let coord0 : C(nonVacDomain, ℝ) :=
        ⟨fun x ↦ (x : EuclideanSpace ℝ (Fin 1)) 0,
          (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val⟩
      have h1 := DFunLike.congr_fun (congrArg (fun T ↦ T coord0) h) e1
      have hL : witnessProj .cont coord0 e1 = 0 := by
        change (0 : EuclideanSpace ℝ (Fin 1)) 0 * 1 = 0
        simp
      have hR : ContinuousLinearMap.id ℝ (PhaseSpace nonVacDomain .cont) coord0 e1 = 1 := by
        change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
        simp [EuclideanSpace.single]
      rw [hL, hR] at h1
      exact zero_ne_one h1
  | l2 =>
      let coordFun : nonVacDomain → ℝ := fun x ↦ (x : EuclideanSpace ℝ (Fin 1)) 0
      have hcont : Continuous coordFun :=
        (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val
      have hmem : MemLp coordFun 2 (domainMeasure nonVacDomain) :=
        MemLp.of_bound hcont.aestronglyMeasurable 1 (.of_forall fun x ↦ by
          have hx : (x : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall 0 1 := x.2
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          simpa [coordFun, EuclideanSpace.norm_eq, Fin.sum_univ_one] using hx)
      let z : Lp ℝ 2 (domainMeasure nonVacDomain) := hmem.toLp coordFun
      have hz_eq : witnessProj .l2 z = z := by
        simpa using congrArg (fun T ↦ T z) h
      let a : ℝ := ((domainMeasure nonVacDomain).real Set.univ)⁻¹ * ⟪witnessUnitVec .l2, z⟫
      have ha : coordFun =ᵐ[domainMeasure nonVacDomain] fun _ ↦ a := by
        have hsm := Lp.coeFn_smul a (witnessUnitVec .l2)
        have h1 := (memLp_const (1 : ℝ) (p := (2 : ℝ≥0∞))
          (μ := domainMeasure nonVacDomain)).coeFn_toLp
        have hz_ae : (z : nonVacDomain → ℝ) =ᵐ[domainMeasure nonVacDomain] fun _ ↦ a := by
          rw [← hz_eq]
          filter_upwards [hsm, h1] with x hx h1x
          change (a • witnessUnitVec .l2 : Lp ℝ 2 (domainMeasure nonVacDomain)) x = a
          rw [hx, Pi.smul_apply, smul_eq_mul,
            show (witnessUnitVec .l2 : nonVacDomain → ℝ) x = 1 from h1x, mul_one]
        exact hmem.coeFn_toLp.symm.trans hz_ae
      let pPos : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
      let pNeg : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-(1 / 2))
      have hball_sub : ∀ (s : ℝ), |s| ≤ 1 / 2 →
          Metric.ball (EuclideanSpace.single (0 : Fin 1) s) (1 / 4) ⊆ nonVacDomain := by
        intro s hs y hy
        rw [Metric.mem_ball, dist_eq_norm] at hy
        rw [nonVacDomain, Metric.mem_closedBall, dist_zero_right]
        have hns : ‖EuclideanSpace.single (0 : Fin 1) s‖ = |s| := by simp
        calc ‖y‖ = ‖(y - EuclideanSpace.single 0 s) + EuclideanSpace.single 0 s‖ := by abel_nf
          _ ≤ ‖y - EuclideanSpace.single 0 s‖ + ‖EuclideanSpace.single 0 s‖ := norm_add_le _ _
          _ ≤ 1 / 4 + 1 / 2 := by rw [hns]; linarith
          _ ≤ 1 := by norm_num
      have hpos_meas : 0 < domainMeasure nonVacDomain
          {x : nonVacDomain | (x : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball pPos (1 / 4)} :=
        domainMeasure_ball_pos_of_subset (by norm_num) (hball_sub (1 / 2) (by norm_num))
      have hneg_meas : 0 < domainMeasure nonVacDomain
          {x : nonVacDomain | (x : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball pNeg (1 / 4)} :=
        domainMeasure_ball_pos_of_subset (by norm_num) (hball_sub (-(1 / 2)) (by norm_num))
      have ha_pos : 1 / 4 < a := by
        have hnot_sub : ¬ ({x : nonVacDomain | (x : EuclideanSpace ℝ (Fin 1)) ∈
            Metric.ball pPos (1 / 4)} ⊆ {x : nonVacDomain | coordFun x ≠ a}) := by
          intro hsub
          have hle := measure_mono (μ := domainMeasure nonVacDomain) hsub
          have h0 : domainMeasure nonVacDomain {x : nonVacDomain | coordFun x ≠ a} = 0 := ha
          rw [h0] at hle
          exact not_le_of_gt hpos_meas hle
        obtain ⟨x, hxB, hxa⟩ := Set.not_subset.mp hnot_sub
        have heq : coordFun x = a := by simpa using hxa
        rw [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq,
          Fin.sum_univ_one] at hxB
        have hdiff : |(x : EuclideanSpace ℝ (Fin 1)) 0 - 1 / 2| < 1 / 4 := by
          simpa [pPos, EuclideanSpace.single, Real.sqrt_sq_eq_abs] using hxB
        rw [abs_lt] at hdiff
        linarith [heq]
      have ha_neg : a < -(1 / 4) := by
        have hnot_sub : ¬ ({x : nonVacDomain | (x : EuclideanSpace ℝ (Fin 1)) ∈
            Metric.ball pNeg (1 / 4)} ⊆ {x : nonVacDomain | coordFun x ≠ a}) := by
          intro hsub
          have hle := measure_mono (μ := domainMeasure nonVacDomain) hsub
          have h0 : domainMeasure nonVacDomain {x : nonVacDomain | coordFun x ≠ a} = 0 := ha
          rw [h0] at hle
          exact not_le_of_gt hneg_meas hle
        obtain ⟨x, hxB, hxa⟩ := Set.not_subset.mp hnot_sub
        have heq : coordFun x = a := by simpa using hxa
        rw [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq,
          Fin.sum_univ_one] at hxB
        have hdiff : |(x : EuclideanSpace ℝ (Fin 1)) 0 - (-(1 / 2))| < 1 / 4 := by
          simpa [pNeg, EuclideanSpace.single, Real.sqrt_sq_eq_abs] using hxB
        rw [abs_lt] at hdiff
        linarith [heq]
      linarith

/-- Strongly convergent sequence of spatial projectors starting at `witnessProj c`. -/
def witnessProjSeq (c : PhaseChoice) : ℕ → PhaseSpace nonVacDomain c →L[ℝ] PhaseSpace nonVacDomain c
  | 0 => witnessProj c
  | _ + 1 => ContinuousLinearMap.id ℝ (PhaseSpace nonVacDomain c)

/-- Approximating subspaces for `witnessProjSeq c`. -/
def witnessSubspaceSeq (c : PhaseChoice) : ℕ → Submodule ℝ (PhaseSpace nonVacDomain c)
  | 0 => witnessSubspace c
  | _ + 1 => ⊤

/-! ### Section 3: Joint Non-Vacuity of Main Theorems -/

private theorem iIndepFun_fin1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Fin 1 → Ω → ℝ) : ProbabilityTheory.iIndepFun f μ := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s _
  rcases Finset.eq_empty_or_nonempty S with rfl | hne
  · simp
  · have hS : S = {0} := by
      ext i
      simp only [Finset.mem_singleton, Fin.eq_zero i, iff_true]
      obtain ⟨j, hj⟩ := hne
      rwa [Fin.eq_zero j] at hj
    subst hS
    simp

private theorem isFinDimNoise_coin {B : Type*} [NormedAddCommGroup B]
    (p : ℝ≥0∞) (h : ℝ → B) (hcont : Continuous h) :
    IsFinDimNoise coinMeasure p 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      (fun b ↦ h (coinCoord b)) := by
  rw [isFinDimNoise_iff]
  have hsm : StronglyMeasurable (fun b ↦ h (coinCoord b)) :=
    hcont.comp_stronglyMeasurable (measurable_of_finite coinCoord).stronglyMeasurable
  refine ⟨fun _ b ↦ coinCoord_mem_Icc b, iIndepFun_fin1 coinMeasure _,
    fun _ ↦ measurable_of_finite _, ?_, fun y ↦ h (y 0),
    (hcont.comp (continuous_apply 0)).stronglyMeasurable, rfl⟩
  exact MemLp.of_bound hsm.aestronglyMeasurable (max ‖h 2‖ ‖h 1‖)
    (.of_forall fun b ↦ by cases b <;> simp [coinCoord])

private theorem isFinDimNoiseF_witnessFiring (p : ℝ≥0∞) :
    IsFinDimNoiseF coinMeasure p 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      witnessFiring := by
  rw [isFinDimNoiseF_iff]
  have hcont_f : Continuous (fun r : ℝ ↦ r • arctanFiring) := continuous_id.smul continuous_const
  have hmeas : Measurable (fun y : Fin 1 → ℝ ↦ y 0 • arctanFiring) :=
    (hcont_f.comp (continuous_apply 0)).measurable
  have hsm : StronglyMeasurable witnessFiring :=
    hcont_f.comp_stronglyMeasurable (measurable_of_finite coinCoord).stronglyMeasurable
  have hsm_bcf : StronglyMeasurable (fun b ↦ (witnessFiring b).toBCF) :=
    BoundedContDiffOne.toBCFCLM.continuous.comp_stronglyMeasurable hsm
  refine ⟨fun _ b ↦ coinCoord_mem_Icc b, iIndepFun_fin1 coinMeasure _,
    fun _ ↦ measurable_of_finite _, hsm.aestronglyMeasurable, ?_,
    fun y ↦ y 0 • arctanFiring, hmeas, rfl⟩
  exact MemLp.of_bound hsm_bcf.aestronglyMeasurable (2 * ‖arctanFiring.toBCF‖)
    (.of_forall fun b ↦ by
      cases b
      · change ‖(1 : ℝ) • arctanFiring.toBCF‖ ≤ 2 * ‖arctanFiring.toBCF‖
        rw [one_smul]; linarith [norm_nonneg arctanFiring.toBCF]
      · change ‖(2 : ℝ) • arctanFiring.toBCF‖ ≤ 2 * ‖arctanFiring.toBCF‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)])

/-- Joint non-vacuity of the unprojected well-posedness, `L^p`-regularity, finite-dimensional noise
reduction, and `L^p_ρ`-regularity theorems (`thm:existenceRealisationLNF`, `thm:LpRegularity`,
`lem:finDimNoise`, `cor:uLRho`) on `D = closedBall 0 1 ⊆ ℝ¹`, `J = [0, 1]`, for both phase spaces
`X ∈ {C(D), L²(D)}` and both linear and nonlinear models. -/
theorem nonvac_wellPosedness_and_regularity (c : PhaseChoice) :
    (∃ u : EventOmega .linear Bool Bool Bool Bool → ContDiffOneIcc 1 zero_lt_one
        (PhaseSpace nonVacDomain c),
      IsNRNFSolution zero_lt_one .linear c coinMeasure coinMeasure coinMeasure coinMeasure
        (witnessKernel c) witnessFiring (witnessForcing c) (witnessInit c) u ∧
      MemLp u 2 (eventMeasure .linear coinMeasure coinMeasure coinMeasure coinMeasure)) ∧
    (∃ u : EventOmega .nonlinear Bool Bool Bool Bool → ContDiffOneIcc 1 zero_lt_one
        (PhaseSpace nonVacDomain c),
      IsNRNFSolution zero_lt_one .nonlinear c coinMeasure coinMeasure coinMeasure coinMeasure
        (witnessKernel c) witnessFiring (witnessForcing c) (witnessInit c) u ∧
      MemLp u 2 (eventMeasure .nonlinear coinMeasure coinMeasure coinMeasure coinMeasure)) ∧
    (∃ utilde : (Fin (jointDim .linear 1 1 1 1) → ℝ) → ContDiffOneIcc 1 zero_lt_one
        (PhaseSpace nonVacDomain c),
      MemLp utilde 2 (jointNoiseMeasure .linear coinMeasure coinMeasure coinMeasure coinMeasure
        (fun _ ↦ coinCoord) (fun _ ↦ coinCoord) (fun _ ↦ coinCoord) (fun _ ↦ coinCoord))) ∧
    (∃ utilde : (Fin (jointDim .nonlinear 1 1 1 1) → ℝ) → ContDiffOneIcc 1 zero_lt_one
        (PhaseSpace nonVacDomain c),
      MemLp utilde 2 (jointNoiseMeasure .nonlinear coinMeasure coinMeasure coinMeasure coinMeasure
        (fun _ ↦ coinCoord) (fun _ ↦ coinCoord) (fun _ ↦ coinCoord) (fun _ ↦ coinCoord))) := by
  have hw_top : IsFinDimNoise coinMeasure ∞ 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      (witnessKernel c) := by
    cases c
    · exact isFinDimNoise_coin ∞ (fun r ↦ r • kernelContOfContinuousCLM
        (ContinuousMap.const (nonVacDomain × nonVacDomain) 1))
        (continuous_id.smul continuous_const)
    · exact isFinDimNoise_coin ∞ (fun r ↦ r • kernelL2OfLinftyCLM
        ((memLp_const (1 : ℝ) (p := ∞)
          (μ := (domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain))).toLp (fun _ ↦ 1)))
        (continuous_id.smul continuous_const)
  have hw_two : IsFinDimNoise coinMeasure 2 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      (witnessKernel c) := by
    cases c
    · exact isFinDimNoise_coin 2 (fun r ↦ r • kernelContOfContinuousCLM
        (ContinuousMap.const (nonVacDomain × nonVacDomain) 1))
        (continuous_id.smul continuous_const)
    · exact isFinDimNoise_coin 2 (fun r ↦ r • kernelL2OfLinftyCLM
        ((memLp_const (1 : ℝ) (p := ∞)
          (μ := (domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain))).toLp (fun _ ↦ 1)))
        (continuous_id.smul continuous_const)
  have hf_two : IsFinDimNoiseF coinMeasure 2 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      witnessFiring := isFinDimNoiseF_witnessFiring 2
  have hg_two : IsFinDimNoise coinMeasure 2 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      (witnessForcing c) := by
    let g0 : C(Set.Icc (0 : ℝ) 1, PhaseSpace nonVacDomain c) :=
      ⟨fun t ↦ (1 + (t : ℝ)) • witnessUnitVec c,
        (continuous_const.add continuous_subtype_val).smul continuous_const⟩
    have hg_eq : witnessForcing c = fun b ↦ coinCoord b • g0 := by
      funext b; ext t; simp [witnessForcing, g0, mul_smul]
    rw [hg_eq]
    exact isFinDimNoise_coin 2 (fun r ↦ r • g0) (continuous_id.smul continuous_const)
  have hv_two : IsFinDimNoise coinMeasure 2 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      (witnessInit c) :=
    isFinDimNoise_coin 2 (fun r ↦ r • witnessUnitVec c) (continuous_id.smul continuous_const)
  obtain ⟨u_lin, hu_lin, _⟩ := exists_unique_nrnfSolution (f := witnessFiring) zero_lt_one .linear c
    coinMeasure coinMeasure coinMeasure coinMeasure hw_top.aestronglyMeasurable
    (fun h ↦ by cases h) hg_two.aestronglyMeasurable hv_two.aestronglyMeasurable
  have hlin_lp := lpRegularity_linear zero_lt_one c coinMeasure coinMeasure coinMeasure coinMeasure
    witnessFiring (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (by norm_num) hw_top.memLp hg_two.memLp
    hv_two.memLp
  obtain ⟨u_nonlin, hu_nonlin, _⟩ := exists_unique_nrnfSolution zero_lt_one .nonlinear c coinMeasure
    coinMeasure coinMeasure coinMeasure hw_two.aestronglyMeasurable
    (fun _ ↦ hf_two.isStrongRandomVariable) hg_two.aestronglyMeasurable hv_two.aestronglyMeasurable
  have hnonlin_lp := lpRegularity_nonlinear zero_lt_one c coinMeasure coinMeasure coinMeasure
    coinMeasure (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (by norm_num) hw_two.memLp
    hf_two.isStrongRandomVariable hf_two.memLp_toBCF hg_two.memLp hv_two.memLp
  obtain ⟨_, _, _, utilde_lin', _, hmem_lin', _, _⟩ :=
    cor_uLRho_linear zero_lt_one c coinMeasure coinMeasure coinMeasure coinMeasure
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (by norm_num)
      (ftilde := fun y : Fin 1 → ℝ ↦ y 0 • arctanFiring)
      (yf := fun _ ↦ coinCoord) hw_top.mem_domain hw_top.iIndepFun hw_top.measurable_coord
      hw_top.memLp hw_top.exists_factorization.choose_spec.1
      hw_top.exists_factorization.choose_spec.2 hg_two.mem_domain hg_two.iIndepFun
      hg_two.measurable_coord hg_two.memLp hg_two.exists_factorization.choose_spec.1
      hg_two.exists_factorization.choose_spec.2 hv_two.mem_domain hv_two.iIndepFun
      hv_two.measurable_coord hv_two.memLp hv_two.exists_factorization.choose_spec.1
      hv_two.exists_factorization.choose_spec.2
  obtain ⟨_, _, _, _, utilde_nonlin', _, hmem_nonlin', _, _⟩ :=
    cor_uLRho_nonlinear zero_lt_one c coinMeasure coinMeasure coinMeasure coinMeasure
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (by norm_num) hw_two.mem_domain hw_two.iIndepFun
      hw_two.measurable_coord hw_two.memLp hw_two.exists_factorization.choose_spec.1
      hw_two.exists_factorization.choose_spec.2 hf_two.mem_domain hf_two.iIndepFun
      hf_two.measurable_coord hf_two.isStrongRandomVariable hf_two.memLp_toBCF
      hf_two.exists_factorization.choose_spec.1 hf_two.exists_factorization.choose_spec.2
      hg_two.mem_domain hg_two.iIndepFun hg_two.measurable_coord hg_two.memLp
      hg_two.exists_factorization.choose_spec.1 hg_two.exists_factorization.choose_spec.2
      hv_two.mem_domain hv_two.iIndepFun hv_two.measurable_coord hv_two.memLp
      hv_two.exists_factorization.choose_spec.1 hv_two.exists_factorization.choose_spec.2
  exact ⟨⟨u_lin, hu_lin, hlin_lp.1.ae_eq (nrnfSol_ae_unique zero_lt_one .linear c coinMeasure
      coinMeasure coinMeasure coinMeasure hu_lin).symm⟩,
    ⟨u_nonlin, hu_nonlin, hnonlin_lp.1.ae_eq (nrnfSol_ae_unique zero_lt_one .nonlinear c
      coinMeasure coinMeasure coinMeasure coinMeasure hu_nonlin).symm⟩,
    ⟨utilde_lin', hmem_lin'⟩, ⟨utilde_nonlin', hmem_nonlin'⟩⟩

/-- Joint non-vacuity of the spatially-projected well-posedness, uniform bounds, `L^p`-regularity,
finite-dimensional noise reduction, and `L^p_ρ`-regularity theorems (`thm:existenceNF_Pn`,
`thm:LpRegularity_Pn`, `lem:finDimNoise_Pn`, `cor:uLRho_Pn`) on `D = closedBall 0 1 ⊆ ℝ¹`,
`J = [0, 1]`, with the nontrivial projector `witnessProj c` across both phase spaces and modes. -/
theorem nonvac_spatialProjection_and_regularity (c : PhaseChoice) :
    (∃ u : EventOmega .linear Bool Bool Bool Bool → ContDiffOneIcc 1 zero_lt_one
        (PhaseSpace nonVacDomain c),
      IsNRNFProjSolution zero_lt_one .linear c coinMeasure coinMeasure coinMeasure coinMeasure
        (witnessProj c) (witnessKernel c) witnessFiring (witnessForcing c) (witnessInit c) u ∧
      MemLp u 2 (eventMeasure .linear coinMeasure coinMeasure coinMeasure coinMeasure)) ∧
    (∃ u : EventOmega .nonlinear Bool Bool Bool Bool → ContDiffOneIcc 1 zero_lt_one
        (PhaseSpace nonVacDomain c),
      IsNRNFProjSolution zero_lt_one .nonlinear c coinMeasure coinMeasure coinMeasure coinMeasure
        (witnessProj c) (witnessKernel c) witnessFiring (witnessForcing c) (witnessInit c) u ∧
      MemLp u 2 (eventMeasure .nonlinear coinMeasure coinMeasure coinMeasure coinMeasure)) ∧
    (∃ u : ℕ → EventOmega .nonlinear Bool Bool Bool Bool → ContDiffOneIcc 1 zero_lt_one
        (PhaseSpace nonVacDomain c),
      ∀ n, IsNRNFProjSolution zero_lt_one .nonlinear c coinMeasure coinMeasure coinMeasure
        coinMeasure (witnessProjSeq c n) (witnessKernel c) witnessFiring (witnessForcing c)
        (witnessInit c) (u n)) ∧
    (∃ utilde : (Fin (jointDim .nonlinear 1 1 1 1) → ℝ) → ContDiffOneIcc 1 zero_lt_one
        (PhaseSpace nonVacDomain c),
      MemLp (fun y ↦ projC1Sub zero_lt_one (witnessSubspace c) (witnessProj c)
        (witnessProj_mem c) (utilde y)) 2
        (jointNoiseMeasure .nonlinear coinMeasure coinMeasure coinMeasure coinMeasure
          (fun _ ↦ coinCoord) (fun _ ↦ coinCoord) (fun _ ↦ coinCoord) (fun _ ↦ coinCoord))) := by
  have hw_top : IsFinDimNoise coinMeasure ∞ 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      (witnessKernel c) := by
    cases c
    · exact isFinDimNoise_coin ∞ (fun r ↦ r • kernelContOfContinuousCLM
        (ContinuousMap.const (nonVacDomain × nonVacDomain) 1))
        (continuous_id.smul continuous_const)
    · exact isFinDimNoise_coin ∞ (fun r ↦ r • kernelL2OfLinftyCLM
        ((memLp_const (1 : ℝ) (p := ∞)
          (μ := (domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain))).toLp (fun _ ↦ 1)))
        (continuous_id.smul continuous_const)
  have hw_two : IsFinDimNoise coinMeasure 2 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      (witnessKernel c) := by
    cases c
    · exact isFinDimNoise_coin 2 (fun r ↦ r • kernelContOfContinuousCLM
        (ContinuousMap.const (nonVacDomain × nonVacDomain) 1))
        (continuous_id.smul continuous_const)
    · exact isFinDimNoise_coin 2 (fun r ↦ r • kernelL2OfLinftyCLM
        ((memLp_const (1 : ℝ) (p := ∞)
          (μ := (domainMeasure nonVacDomain).prod (domainMeasure nonVacDomain))).toLp (fun _ ↦ 1)))
        (continuous_id.smul continuous_const)
  have hf_two : IsFinDimNoiseF coinMeasure 2 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      witnessFiring := isFinDimNoiseF_witnessFiring 2
  have hg_two : IsFinDimNoise coinMeasure 2 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      (witnessForcing c) := by
    let g0 : C(Set.Icc (0 : ℝ) 1, PhaseSpace nonVacDomain c) :=
      ⟨fun t ↦ (1 + (t : ℝ)) • witnessUnitVec c,
        (continuous_const.add continuous_subtype_val).smul continuous_const⟩
    have hg_eq : witnessForcing c = fun b ↦ coinCoord b • g0 := by
      funext b; ext t; simp [witnessForcing, g0, mul_smul]
    rw [hg_eq]
    exact isFinDimNoise_coin 2 (fun r ↦ r • g0) (continuous_id.smul continuous_const)
  have hv_two : IsFinDimNoise coinMeasure 2 1 (fun _ ↦ Set.Icc (1 : ℝ) 2) (fun _ ↦ coinCoord)
      (witnessInit c) :=
    isFinDimNoise_coin 2 (fun r ↦ r • witnessUnitVec c) (continuous_id.smul continuous_const)
  obtain ⟨u_lin, hu_lin, _⟩ := exists_unique_nrnfProjSolution (f := witnessFiring) zero_lt_one
    .linear c coinMeasure coinMeasure coinMeasure coinMeasure (witnessSubspace c)
    (witnessProj_mem c) (witnessProj_idem c) hw_top.aestronglyMeasurable (fun h ↦ by cases h)
    hg_two.aestronglyMeasurable hv_two.aestronglyMeasurable
  have hlin_lp := lpRegularity_proj_linear zero_lt_one c coinMeasure coinMeasure coinMeasure
    coinMeasure (witnessSubspace c) (witnessProj_mem c) (witnessProj_idem c) witnessFiring
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (by norm_num) hw_top.memLp hg_two.memLp hv_two.memLp
  obtain ⟨u_nonlin, hu_nonlin, _⟩ := exists_unique_nrnfProjSolution zero_lt_one .nonlinear c
    coinMeasure coinMeasure coinMeasure coinMeasure (witnessSubspace c) (witnessProj_mem c)
    (witnessProj_idem c) hw_two.aestronglyMeasurable (fun _ ↦ hf_two.isStrongRandomVariable)
    hg_two.aestronglyMeasurable hv_two.aestronglyMeasurable
  have hnonlin_lp := lpRegularity_proj_nonlinear zero_lt_one c coinMeasure coinMeasure coinMeasure
    coinMeasure (witnessSubspace c) (witnessProj_mem c) (witnessProj_idem c)
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (by norm_num) hw_two.memLp hf_two.isStrongRandomVariable
    hf_two.memLp_toBCF hg_two.memLp hv_two.memLp
  obtain ⟨u_seq, _, _, _, hu_seq, _⟩ := exists_uniform_bounds_nrnfProjSolution zero_lt_one
    .nonlinear c coinMeasure coinMeasure coinMeasure coinMeasure (witnessSubspaceSeq c)
    (witnessProjSeq c)
    (fun n x ↦ by cases n with | zero => exact witnessProj_mem c x | succ _ => trivial)
    (fun n ↦ by cases n with | zero => exact witnessProj_idem c | succ _ => rfl)
    (fun z ↦ tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
      cases n with | zero => omega | succ _ => rfl)
    hw_two.aestronglyMeasurable (fun _ ↦ hf_two.isStrongRandomVariable)
    hg_two.aestronglyMeasurable hv_two.aestronglyMeasurable
  obtain ⟨_, _, _, _, utilde_proj, _, _, _, _, hmem_sub, _, _⟩ :=
    cor_uLRho_proj_nonlinear zero_lt_one c coinMeasure coinMeasure coinMeasure coinMeasure
      (witnessSubspace c) (witnessProj_mem c) (witnessProj_idem c)
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (by norm_num) hw_two.mem_domain hw_two.iIndepFun
      hw_two.measurable_coord hw_two.memLp hw_two.exists_factorization.choose_spec.1
      hw_two.exists_factorization.choose_spec.2 hf_two.mem_domain hf_two.iIndepFun
      hf_two.measurable_coord hf_two.isStrongRandomVariable hf_two.memLp_toBCF
      hf_two.exists_factorization.choose_spec.1 hf_two.exists_factorization.choose_spec.2
      hg_two.mem_domain hg_two.iIndepFun hg_two.measurable_coord hg_two.memLp
      hg_two.exists_factorization.choose_spec.1 hg_two.exists_factorization.choose_spec.2
      hv_two.mem_domain hv_two.iIndepFun hv_two.measurable_coord hv_two.memLp
      hv_two.exists_factorization.choose_spec.1 hv_two.exists_factorization.choose_spec.2
  exact ⟨⟨u_lin, hu_lin, hlin_lp.1.ae_eq (nrnfProjSol_ae_unique zero_lt_one .linear c coinMeasure
      coinMeasure coinMeasure coinMeasure (witnessProj c) hu_lin).symm⟩,
    ⟨u_nonlin, hu_nonlin, hnonlin_lp.1.ae_eq (nrnfProjSol_ae_unique zero_lt_one .nonlinear c
      coinMeasure coinMeasure coinMeasure coinMeasure (witnessProj c) hu_nonlin).symm⟩,
    ⟨u_seq, fun n ↦ (hu_seq n).1⟩, ⟨utilde_proj, hmem_sub⟩⟩

end ConcreteObjects

end Papers.arxiv_2505_16343
