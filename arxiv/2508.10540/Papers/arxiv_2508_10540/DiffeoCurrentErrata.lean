module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10540.CanonicalCurrents
public import Papers.arxiv_2508_10540.CurrentJetExpansion
public import Papers.arxiv_2508_10540.DiffeoCanonicalCurrents
public import Papers.arxiv_2508_10540.GaugeMetricCouplings
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Papers.arxiv_2508_10540.ScalarDensityInvariance
import Papers.arxiv_2508_10540.ScalarDensityJet
import Papers.arxiv_2508_10540.TensorFieldCurrents
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Section 5 (Errata): Counterexample to Eq. `\eqref{labo2}` (`main.tex:294`)

Exhibits a smooth, off-shell diffeomorphism-invariant `2D` curved-metric plus vector-field theory
(`D = 2`, `N_m = 2`, `m = 1`, `n = 1`) refuting both discrepancies in printed Eq. `\eqref{labo2}`
(`main.tex:294`) of Nuno Barros e Sá, *"Improper currents in theories with local invariance"*
(`arXiv:2508.10540v1`), under standard Lean axioms:

* `erratum_eq294_counterexample`: uses the scalar density `L_m = (1/2) √|det g| (div_g V)^2`
  smoothly extended globally via `ContDiffBump (4 : ℝ)` (`1 ≤ posDet t` everywhere, `posDet t = t`
  on `[3, 5]`), along `g_0(y)(u, v) = (2 + (1/4) sin(y_0)) u_0 v_0 + (1/4) sin(y_0) (u_0 v_1 +
  u_1 v_0) + 2 u_1 v_1` (`det g_0 ∈ [55/16, 9/2] ⊂ (3, 5)`) and `V^0(y) = y_0 + 1, V^1(y) = 0`.
  Diffeomorphism invariance `δL_m + ∂_ρ(L_m ξ^ρ) = 0` (`K = 0`) holds identically off-shell for
  every smooth symmetric metric with `det ∈ (3, 5)` and every smooth `V, ξ`. At `x = 0`:
  - `(ν₁, μ₁) = (0, 0)` has metric Christoffel contribution `+17/128` vs printed `-17/128`
    (refuting the missing overall minus sign even if the repeated Christoffel index is fixed);
  - `(ν₁, μ₁) = (0, 1)` has `j_0^1(0) = 0` whereas the printed repeated `Γ_{ν₁ ν₂ ν₃} +
    Γ_{ν₁ ν₂ ν₃}` term yields `∓17/64 ≠ 0` (isolating the repeated-index typo).

Source discrepancies: `erratum_eq294_counterexample` is a compiling counterexample to
`\eqref{labo2}`
(`main.tex:294`).
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open Topology Filter
open scoped ContDiff

private noncomputable def witnessBil00 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0)

private noncomputable def witnessBil01 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1)

private noncomputable def witnessBil10 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0)

private noncomputable def witnessBil11 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1)

private noncomputable def curvedWitnessG (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (2 + (1 / 4 : ℝ) * Real.sin (z 0)) • witnessBil00 +
    ((1 / 4 : ℝ) * Real.sin (z 0)) • (witnessBil01 + witnessBil10) +
    (2 : ℝ) • witnessBil11

private theorem curvedWitnessG_apply (z u v : EuclideanSpace ℝ (Fin 2)) :
    curvedWitnessG z u v =
      (2 + (1 / 4 : ℝ) * Real.sin (z 0)) * (u 0 * v 0) +
        (1 / 4 : ℝ) * Real.sin (z 0) * (u 0 * v 1 + u 1 * v 0) + 2 * (u 1 * v 1) := by
  simp only [curvedWitnessG, witnessBil00, witnessBil01, witnessBil10, witnessBil11,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul]

private theorem contDiff_top_curvedWitnessG : ContDiff ℝ ∞ curvedWitnessG := by
  let q0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hsin : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (z 0)) := by
    have hq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (z 0)) = Real.sin ∘ q0 :=
      funext fun z ↦ by simp [q0]
    rw [hq]
    exact Real.contDiff_sin.comp q0.contDiff
  have hc1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      2 + (1 / 4 : ℝ) * Real.sin (z 0)) :=
    contDiff_const.add (contDiff_const.mul hsin)
  have hc2 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * Real.sin (z 0)) :=
    contDiff_const.mul hsin
  exact ((hc1.smul contDiff_const).add (hc2.smul contDiff_const)).add contDiff_const

private theorem isSymm_curvedWitnessG (z : EuclideanSpace ℝ (Fin 2)) :
    (curvedWitnessG z).toBilinForm.IsSymm :=
  ContinuousLinearMap.isSymm_toBilinForm_iff.mpr fun u v ↦ by
    simp only [curvedWitnessG_apply]; ring

private theorem nondegenerate_curvedWitnessG (z : EuclideanSpace ℝ (Fin 2)) :
    (curvedWitnessG z).toBilinForm.Nondegenerate :=
  ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm.mp <|
    ContinuousLinearMap.isInvertible_of_pos fun v hv ↦ by
      rw [curvedWitnessG_apply]
      have hv01 : 0 < v 0 ^ 2 + v 1 ^ 2 := by
        by_contra h
        have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        exact hv (by ext i; fin_cases i <;> [exact h0; exact h1])
      have hsin1 := Real.neg_one_le_sin (z 0)
      have hsin2 := Real.sin_le_one (z 0)
      have hpos1 : 0 ≤ (1 + Real.sin (z 0)) * v 0 ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg (v 0))
      have hpos2 : 0 ≤ (1 - Real.sin (z 0) ^ 2) * v 1 ^ 2 :=
        mul_nonneg (by nlinarith) (sq_nonneg (v 1))
      have hpos3 : 0 ≤ (v 0 + Real.sin (z 0) * v 1) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private theorem metricComp_curvedWitnessG (α β : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    metricComp curvedWitnessG α β z =
      if α = 0 ∧ β = 0 then 2 + (1 / 4 : ℝ) * Real.sin (z 0)
      else if α = 1 ∧ β = 1 then 2
      else (1 / 4 : ℝ) * Real.sin (z 0) := by
  rw [metricComp_apply, curvedWitnessG_apply]
  rcases fin2_eq α with rfl | rfl <;> rcases fin2_eq β with rfl | rfl <;> simp

private theorem det_curvedWitnessG_bounds (z : EuclideanSpace ℝ (Fin 2)) :
    3 < mat2Det (metricComp curvedWitnessG · · z) ∧
      mat2Det (metricComp curvedWitnessG · · z) < 5 := by
  have hdet_eq : mat2Det (metricComp curvedWitnessG · · z) =
      (2 + (1 / 4 : ℝ) * Real.sin (z 0)) * 2 -
        ((1 / 4 : ℝ) * Real.sin (z 0)) * ((1 / 4 : ℝ) * Real.sin (z 0)) := by
    rw [mat2Det_apply, metricComp_curvedWitnessG, metricComp_curvedWitnessG,
      metricComp_curvedWitnessG, metricComp_curvedWitnessG]
    simp
  rw [hdet_eq]
  have h1 := Real.neg_one_le_sin (z 0)
  have h2 := Real.sin_le_one (z 0)
  constructor <;> nlinarith [sq_nonneg (Real.sin (z 0))]

private theorem partialDeriv_metricComp_curvedWitnessG (μ α β : Fin 2) :
    partialDeriv μ (metricComp curvedWitnessG α β) 0 =
      if μ = 0 ∧ ¬(α = 1 ∧ β = 1) then (1 / 4 : ℝ) else 0 := by
  let q0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((0 + t • EuclideanSpace.single μ (1 : ℝ)) 0))
      (if μ = 0 then 1 else 0) (0 : ℝ) := by
    rcases fin2_eq μ with rfl | rfl
    · have hfn : (fun t : ℝ ↦
          Real.sin ((0 + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)) = Real.sin :=
        funext fun t ↦ by simp
      have hval : (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1 := by simp
      rw [hfn, hval]
      simpa using Real.hasDerivAt_sin (0 : ℝ)
    · have hfn : (fun t : ℝ ↦
          Real.sin ((0 + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0)) = fun _ ↦ (0 : ℝ) :=
        funext fun t ↦ by simp
      have hval : (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0 := by simp
      rw [hfn, hval]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hderiv : ∀ c : ℝ, partialDeriv μ (fun z ↦ c + (1 / 4 : ℝ) * Real.sin (z 0)) 0 =
      if μ = 0 then (1 / 4 : ℝ) else 0 := fun c ↦ by
    have hd := (hsin.const_mul (1 / 4 : ℝ)).const_add c
    have hsin_cd : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (z 0)) := by
      have hq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (z 0)) = Real.sin ∘ q0 :=
        funext fun z ↦ by simp [q0]
      rw [hq]
      exact Real.contDiff_sin.comp q0.contDiff
    have hfd : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        c + (1 / 4 : ℝ) * Real.sin (z 0)) 0 :=
      (contDiff_const.add (contDiff_const.mul hsin_cd)).differentiable (by simp) 0
    have hline : HasDerivAt (fun t : ℝ ↦ 0 + t • EuclideanSpace.single μ (1 : ℝ))
        (EuclideanSpace.single μ (1 : ℝ)) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single μ (1 : ℝ))).const_add 0
    have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hfd.hasFDerivAt hline (by simp)
    have hpd := hcomp.unique hd
    rw [partialDeriv_apply, hpd]
    rcases fin2_eq μ with rfl | rfl <;> simp
  rcases fin2_eq α with rfl | rfl <;> rcases fin2_eq β with rfl | rfl
  · have hfn : metricComp curvedWitnessG 0 0 = fun z ↦ (2 : ℝ) + (1 / 4 : ℝ) * Real.sin (z 0) :=
      funext fun z ↦ by rw [metricComp_curvedWitnessG]; simp
    rw [hfn, hderiv 2]; rcases fin2_eq μ with rfl | rfl <;> simp
  · have hfn : metricComp curvedWitnessG 0 1 = fun z ↦ (0 : ℝ) + (1 / 4 : ℝ) * Real.sin (z 0) :=
      funext fun z ↦ by rw [metricComp_curvedWitnessG]; simp
    rw [hfn, hderiv 0]; rcases fin2_eq μ with rfl | rfl <;> simp
  · have hfn : metricComp curvedWitnessG 1 0 = fun z ↦ (0 : ℝ) + (1 / 4 : ℝ) * Real.sin (z 0) :=
      funext fun z ↦ by rw [metricComp_curvedWitnessG]; simp
    rw [hfn, hderiv 0]; rcases fin2_eq μ with rfl | rfl <;> simp
  · have hfn : metricComp curvedWitnessG 1 1 = fun _ ↦ (2 : ℝ) :=
      funext fun z ↦ by rw [metricComp_curvedWitnessG]; simp
    rw [hfn, partialDeriv_const]; rcases fin2_eq μ with rfl | rfl <;> simp

private theorem christoffelFirstKind_curvedWitnessG_zero (ν₂ ν₃ : Fin 2) :
    TauCeti.Manifold.christoffelFirstKind curvedWitnessG 0
        (EuclideanSpace.single 0 1) (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) =
      if ν₂ = 0 ∧ ν₃ = 0 then (1 / 8 : ℝ)
      else if ν₂ = 0 ∧ ν₃ = 1 then (1 / 4 : ℝ)
      else 0 := by
  have hg0 := contDiff_top_curvedWitnessG.differentiable (by simp) 0
  rw [TauCeti.Manifold.christoffelFirstKind_apply,
    ← partialDeriv_metricComp hg0 0 ν₂ ν₃,
    ← partialDeriv_metricComp hg0 ν₂ 0 ν₃,
    ← partialDeriv_metricComp hg0 ν₃ 0 ν₂]
  rcases fin2_eq ν₂ with rfl | rfl <;> rcases fin2_eq ν₃ with rfl | rfl <;>
    simp [partialDeriv_metricComp_curvedWitnessG]; norm_num

private def witnessV (I : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if I = 0 then y 0 + 1 else 0

private theorem contDiff_top_witnessV (I : Fin 2) : ContDiff ℝ ∞ (witnessV I) := by
  rcases fin2_eq I with rfl | rfl
  · let q0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    have hfn : witnessV 0 = fun y ↦ q0 y + 1 := funext fun y ↦ by simp [witnessV, q0]
    rw [hfn]; exact q0.contDiff.add contDiff_const
  · have hfn : witnessV 1 = fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp [witnessV]
    rw [hfn]; exact contDiff_const

private theorem partialDeriv_witnessV (μ I : Fin 2) :
    partialDeriv μ (witnessV I) 0 = if I = 0 ∧ μ = 0 then 1 else 0 := by
  rcases fin2_eq I with rfl | rfl
  · let q0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    have hfn : witnessV 0 = fun y ↦ q0 y + 1 := funext fun y ↦ by simp [witnessV, q0]
    rw [hfn, partialDeriv_add μ q0.differentiableAt (differentiableAt_const 1),
      partialDeriv_const, add_zero]
    have hproj : partialDeriv μ q0 0 = if μ = 0 then 1 else 0 := by
      change partialDeriv μ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) 0 = _
      rw [partialDeriv_coord]
    rw [hproj]; rcases fin2_eq μ with rfl | rfl <;> simp
  · have hfn : witnessV 1 = fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp [witnessV]
    rw [hfn, partialDeriv_const]; simp

private theorem vecFieldMatCoeff_witnessV_zero (I : Fin 2) :
    vecFieldMatCoeff witnessV I 0 0 Fin.elim0 0 = if I = 0 then -1 else 0 := by
  rw [vecFieldMatCoeff_apply_zero, tensorDiffeoCoeff0_apply]
  change -partialDeriv 0 (witnessV I) 0 = _
  rw [partialDeriv_witnessV]
  rcases fin2_eq I with rfl | rfl <;> simp

private noncomputable def witnessJet : JetFiber 2 (2 * 2 + 2) 1 :=
  jetProlongation (diffeoMatterConfig curvedWitnessG witnessV) 0

private theorem witnessJet_mat0 (α β : Fin 2) :
    witnessJet (dmIdx α β) 0 Fin.elim0 = if α = β then 2 else 0 := by
  change iteratedPartial Fin.elim0 (diffeoMatterConfig curvedWitnessG witnessV (dmIdx α β)) 0 = _
  rw [iteratedPartial_zero_order, dmIdx_apply, diffeoMatterConfig_metric,
    metricComp_curvedWitnessG]
  rcases fin2_eq α with rfl | rfl <;> rcases fin2_eq β with rfl | rfl <;> simp

private theorem witnessJet_mat1 (α β μ : Fin 2) :
    witnessJet (dmIdx α β) 1 (fun _ ↦ μ) = if μ = 0 ∧ ¬(α = 1 ∧ β = 1) then 1 / 4 else 0 := by
  change iteratedPartial (fun _ : Fin 1 ↦ μ)
    (diffeoMatterConfig curvedWitnessG witnessV (dmIdx α β)) 0 = _
  rw [iteratedPartial_one, dmIdx_apply, diffeoMatterConfig_metric,
    partialDeriv_metricComp_curvedWitnessG]

private theorem witnessJet_vec0 (I : Fin 2) :
    witnessJet (dvIdx I) 0 Fin.elim0 = if I = 0 then 1 else 0 := by
  change iteratedPartial Fin.elim0 (diffeoMatterConfig curvedWitnessG witnessV (dvIdx I)) 0 = _
  rw [iteratedPartial_zero_order, dvIdx_apply, diffeoMatterConfig_matter]
  simp [witnessV]

private theorem witnessJet_vec1 (I μ : Fin 2) :
    witnessJet (dvIdx I) 1 (fun _ ↦ μ) = if I = 0 ∧ μ = 0 then 1 else 0 := by
  change iteratedPartial (fun _ : Fin 1 ↦ μ)
    (diffeoMatterConfig curvedWitnessG witnessV (dvIdx I)) 0 = _
  rw [iteratedPartial_one, dvIdx_apply, diffeoMatterConfig_matter, partialDeriv_witnessV]

private theorem witnessJet_det : mat2Det (jetMetricMat witnessJet) = 4 := by
  simp [mat2Det_apply, jetMetricMat_apply, witnessJet_mat0]; norm_num

private theorem witnessJet_posInv (α γ : Fin 2) :
    jetPosInv witnessJet α γ = if α = γ then 1 / 2 else 0 := by
  rw [jetPosInv_apply, witnessJet_det, posDet_eq_of_mem (by norm_num) (by norm_num)]
  rcases fin2_eq α with rfl | rfl <;> rcases fin2_eq γ with rfl | rfl <;>
    simp [mat2Adj_apply, jetMetricMat_apply, witnessJet_mat0] <;> norm_num

private theorem witnessJet_div : jetDivV witnessJet = 17 / 16 := by
  rw [jetDivV_apply]
  simp_rw [Fin.sum_univ_two, witnessJet_posInv, witnessJet_mat1, witnessJet_vec0,
    witnessJet_vec1]
  norm_num [Fin.ext_iff]

private theorem dmIdx_ne_dvIdx (α γ I : Fin 2) : dmIdx α γ ≠ dvIdx I := by
  intro h
  have hv := congrArg Fin.val h
  simp only [dmIdx_apply, dvIdx_apply, Fin.val_castAdd, Fin.val_natAdd] at hv
  have hlt := (finProdFinEquiv (α, γ)).2
  omega

private theorem jetUnit_dmIdx_1 (ν₂ ν₃ μ₁ α γ ρ : Fin 2) :
    jetUnit (D := 2) (N := 2 * 2 + 2) (n := 1) (dmIdx ν₂ ν₃) 1 (fun _ ↦ μ₁)
        (dmIdx α γ) 1 (fun _ ↦ ρ) =
      if α = ν₂ ∧ γ = ν₃ ∧ ρ = μ₁ then 1 else 0 := by
  by_cases h1 : dmIdx α γ = dmIdx ν₂ ν₃
  · have hp : α = ν₂ ∧ γ = ν₃ := by
      have hv : finProdFinEquiv (α, γ) = finProdFinEquiv (ν₂, ν₃) :=
        Fin.ext (by simpa [dmIdx_apply, Fin.ext_iff] using h1)
      exact Prod.ext_iff.mp (finProdFinEquiv.injective hv)
    rw [h1, jetUnit_apply_same_order]
    have hμ : (fun _ : Fin 1 ↦ ρ) = (fun _ : Fin 1 ↦ μ₁) ↔ ρ = μ₁ :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ by subst h; rfl⟩
    simp [hμ, hp]
  · rw [jetUnit_apply_of_ne_field h1]
    have hnp : ¬(α = ν₂ ∧ γ = ν₃ ∧ ρ = μ₁) :=
      fun ⟨hα, hγ, _⟩ ↦ h1 (by subst hα; subst hγ; rfl)
    simp [hnp]

private theorem jetUnit_dvIdx_1 (I μ₁ α ρ : Fin 2) :
    jetUnit (D := 2) (N := 2 * 2 + 2) (n := 1) (dvIdx I) 1 (fun _ ↦ μ₁)
        (dvIdx α) 1 (fun _ ↦ ρ) =
      if α = I ∧ ρ = μ₁ then 1 else 0 := by
  by_cases h1 : dvIdx α = dvIdx I
  · have hα : α = I := Fin.ext (by simpa [dvIdx_apply, Fin.ext_iff] using h1)
    rw [h1, jetUnit_apply_same_order]
    have hμ : (fun _ : Fin 1 ↦ ρ) = (fun _ : Fin 1 ↦ μ₁) ↔ ρ = μ₁ :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ by subst h; rfl⟩
    simp [hμ, hα]
  · rw [jetUnit_apply_of_ne_field h1]
    have hnα : α ≠ I := fun h ↦ h1 (by subst h; rfl)
    simp [hnα]

private theorem lagrangianJetPartial_scalarDensity_witness (K : Fin 6) (μ₁ : Fin 2) :
    lagrangianJetPartial scalarDensityLagrangian K 1 (fun _ ↦ μ₁) witnessJet =
      (17 / 8 : ℝ) *
        ((∑ α : Fin 2,
            jetUnit (D := 2) (N := 2 * 2 + 2) (n := 1) K 1 (fun _ ↦ μ₁)
              (dvIdx α) 1 (fun _ ↦ α)) +
          (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
            jetPosInv witnessJet α γ *
              (jetUnit (D := 2) (N := 2 * 2 + 2) (n := 1) K 1 (fun _ ↦ μ₁)
                  (dmIdx β γ) 1 (fun _ ↦ α) +
                jetUnit (D := 2) (N := 2 * 2 + 2) (n := 1) K 1 (fun _ ↦ μ₁)
                  (dmIdx α γ) 1 (fun _ ↦ β) -
                jetUnit (D := 2) (N := 2 * 2 + 2) (n := 1) K 1 (fun _ ↦ μ₁)
                  (dmIdx α β) 1 (fun _ ↦ γ)) *
              witnessJet (dvIdx β) 0 Fin.elim0) := by
  let j' := jetUnit (D := 2) (N := 2 * 2 + 2) (n := 1) K 1 (fun _ ↦ μ₁)
  let d : ℝ := (∑ α : Fin 2, j' (dvIdx α) 1 (fun _ ↦ α)) +
    (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
      jetPosInv witnessJet α γ *
        (j' (dmIdx β γ) 1 (fun _ ↦ α) + j' (dmIdx α γ) 1 (fun _ ↦ β) -
          j' (dmIdx α β) 1 (fun _ ↦ γ)) *
        witnessJet (dvIdx β) 0 Fin.elim0
  have hj0 : ∀ t : ℝ, jetMetricMat (witnessJet + t • j') = jetMetricMat witnessJet := fun t ↦ by
    ext α γ
    have h0 : j' (dmIdx α γ) 0 Fin.elim0 = 0 :=
      jetUnit_apply_of_ne_order _ _ (by decide : (0 : Fin 2) ≠ 1) _ _
    simp [jetMetricMat_apply, h0]
  have hjv0 : ∀ t : ℝ, ∀ β, (witnessJet + t • j') (dvIdx β) 0 Fin.elim0 =
      witnessJet (dvIdx β) 0 Fin.elim0 := fun t β ↦ by
    have h0 : j' (dvIdx β) 0 Fin.elim0 = 0 :=
      jetUnit_apply_of_ne_order _ _ (by decide : (0 : Fin 2) ≠ 1) _ _
    simp [h0]
  have hinv : ∀ t : ℝ, ∀ α γ, jetPosInv (witnessJet + t • j') α γ = jetPosInv witnessJet α γ :=
    fun t α γ ↦ by simp only [jetPosInv_apply, hj0]
  have hdiv : ∀ t : ℝ, jetDivV (witnessJet + t • j') = 17 / 16 + t * d := fun t ↦ by
    have heach : ∀ α β γ : Fin 2,
        jetPosInv witnessJet α γ *
          ((witnessJet + t • j') (dmIdx β γ) 1 (fun _ ↦ α) +
            (witnessJet + t • j') (dmIdx α γ) 1 (fun _ ↦ β) -
            (witnessJet + t • j') (dmIdx α β) 1 (fun _ ↦ γ)) *
          witnessJet (dvIdx β) 0 Fin.elim0 =
        jetPosInv witnessJet α γ *
          (witnessJet (dmIdx β γ) 1 (fun _ ↦ α) + witnessJet (dmIdx α γ) 1 (fun _ ↦ β) -
            witnessJet (dmIdx α β) 1 (fun _ ↦ γ)) *
          witnessJet (dvIdx β) 0 Fin.elim0 +
        t * (jetPosInv witnessJet α γ *
          (j' (dmIdx β γ) 1 (fun _ ↦ α) + j' (dmIdx α γ) 1 (fun _ ↦ β) -
            j' (dmIdx α β) 1 (fun _ ↦ γ)) *
          witnessJet (dvIdx β) 0 Fin.elim0) := fun α β γ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h0 : jetDivV (witnessJet + t • j') = jetDivV witnessJet + t * d := by
      dsimp only [d]; rw [jetDivV_apply, jetDivV_apply]
      simp_rw [hinv t, hjv0 t, heach, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [h0, witnessJet_div]
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlag : ∀ t : ℝ, scalarDensityLagrangian (witnessJet + t • j') = (17 / 16 + t * d) ^ 2 :=
    fun t ↦ by
      rw [scalarDensityLagrangian_apply, hj0 t, witnessJet_det,
        posDet_eq_of_mem (by norm_num) (by norm_num), hsqrt4, hdiv t]
      ring
  have hlin : HasDerivAt (fun t : ℝ ↦ (17 / 16 : ℝ) + t * d) d (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add (17 / 16 : ℝ)
  have hsq : HasDerivAt (fun t : ℝ ↦ scalarDensityLagrangian (witnessJet + t • j'))
      (2 * (17 / 16 + (0 : ℝ) * d) ^ (2 - 1) * d) (0 : ℝ) :=
    (hlin.fun_pow 2).congr_of_eventuallyEq (Eventually.of_forall hlag)
  have hfd := (contDiff_top_scalarDensityLagrangian.differentiable (by simp) witnessJet).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ witnessJet + t • j') j' (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const j').const_add witnessJet
  have hc := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hfd hline (by simp)
  have heq : fderiv ℝ scalarDensityLagrangian witnessJet j' = (17 / 8 : ℝ) * d := by
    have hu := hc.unique hsq
    linarith
  rw [lagrangianJetPartial_apply,
    symmetrizeTensor_eq_self (fun σ α ↦ congrArg _ (funext fun i ↦ congrArg α (Fin.ext (by
      have h1 := (σ i).2; have h2 := i.2; change _ < ((1 : Fin 2) : ℕ) at h1 h2; omega)))),
    heq]

private theorem lagrangianJetPartial_scalarDensity_dm (ν₂ ν₃ μ₁ : Fin 2) :
    lagrangianJetPartial scalarDensityLagrangian (dmIdx ν₂ ν₃) 1 (fun _ ↦ μ₁) witnessJet =
      if ν₂ = 0 ∧ ν₃ = 0 ∧ μ₁ = 0 then (17 / 32 : ℝ)
      else if ν₂ = 1 ∧ ν₃ = 1 ∧ μ₁ = 0 then (17 / 32 : ℝ)
      else if ν₂ = 0 ∧ ν₃ = 1 ∧ μ₁ = 1 then (17 / 32 : ℝ)
      else if ν₂ = 1 ∧ ν₃ = 0 ∧ μ₁ = 1 then (-17 / 32 : ℝ)
      else 0 := by
  rw [lagrangianJetPartial_scalarDensity_witness]
  have hv0 : ∀ α : Fin 2, jetUnit (D := 2) (N := 2 * 2 + 2) (n := 1) (dmIdx ν₂ ν₃) 1
      (fun _ ↦ μ₁) (dvIdx α) 1 (fun _ ↦ α) = 0 := fun α ↦
    jetUnit_apply_of_ne_field (dmIdx_ne_dvIdx ν₂ ν₃ α).symm 1 1 (fun _ ↦ μ₁) (fun _ ↦ α)
  simp_rw [hv0, Finset.sum_const_zero, zero_add, Fin.sum_univ_two, witnessJet_posInv,
    witnessJet_vec0, jetUnit_dmIdx_1]
  rcases fin2_eq ν₂ with rfl | rfl <;> rcases fin2_eq ν₃ with rfl | rfl <;>
    rcases fin2_eq μ₁ with rfl | rfl <;> norm_num [Fin.ext_iff]

private theorem lagrangianJetPartial_scalarDensity_dv (I μ₁ : Fin 2) :
    lagrangianJetPartial scalarDensityLagrangian (dvIdx I) 1 (fun _ ↦ μ₁) witnessJet =
      if I = μ₁ then (17 / 8 : ℝ) else 0 := by
  rw [lagrangianJetPartial_scalarDensity_witness]
  have hm0 : ∀ α β γ : Fin 2, jetUnit (D := 2) (N := 2 * 2 + 2) (n := 1) (dvIdx I) 1
      (fun _ ↦ μ₁) (dmIdx α β) 1 (fun _ ↦ γ) = 0 := fun α β γ ↦
    jetUnit_apply_of_ne_field (dmIdx_ne_dvIdx α β I) 1 1 (fun _ ↦ μ₁) (fun _ ↦ γ)
  simp_rw [hm0, add_zero, sub_zero, mul_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    add_zero, Fin.sum_univ_two, jetUnit_dvIdx_1]
  rcases fin2_eq I with rfl | rfl <;> rcases fin2_eq μ₁ with rfl | rfl <;> norm_num [Fin.ext_iff]

private theorem sum_fin1_bvert_eval_d (F : (k : Fin 2) → (Fin k → Fin 2) →
    EuclideanSpace ℝ (Fin 2) → ℝ) (G : EuclideanSpace ℝ (Fin 2) → ℝ) (μ₁ : Fin 2) :
    (∑ j : Fin 1, ∑ i : Fin (j.1 + 1),
      (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
        ∑ β : Fin i.1 → Fin 2, ∑ γ : Fin (j.1 - i.1) → Fin 2,
          iteratedPartial β (fun y ↦
            F ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega)) y *
            iteratedPartial γ G y) 0) =
      -(F 1 (fun _ ↦ μ₁) 0 * G 0) := by
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, pow_one, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.sub_zero]
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin 2)
      (fun β _ h ↦ absurd (Subsingleton.elim β Fin.elim0) h)
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin 2)
      (fun γ _ h ↦ absurd (Subsingleton.elim γ Fin.elim0) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [iteratedPartial_zero_order]; simp_rw [iteratedPartial_zero_order]
  have harg : ∀ h, F ⟨0 + 1, Nat.succ_lt_succ (0 : Fin 1).2⟩
      ((Fin.cons μ₁ (Fin.append (Fin.elim0 : Fin 0 → Fin 2)
        (Fin.elim0 : Fin 0 → Fin 2))) ∘ finCongr h) 0 = F 1 (fun _ ↦ μ₁) 0 := fun h ↦ by
    change F 1 _ 0 = F 1 _ 0
    refine congrArg (fun α ↦ F 1 α 0) (funext fun k ↦ ?_)
    have h0 : finCongr h k = 0 := Fin.ext (by have := k.2; omega)
    rw [Function.comp_apply, h0, Fin.cons_zero]
  rw [harg]; ring

private theorem witness_j0_eq (μ₁ : Fin 2) :
    fullNoetherJetCoeff scalarDensityLagrangian (diffeoMatterConfig curvedWitnessG witnessV)
        (diffeoMatterSymCoeff curvedWitnessG (vecFieldMatCoeff witnessV))
        diffeoCoordCoeff 0 0 0 (fun _ ↦ μ₁) 0 =
      if μ₁ = 0 then (289 / 256 : ℝ) else 0 := by
  rw [diffeo_lowest_order_current_eq]
  simp only [Pi.zero_apply, add_zero]
  have hbm : ∀ ν₂ ν₃ : Fin 2,
      (∑ j : Fin 1, ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin 2, ∑ γ : Fin (j.1 - i.1) → Fin 2,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial scalarDensityLagrangian
                (Fin.castAdd 2 (finProdFinEquiv (ν₂, ν₃))) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (diffeoMatterConfig curvedWitnessG witnessV) y) *
              iteratedPartial γ (fun z ↦
                TauCeti.Manifold.christoffelFirstKind curvedWitnessG z (EuclideanSpace.single 0 1)
                  (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
                TauCeti.Manifold.christoffelFirstKind curvedWitnessG z (EuclideanSpace.single 0 1)
                  (EuclideanSpace.single ν₃ 1) (EuclideanSpace.single ν₂ 1)) y) 0) =
      -(lagrangianJetPartial scalarDensityLagrangian (dmIdx ν₂ ν₃) 1 (fun _ ↦ μ₁) witnessJet *
        (TauCeti.Manifold.christoffelFirstKind curvedWitnessG 0 (EuclideanSpace.single 0 1)
            (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
          TauCeti.Manifold.christoffelFirstKind curvedWitnessG 0 (EuclideanSpace.single 0 1)
            (EuclideanSpace.single ν₃ 1) (EuclideanSpace.single ν₂ 1))) := fun ν₂ ν₃ ↦
    sum_fin1_bvert_eval_d (fun k μ y ↦ lagrangianJetPartial scalarDensityLagrangian
      (dmIdx ν₂ ν₃) k μ (jetProlongation (diffeoMatterConfig curvedWitnessG witnessV) y))
      (fun z ↦
        TauCeti.Manifold.christoffelFirstKind curvedWitnessG z (EuclideanSpace.single 0 1)
          (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
        TauCeti.Manifold.christoffelFirstKind curvedWitnessG z (EuclideanSpace.single 0 1)
          (EuclideanSpace.single ν₃ 1) (EuclideanSpace.single ν₂ 1)) μ₁
  have hbv : ∀ I : Fin 2,
      (∑ j : Fin 1, ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin 2, ∑ γ : Fin (j.1 - i.1) → Fin 2,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial scalarDensityLagrangian
                (Fin.natAdd (2 * 2) I) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (diffeoMatterConfig curvedWitnessG witnessV) y) *
              iteratedPartial γ (vecFieldMatCoeff witnessV I 0 0 Fin.elim0) y) 0) =
      -(lagrangianJetPartial scalarDensityLagrangian (dvIdx I) 1 (fun _ ↦ μ₁) witnessJet *
        vecFieldMatCoeff witnessV I 0 0 Fin.elim0 0) := fun I ↦
    sum_fin1_bvert_eval_d (fun k μ y ↦ lagrangianJetPartial scalarDensityLagrangian
      (dvIdx I) k μ (jetProlongation (diffeoMatterConfig curvedWitnessG witnessV) y))
      (vecFieldMatCoeff witnessV I 0 0 Fin.elim0) μ₁
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hL : scalarDensityLagrangian witnessJet = 289 / 256 := by
    rw [scalarDensityLagrangian_apply, witnessJet_det, posDet_eq_of_mem (by norm_num) (by norm_num),
      hsqrt4, witnessJet_div]
    norm_num
  rw [show jetProlongation (diffeoMatterConfig curvedWitnessG witnessV) 0 = witnessJet from rfl]
  simp_rw [hbm, hbv, lagrangianJetPartial_scalarDensity_dm, lagrangianJetPartial_scalarDensity_dv,
    christoffelFirstKind_curvedWitnessG_zero, vecFieldMatCoeff_witnessV_zero, hL, Fin.sum_univ_two]
  rcases fin2_eq μ₁ with rfl | rfl <;> norm_num [Fin.ext_iff]

/-- **Source Erratum Counterexample (`main.tex:294`, overall minus sign & repeated `Γ`)**:
on the smooth `C^∞` `2D` diffeomorphism-invariant curved-metric plus vector-field scalar density
`L_m = (1/2) √|det g| (div_g V)^2` (`D = 2, N_m = 2, n = 0, m = 1`, smoothly extended via
`ContDiffBump (4 : ℝ)` on `det g ∈ (3, 5)`), off-shell diffeomorphism invariance holds identically
for every smooth symmetric metric `g'` with `det g' ∈ (3, 5)` and every smooth `V', ξ`, yet along
`g(z)(u, v) = (2 + (1/4) sin(z_0)) u_0 v_0 + (1/4) sin(z_0)(u_0 v_1 + u_1 v_0) + 2 u_1 v_1` and
`V^0(y) = y_0 + 1, V^1(y) = 0` at `x = 0`:
1. At `(ν₁, μ₁) = (0, 0)`, true `j_0^0(0) = 289/256`, while both the printed Eq. `\eqref{labo2}`
   (overall `+1` outside, i.e. `(-1)` from `i = 1`, and repeated `Γ_{0 ν₂ ν₃} + Γ_{0 ν₂ ν₃}`) and
   the index-fixed sign-missing variant (`(-1)` with `Γ_{0 ν₂ ν₃} + Γ_{0 ν₃ ν₂}`) equal
   `221/256 ≠ 289/256`, isolating the missing overall minus sign.
2. At `(ν₁, μ₁) = (0, 1)`, true `j_0^1(0) = 0`, while the printed Eq. `\eqref{labo2}` equals
   `-17/64 ≠ 0` and the sign-fixed repeated-index variant (`-(-1)` with `Γ_{0 ν₂ ν₃} + Γ_{0 ν₂ ν₃}`)
   equals `17/64 ≠ 0`, isolating the repeated Christoffel index typo. -/
theorem erratum_eq294_counterexample :
    ∃ (L_m : JetFiber 2 (2 * 2 + 2) 1 → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (V : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f_m : (Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) → SymCoeff 2 2 2 1),
      ContDiff ℝ ∞ L_m ∧
      ContDiff ℝ ∞ g ∧
      (∀ z, (g z).toBilinForm.IsSymm) ∧
      (∀ z, (g z).toBilinForm.Nondegenerate) ∧
      (∀ z, 3 < metricComp g 0 0 z * metricComp g 1 1 z -
          metricComp g 0 1 z * metricComp g 1 0 z ∧
        metricComp g 0 0 z * metricComp g 1 1 z -
          metricComp g 0 1 z * metricComp g 1 0 z < 5) ∧
      (∀ I, ContDiff ℝ ∞ (V I)) ∧
      (∀ V' : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ, (∀ I, ContDiff ℝ ∞ (V' I)) →
        (∀ I a k μ, ContDiff ℝ ∞ (f_m V' I a k μ)) ∧
        (∀ I a k y, IsTotallySymmetric (fun α ↦ f_m V' I a k α y))) ∧
      (∀ (g' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (V' ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
        ContDiff ℝ ∞ g' → (∀ z, (g' z).toBilinForm.IsSymm) →
        (∀ z, 3 < metricComp g' 0 0 z * metricComp g' 1 1 z -
            metricComp g' 0 1 z * metricComp g' 1 0 z ∧
          metricComp g' 0 0 z * metricComp g' 1 1 z -
            metricComp g' 0 1 z * metricComp g' 1 0 z < 5) →
        (∀ I, ContDiff ℝ ∞ (V' I)) → (∀ a, ContDiff ℝ ∞ (ξ a)) →
        ∀ y,
          ∑ K : Fin (2 * 2 + 2),
            eulerLagrangeExpr L_m (diffeoMatterConfig g' V') K y *
              localSymmetryVariation (diffeoMatterSymCoeff g' (f_m V')) ξ K y -
            spacetimeDiv (expandedCurrent
              (fullNoetherJetCoeff L_m (diffeoMatterConfig g' V')
                (diffeoMatterSymCoeff g' (f_m V')) diffeoCoordCoeff 0) ξ) y = 0) ∧
      fullNoetherJetCoeff L_m (diffeoMatterConfig g V)
        (diffeoMatterSymCoeff g (f_m V)) diffeoCoordCoeff 0 0 0 (fun _ ↦ 0) 0 = 289 / 256 ∧
      fullNoetherJetCoeff L_m (diffeoMatterConfig g V)
        (diffeoMatterSymCoeff g (f_m V)) diffeoCoordCoeff 0 0 0 (fun _ ↦ 1) 0 = 0 ∧
      ((∑ ν₂ : Fin 2, ∑ ν₃ : Fin 2, (-1 : ℝ) *
          lagrangianJetPartial L_m (Fin.castAdd 2 (finProdFinEquiv (ν₂, ν₃))) 1 (fun _ ↦ 0)
            (jetProlongation (diffeoMatterConfig g V) 0) *
          (TauCeti.Manifold.christoffelFirstKind g 0 (EuclideanSpace.single 0 1)
              (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
            TauCeti.Manifold.christoffelFirstKind g 0 (EuclideanSpace.single 0 1)
              (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1))) +
        (∑ I : Fin 2, (-1 : ℝ) *
          lagrangianJetPartial L_m (Fin.natAdd (2 * 2) I) 1 (fun _ ↦ 0)
            (jetProlongation (diffeoMatterConfig g V) 0) *
          f_m V I 0 0 Fin.elim0 0) -
        L_m (jetProlongation (diffeoMatterConfig g V) 0) * 1 = 221 / 256) ∧
      ((∑ ν₂ : Fin 2, ∑ ν₃ : Fin 2, (-1 : ℝ) *
          lagrangianJetPartial L_m (Fin.castAdd 2 (finProdFinEquiv (ν₂, ν₃))) 1 (fun _ ↦ 0)
            (jetProlongation (diffeoMatterConfig g V) 0) *
          (TauCeti.Manifold.christoffelFirstKind g 0 (EuclideanSpace.single 0 1)
              (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
            TauCeti.Manifold.christoffelFirstKind g 0 (EuclideanSpace.single 0 1)
              (EuclideanSpace.single ν₃ 1) (EuclideanSpace.single ν₂ 1))) +
        (∑ I : Fin 2, (-1 : ℝ) *
          lagrangianJetPartial L_m (Fin.natAdd (2 * 2) I) 1 (fun _ ↦ 0)
            (jetProlongation (diffeoMatterConfig g V) 0) *
          f_m V I 0 0 Fin.elim0 0) -
        L_m (jetProlongation (diffeoMatterConfig g V) 0) * 1 ≠
        fullNoetherJetCoeff L_m (diffeoMatterConfig g V)
          (diffeoMatterSymCoeff g (f_m V)) diffeoCoordCoeff 0 0 0 (fun _ ↦ 0) 0) ∧
      ((∑ ν₂ : Fin 2, ∑ ν₃ : Fin 2, (-1 : ℝ) *
          lagrangianJetPartial L_m (Fin.castAdd 2 (finProdFinEquiv (ν₂, ν₃))) 1 (fun _ ↦ 1)
            (jetProlongation (diffeoMatterConfig g V) 0) *
          (TauCeti.Manifold.christoffelFirstKind g 0 (EuclideanSpace.single 0 1)
              (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
            TauCeti.Manifold.christoffelFirstKind g 0 (EuclideanSpace.single 0 1)
              (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1))) +
        (∑ I : Fin 2, (-1 : ℝ) *
          lagrangianJetPartial L_m (Fin.natAdd (2 * 2) I) 1 (fun _ ↦ 1)
            (jetProlongation (diffeoMatterConfig g V) 0) *
          f_m V I 0 0 Fin.elim0 0) -
        L_m (jetProlongation (diffeoMatterConfig g V) 0) * 0 = -17 / 64) ∧
      ((-(∑ ν₂ : Fin 2, ∑ ν₃ : Fin 2, (-1 : ℝ) *
          lagrangianJetPartial L_m (Fin.castAdd 2 (finProdFinEquiv (ν₂, ν₃))) 1 (fun _ ↦ 1)
            (jetProlongation (diffeoMatterConfig g V) 0) *
          (TauCeti.Manifold.christoffelFirstKind g 0 (EuclideanSpace.single 0 1)
              (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
            TauCeti.Manifold.christoffelFirstKind g 0 (EuclideanSpace.single 0 1)
              (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1)))) +
        (∑ I : Fin 2, (-1 : ℝ) *
          lagrangianJetPartial L_m (Fin.natAdd (2 * 2) I) 1 (fun _ ↦ 1)
            (jetProlongation (diffeoMatterConfig g V) 0) *
          f_m V I 0 0 Fin.elim0 0) -
        L_m (jetProlongation (diffeoMatterConfig g V) 0) * 0 ≠
        fullNoetherJetCoeff L_m (diffeoMatterConfig g V)
          (diffeoMatterSymCoeff g (f_m V)) diffeoCoordCoeff 0 0 0 (fun _ ↦ 1) 0) := by
  have hdm : ∀ ν₂ ν₃, Fin.castAdd 2 (finProdFinEquiv (ν₂, ν₃)) = dmIdx ν₂ ν₃ := fun _ _ ↦ rfl
  have hdv : ∀ I, Fin.natAdd (2 * 2) I = dvIdx I := fun _ ↦ rfl
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hL : scalarDensityLagrangian witnessJet = 289 / 256 := by
    rw [scalarDensityLagrangian_apply, witnessJet_det, posDet_eq_of_mem (by norm_num) (by norm_num),
      hsqrt4, witnessJet_div]
    norm_num
  refine ⟨scalarDensityLagrangian, curvedWitnessG, witnessV, vecFieldMatCoeff,
    contDiff_top_scalarDensityLagrangian, contDiff_top_curvedWitnessG, isSymm_curvedWitnessG,
    nondegenerate_curvedWitnessG, det_curvedWitnessG_bounds, contDiff_top_witnessV, ?_, ?_,
    witness_j0_eq 0, witness_j0_eq 1, ?_, ?_, ?_, ?_⟩
  · intro V' hV'
    exact ⟨fun I a k μ ↦ contDiff_top_vecFieldMatCoeff hV' I a k μ,
      fun I a k y ↦ isTotallySymmetric_vecFieldMatCoeff V' I a k y⟩
  · intro g' V' ξ hg' hsym' hb' hV' hξ' y
    exact offShell_diffeo_invariance_scalarDensity hg' hsym' (fun z ↦ (hb' z).1)
      (fun z ↦ (hb' z).2) hV' hξ' y
  · rw [show jetProlongation (diffeoMatterConfig curvedWitnessG witnessV) 0 = witnessJet from rfl]
    simp_rw [hdm, hdv, lagrangianJetPartial_scalarDensity_dm, lagrangianJetPartial_scalarDensity_dv,
      christoffelFirstKind_curvedWitnessG_zero, vecFieldMatCoeff_witnessV_zero, hL,
      Fin.sum_univ_two]
    norm_num [Fin.ext_iff]
  · rw [witness_j0_eq 0,
      show jetProlongation (diffeoMatterConfig curvedWitnessG witnessV) 0 = witnessJet from rfl]
    simp_rw [hdm, hdv, lagrangianJetPartial_scalarDensity_dm, lagrangianJetPartial_scalarDensity_dv,
      christoffelFirstKind_curvedWitnessG_zero, vecFieldMatCoeff_witnessV_zero, hL,
      Fin.sum_univ_two]
    norm_num [Fin.ext_iff]
  · rw [show jetProlongation (diffeoMatterConfig curvedWitnessG witnessV) 0 = witnessJet from rfl]
    simp_rw [hdm, hdv, lagrangianJetPartial_scalarDensity_dm, lagrangianJetPartial_scalarDensity_dv,
      christoffelFirstKind_curvedWitnessG_zero, vecFieldMatCoeff_witnessV_zero, Fin.sum_univ_two]
    norm_num [Fin.ext_iff]
  · rw [witness_j0_eq 1,
      show jetProlongation (diffeoMatterConfig curvedWitnessG witnessV) 0 = witnessJet from rfl]
    simp_rw [hdm, hdv, lagrangianJetPartial_scalarDensity_dm, lagrangianJetPartial_scalarDensity_dv,
      christoffelFirstKind_curvedWitnessG_zero, vecFieldMatCoeff_witnessV_zero, Fin.sum_univ_two]
    norm_num [Fin.ext_iff]

end Papers.arxiv_2508_10540
