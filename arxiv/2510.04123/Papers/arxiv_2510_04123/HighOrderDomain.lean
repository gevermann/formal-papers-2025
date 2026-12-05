module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Shumo Cui, Kailiang Wu, Tao
   Xiong, Baoyue Yu, "Bound-Preserving WENO Schemes for Temple-class systems", arXiv:2510.04123,
   https://arxiv.org/abs/2510.04123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2510_04123.Models

import PaperLib.Analysis.Convex.PerspectiveRecession
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# High-Order Bound-Preserving Scheme, Approximate Domains, and Level-Set Convexity

Formalizes Section 4.0, Section 4.1, and the level-set concavity/quasiconcavity properties
needed in Section 4.2 of `arXiv:2510.04123` (`paper.tex:698-821`).

## Main declarations

* `Papers.arxiv_2510_04123.semiDiscreteFluxOp`, `Papers.arxiv_2510_04123.rk3AvgFlux`,
  `Papers.arxiv_2510_04123.rk3_flux_combo`, `Papers.arxiv_2510_04123.rk3_tableau_flux_combo`:
  explicit 3-stage SSP RK3 time integration (`shuOsherStages`, `shuOsherRK3Tableau`) rewritten
  in conservative flux-combination form.
* `Papers.arxiv_2510_04123.modifiedFlux`, `Papers.arxiv_2510_04123.limitedStep`,
  `Papers.arxiv_2510_04123.limitedStep_eq_124`,
  `Papers.arxiv_2510_04123.limitedStepAffineMap`: parametrized BP flux limiter modification,
  componentwise form `\eqref{124}`, and affine dependence on `(θM, θP)`.
* `Papers.arxiv_2510_04123.quadInterp`, `Papers.arxiv_2510_04123.approxLocalDomain`,
  `Papers.arxiv_2510_04123.approxGlobalDomainUpdate`,
  `Papers.arxiv_2510_04123.mem_approxLocalDomain_of_node`: quadratic Lagrange interpolation and
  approximate local/global invariant domains.
* `Papers.arxiv_2510_04123.hFunARZ`, `Papers.arxiv_2510_04123.hFunSed`,
  `Papers.arxiv_2510_04123.concaveOn_hFunARZPos`,
  `Papers.arxiv_2510_04123.concaveOn_hFunARZZero`,
  `Papers.arxiv_2510_04123.not_concaveOn_hFunSed`,
  `Papers.arxiv_2510_04123.convex_superlevel_hFunSed`,
  `Papers.arxiv_2510_04123.quasiconcaveOn_curvV_sedimentation`: velocity level-set functions,
  concavity for ARZ, counterexamples to concavity/quasiconcavity for sedimentation, and sharp
  superlevel convexity / velocity quasiconcavity repairs.

## Source correspondence

* `paper.tex:701-734, 811-820` (`\eqref{134}`–`\eqref{fl}`, `\eqref{124}`):
  `semiDiscreteFluxOp`, `rk3AvgFlux`, `rk3_flux_combo`, `modifiedFlux`, `limitedStep`,
  `limitedStep_eq_124`.
* `paper.tex:748-784` (`\eqref{eq:1795}`–`\eqref{764}`): `quadInterp`, `approxLocalVMin`,
  `approxLocalVMax`, `approxLocalKMin`, `approxLocalKMax`, `approxLocalDomain`,
  `approxGlobalDomainUpdate`, `mem_approxLocalDomain_of_node`,
  `approxLocalDomain_subset_approxGlobalDomainUpdate`.
* `paper.tex:801-810`: `hFunARZ`, `hFunSed`, `concaveOn_hFunARZPos`, `concaveOn_hFunARZZero`,
  `not_concaveOn_hFunSed`, `convex_superlevel_hFunSed`, `quasiconcaveOn_curvV_sedimentation`.

## Formalization Notes

* `paper.tex:810`: claims `h(U; s)` exhibits concavity under `J > ε` and `φ > 0`. While true for
  both ARZ models (`concaveOn_hFunARZPos`, `concaveOn_hFunARZZero`), this fails for sedimentation
  at `s = 0` (`not_concaveOn_hFunSed`, where the midpoint of `(0.2, 1.0, 1)` and `(0.8, 0.2, 1)`
  gives `0.15 < 0.324`), and `hFunSed (·) 0` even fails quasiconcavity
  (`not_quasiconcaveOn_hFunSed`). The sharp repair needed for Step 2 is convexity of the zero
  superlevel `{U | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U s}` for all `s ≥ 0`
  (`convex_superlevel_hFunSed`), equivalently `QuasiconcaveOn` of `curvV sedimentationLaw` on
  states with `0 ≤ curvY U` (`quasiconcaveOn_curvV_sedimentation`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04123

open Set Polynomial

/-! ### 1. RK3 Convex Flux Combination and Limited Step -/

/-- Semi-discrete finite-difference spatial operator `-(dξ⁻¹) • (Ghat U j - Ghat U (j - 1))`
(`paper.tex:703`, `\eqref{134}`). -/
def semiDiscreteFluxOp (dξ : ℝ) (Ghat : (ℤ → ℝ × ℝ × ℝ) → ℤ → ℝ × ℝ × ℝ)
    (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) : ℝ × ℝ × ℝ :=
  -(dξ⁻¹) • (Ghat U j - Ghat U (j - 1))

/-- Definitional expansion of `semiDiscreteFluxOp`. -/
theorem semiDiscreteFluxOp_def (dξ : ℝ) (Ghat : (ℤ → ℝ × ℝ × ℝ) → ℤ → ℝ × ℝ × ℝ) :
    semiDiscreteFluxOp dξ Ghat = fun U j ↦ -(dξ⁻¹) • (Ghat U j - Ghat U (j - 1)) := by rfl

/-- Evaluation formula for `semiDiscreteFluxOp`. -/
@[simp, grind =] lemma semiDiscreteFluxOp_apply (dξ : ℝ)
    (Ghat : (ℤ → ℝ × ℝ × ℝ) → ℤ → ℝ × ℝ × ℝ) (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) :
    semiDiscreteFluxOp dξ Ghat U j = -(dξ⁻¹) • (Ghat U j - Ghat U (j - 1)) := by rfl

/-- RK3 convex combination of stage numerical fluxes `(1/6) G₀ + (1/6) G₁ + (2/3) G₂`
(`paper.tex:722`, `\eqref{hflux}`). -/
def rk3AvgFlux (G₀ G₁ G₂ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 6 : ℝ) • G₀ + (1 / 6 : ℝ) • G₁ + (2 / 3 : ℝ) • G₂

/-- Definitional expansion of `rk3AvgFlux`. -/
theorem rk3AvgFlux_def (G₀ G₁ G₂ : ℝ × ℝ × ℝ) :
    rk3AvgFlux G₀ G₁ G₂ = (1 / 6 : ℝ) • G₀ + (1 / 6 : ℝ) • G₁ + (2 / 3 : ℝ) • G₂ := by rfl

/-- Evaluation formula for `rk3AvgFlux`. -/
@[simp, grind =] lemma rk3AvgFlux_apply (G₀ G₁ G₂ : ℝ × ℝ × ℝ) :
    rk3AvgFlux G₀ G₁ G₂ = (1 / 6 : ℝ) • G₀ + (1 / 6 : ℝ) • G₁ + (2 / 3 : ℝ) • G₂ := by rfl

/-- The 3-stage SSP RK3 update `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta` equals the
averaged operator form of `\eqref{RK3}` (`paper.tex:706-713`). -/
theorem rk3_stages_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dτ : ℝ) (u₀ : V) :
    let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dτ u₀ 1
    let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dτ u₀ 2
    u₁ = u₀ + dτ • L u₀ ∧
      u₂ = u₀ + (dτ / 4) • (L u₀ + L u₁) ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dτ u₀ 3 =
        u₀ + (dτ / 6) • (L u₀ + L u₁ + (4 : ℝ) • L u₂) := by
  have hsol := ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dτ u₀)
  have h1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dτ u₀ 1 = u₀ + dτ • L u₀ := by
    have hs := hsol 1
    rw [Fin.sum_univ_three] at hs
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_one_zero, shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
      shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2), one_smul, zero_smul,
      add_zero, shuOsherStages_zero] at hs
    exact hs.symm
  have h2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dτ u₀ 2 =
      u₀ + (dτ / 4) •
        (L u₀ + L (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dτ u₀ 1)) := by
    have hs := hsol 2
    rw [Fin.sum_univ_three] at hs
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul, add_zero,
      shuOsherStages_zero] at hs
    rw [← hs]; module
  refine ⟨h1, h2, ?_⟩
  rw [shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherRK3Tableau_weights_zero,
    shuOsherRK3Tableau_weights_one, shuOsherRK3Tableau_weights_two, shuOsherStages_zero]
  module

/-- Applying the 3-stage SSP RK3 method (`shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta`) to
`semiDiscreteFluxOp dξ Ghat` produces `U j - (dτ / dξ) • (G* j - G* (j - 1))` where `G*` is the
RK3 convex flux combination `rk3AvgFlux` (`paper.tex:715-723`, `\eqref{RKWENO}`–`\eqref{hflux}`).
-/
theorem rk3_flux_combo (dτ dξ : ℝ) (Ghat : (ℤ → ℝ × ℝ × ℝ) → ℤ → ℝ × ℝ × ℝ)
    (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) :
    let L := semiDiscreteFluxOp dξ Ghat
    let U₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dτ U 1
    let U₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dτ U 2
    let GStar (k : ℤ) := rk3AvgFlux (Ghat U k) (Ghat U₁ k) (Ghat U₂ k)
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dτ U 3 j =
      U j - (dτ / dξ) • (GStar j - GStar (j - 1)) := by
  intro L U₁ U₂ GStar
  have h3 := (rk3_stages_eq L dτ U).2.2
  have hj := congrFun h3 j
  simp only [Pi.add_apply, Pi.smul_apply] at hj
  rw [hj]
  simp only [GStar, L, rk3AvgFlux_apply, semiDiscreteFluxOp_apply, div_eq_mul_inv]
  module

/-- Equivalent Butcher-tableau readout statement connecting `shuOsherRK3Tableau.stageOut` to
`rk3AvgFlux` (`paper.tex:715-723`). -/
theorem rk3_tableau_flux_combo (dτ dξ : ℝ) (Ghat : (ℤ → ℝ × ℝ × ℝ) → ℤ → ℝ × ℝ × ℝ)
    (U : ℤ → ℝ × ℝ × ℝ) (j : ℤ) :
    let L := semiDiscreteFluxOp dξ Ghat
    let stage := fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dτ U i
    let GStar (k : ℤ) :=
      rk3AvgFlux (Ghat (stage 0) k) (Ghat (stage 1) k) (Ghat (stage 2) k)
    shuOsherRK3Tableau.stageOut L dτ U stage j =
      U j - (dτ / dξ) • (GStar j - GStar (j - 1)) := by
  intro L stage GStar
  rw [← shuOsherStages_three_eq_stageOut]
  simpa [stage, L, GStar, shuOsherStages_zero] using rk3_flux_combo dτ dξ Ghat U j

/-- Parametrized BP modified flux `\widetilde{G} = θ (G* - g*) + g*`
(`paper.tex:728`, `\eqref{G}`). -/
def modifiedFlux (θ : ℝ) (gStar GhatStar : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  θ • (GhatStar - gStar) + gStar

/-- Definitional expansion of `modifiedFlux`. -/
theorem modifiedFlux_def (θ : ℝ) (gStar GhatStar : ℝ × ℝ × ℝ) :
    modifiedFlux θ gStar GhatStar = θ • (GhatStar - gStar) + gStar := by rfl

/-- Evaluation formula for `modifiedFlux`. -/
@[simp, grind =] lemma modifiedFlux_apply (θ : ℝ) (gStar GhatStar : ℝ × ℝ × ℝ) :
    modifiedFlux θ gStar GhatStar = θ • (GhatStar - gStar) + gStar := by rfl

/-- At `θ = 0`, `modifiedFlux` reduces to the first-order flux `gStar`. -/
lemma modifiedFlux_zero (gStar GhatStar : ℝ × ℝ × ℝ) :
    modifiedFlux 0 gStar GhatStar = gStar := by simp

/-- At `θ = 1`, `modifiedFlux` recovers the high-order flux `GhatStar`. -/
lemma modifiedFlux_one (gStar GhatStar : ℝ × ℝ × ℝ) :
    modifiedFlux 1 gStar GhatStar = GhatStar := by simp

/-- Single-cell parametrized flux-limited RK3 update (`paper.tex:733`, `\eqref{fl}`) using
first-order fluxes `g*_{j-1/2} = (0, 0, -vCurr)` and `g*_{j+1/2} = (0, 0, -vNext)`. -/
def limitedStep (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) (θM θP : ℝ) : ℝ × ℝ × ℝ :=
  U - (dτ / dξ) •
    (modifiedFlux θP (0, 0, -vNext) GhatP - modifiedFlux θM (0, 0, -vCurr) GhatM)

/-- Definitional expansion of `limitedStep`. -/
theorem limitedStep_def (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) (θM θP : ℝ) :
    limitedStep dτ dξ U vCurr vNext GhatM GhatP θM θP =
      U - (dτ / dξ) •
        (modifiedFlux θP (0, 0, -vNext) GhatP - modifiedFlux θM (0, 0, -vCurr) GhatM) := by rfl

/-- Evaluation formula for `limitedStep`. -/
@[simp, grind =] lemma limitedStep_apply (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) (θM θP : ℝ) :
    limitedStep dτ dξ U vCurr vNext GhatM GhatP θM θP =
      U - (dτ / dξ) •
        (modifiedFlux θP (0, 0, -vNext) GhatP - modifiedFlux θM (0, 0, -vCurr) GhatM) := by rfl

/-- Componentwise equivalence between `limitedStep` and `\eqref{124}` (`paper.tex:812-820`). -/
theorem limitedStep_eq_124 (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) (θM θP : ℝ) :
    let lam := dτ / dξ
    limitedStep dτ dξ U vCurr vNext GhatM GhatP θM θP =
      (U.1 - lam * (θP * GhatP.1 - θM * GhatM.1),
       U.2.1 - lam * (θP * GhatP.2.1 - θM * GhatM.2.1),
       U.2.2 - lam * ((θP * (GhatP.2.2 + vNext) - vNext) -
         (θM * (GhatM.2.2 + vCurr) - vCurr))) := by
  intro lam
  dsimp only [lam]
  ext <;> simp only [limitedStep_apply, modifiedFlux_apply, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sub_zero] <;> ring

/-- At `(θM, θP) = (0, 0)`, `limitedStep` reduces to the first-order update. -/
lemma limitedStep_zero_zero (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) :
    limitedStep dτ dξ U vCurr vNext GhatM GhatP 0 0 =
      (U.1, U.2.1, U.2.2 + (dτ / dξ) * (vNext - vCurr)) := by
  rw [limitedStep_eq_124]
  ext <;> ring

/-- At `(θM, θP) = (1, 1)`, `limitedStep` recovers the unlimited high-order update. -/
lemma limitedStep_one_one (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) :
    limitedStep dτ dξ U vCurr vNext GhatM GhatP 1 1 =
      U - (dτ / dξ) • (GhatP - GhatM) := by
  simp only [limitedStep_apply, modifiedFlux_one]

/-- `limitedStep` packaged as an `AffineMap` in `(θM, θP) : ℝ × ℝ` (`paper.tex:896`). -/
def limitedStepAffineMap (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ × ℝ) where
  toFun θ := limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2
  linear :=
    { toFun := fun θ ↦
        (dτ / dξ) • (θ.1 • (GhatM - (0, 0, -vCurr)) - θ.2 • (GhatP - (0, 0, -vNext)))
      map_add' := fun x y ↦ by ext <;> simp <;> ring
      map_smul' := fun c x ↦ by ext <;> simp <;> ring }
  map_vadd' p v := by
    ext <;> simp <;> ring

/-- Definitional expansion of `limitedStepAffineMap`. -/
theorem limitedStepAffineMap_def (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) (θ : ℝ × ℝ) :
    limitedStepAffineMap dτ dξ U vCurr vNext GhatM GhatP θ =
      limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2 := by rfl

/-- Evaluation formula for `limitedStepAffineMap`. -/
@[simp, grind =] lemma limitedStepAffineMap_apply (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) (θ : ℝ × ℝ) :
    limitedStepAffineMap dτ dξ U vCurr vNext GhatM GhatP θ =
      limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2 := by rfl

/-- Convex combinations in `(θM, θP)` commute with `limitedStep` (`paper.tex:896`). -/
theorem limitedStep_convex_combo (dτ dξ : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) {a b : ℝ} (hab : a + b = 1) (θ₁ θ₂ : ℝ × ℝ) :
    limitedStep dτ dξ U vCurr vNext GhatM GhatP
        (a * θ₁.1 + b * θ₂.1) (a * θ₁.2 + b * θ₂.2) =
      a • limitedStep dτ dξ U vCurr vNext GhatM GhatP θ₁.1 θ₁.2 +
        b • limitedStep dτ dξ U vCurr vNext GhatM GhatP θ₂.1 θ₂.2 := by
  have hmap :=
    (limitedStepAffineMap dτ dξ U vCurr vNext GhatM GhatP).apply_lineMap θ₂ θ₁ a
  have hb : 1 - a = b := by linarith
  simpa [AffineMap.lineMap_apply_module, hb, smul_eq_mul, add_comm] using hmap

/-! ### 2. Quadratic Lagrange Interpolation and Approximate Invariant Domains -/

/-- Three-point quadratic Lagrange interpolation polynomial `\mathcal{C} f` on nodes
`x : Fin 3 → ℝ` (`paper.tex:748`). -/
def quadInterp (x f : Fin 3 → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ x f

/-- Definitional expansion of `quadInterp`. -/
theorem quadInterp_def (x f : Fin 3 → ℝ) :
    quadInterp x f = Lagrange.interpolate Finset.univ x f := by rfl

/-- When the three nodes `x : Fin 3 → ℝ` are injective, `quadInterp x f` has degree at most `2`
(`paper.tex:748`). -/
theorem quadInterp_natDegree_le_two {x : Fin 3 → ℝ} (hx : Function.Injective x)
    (f : Fin 3 → ℝ) : (quadInterp x f).natDegree ≤ 2 := by
  rw [quadInterp_def, Polynomial.natDegree_le_iff_degree_le]
  have h := Lagrange.degree_interpolate_le (s := (Finset.univ : Finset (Fin 3))) f hx.injOn
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- `quadInterp x f` interpolates `f` at every node `x i` (`paper.tex:748`). -/
@[simp] theorem eval_quadInterp_node {x : Fin 3 → ℝ} (hx : Function.Injective x)
    (f : Fin 3 → ℝ) (i : Fin 3) :
    (quadInterp x f).eval (x i) = f i :=
  Lagrange.eval_interpolate_at_node f hx.injOn (Finset.mem_univ i)

/-- Approximate local lower velocity bound `(v_{\min})_j^{n+1}` (`paper.tex:766`,
`\eqref{eq:1745}`). -/
def approxLocalVMin (M : TempleLaw) (ε : ℝ) (x : Fin 3 → ℝ) (U : Fin 3 → ℝ × ℝ × ℝ) : ℝ :=
  max (sInf ((fun ξ ↦ (quadInterp x (fun i ↦ curvV M (U i))).eval ξ) '' Icc (x 0) (x 2)) - ε) 0

/-- Definitional expansion of `approxLocalVMin`. -/
theorem approxLocalVMin_def (M : TempleLaw) (ε : ℝ) (x : Fin 3 → ℝ)
    (U : Fin 3 → ℝ × ℝ × ℝ) :
    approxLocalVMin M ε x U =
      max (sInf ((fun ξ ↦ (quadInterp x (fun i ↦ curvV M (U i))).eval ξ) ''
        Icc (x 0) (x 2)) - ε) 0 := by rfl

/-- `approxLocalVMin` is always nonnegative (`paper.tex:766`). -/
lemma approxLocalVMin_nonneg (M : TempleLaw) (ε : ℝ) (x : Fin 3 → ℝ)
    (U : Fin 3 → ℝ × ℝ × ℝ) : 0 ≤ approxLocalVMin M ε x U :=
  le_max_right _ _

/-- Approximate local upper velocity bound `(v_{\max})_j^{n+1}` (`paper.tex:766`,
`\eqref{eq:1745}`). -/
def approxLocalVMax (M : TempleLaw) (ε : ℝ) (x : Fin 3 → ℝ) (U : Fin 3 → ℝ × ℝ × ℝ) : ℝ :=
  sSup ((fun ξ ↦ (quadInterp x (fun i ↦ curvV M (U i))).eval ξ) '' Icc (x 0) (x 2)) + ε

/-- Definitional expansion of `approxLocalVMax`. -/
theorem approxLocalVMax_def (M : TempleLaw) (ε : ℝ) (x : Fin 3 → ℝ)
    (U : Fin 3 → ℝ × ℝ × ℝ) :
    approxLocalVMax M ε x U =
      sSup ((fun ξ ↦ (quadInterp x (fun i ↦ curvV M (U i))).eval ξ) ''
        Icc (x 0) (x 2)) + ε := by rfl

/-- Approximate local lower Riemann-invariant bound `(k_{\min})_j^{n+1}` (`paper.tex:767`,
`\eqref{eq:1745}`). -/
def approxLocalKMin (ε : ℝ) (x : Fin 3 → ℝ) (U : Fin 3 → ℝ × ℝ × ℝ) : ℝ :=
  sInf ((fun ξ ↦ (quadInterp x (fun i ↦ curvK (U i))).eval ξ) '' Icc (x 0) (x 2)) - ε

/-- Definitional expansion of `approxLocalKMin`. -/
theorem approxLocalKMin_def (ε : ℝ) (x : Fin 3 → ℝ) (U : Fin 3 → ℝ × ℝ × ℝ) :
    approxLocalKMin ε x U =
      sInf ((fun ξ ↦ (quadInterp x (fun i ↦ curvK (U i))).eval ξ) ''
        Icc (x 0) (x 2)) - ε := by rfl

/-- Approximate local upper Riemann-invariant bound `(k_{\max})_j^{n+1}` (`paper.tex:767`,
`\eqref{eq:1745}`). -/
def approxLocalKMax (ε : ℝ) (x : Fin 3 → ℝ) (U : Fin 3 → ℝ × ℝ × ℝ) : ℝ :=
  sSup ((fun ξ ↦ (quadInterp x (fun i ↦ curvK (U i))).eval ξ) '' Icc (x 0) (x 2)) + ε

/-- Definitional expansion of `approxLocalKMax`. -/
theorem approxLocalKMax_def (ε : ℝ) (x : Fin 3 → ℝ) (U : Fin 3 → ℝ × ℝ × ℝ) :
    approxLocalKMax ε x U =
      sSup ((fun ξ ↦ (quadInterp x (fun i ↦ curvK (U i))).eval ξ) ''
        Icc (x 0) (x 2)) + ε := by rfl

/-- Approximate local invariant domain `\Omega_j^{n+1}` (`paper.tex:750-761`,
`\eqref{eq:1795}`). -/
def approxLocalDomain (M : TempleLaw) (ε : ℝ) (x : Fin 3 → ℝ)
    (U : Fin 3 → ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  omega M ε (approxLocalKMin ε x U) (approxLocalKMax ε x U)
    (approxLocalVMin M ε x U) (approxLocalVMax M ε x U)

/-- Definitional expansion of `approxLocalDomain`. -/
theorem approxLocalDomain_def (M : TempleLaw) (ε : ℝ) (x : Fin 3 → ℝ)
    (U : Fin 3 → ℝ × ℝ × ℝ) :
    approxLocalDomain M ε x U =
      omega M ε (approxLocalKMin ε x U) (approxLocalKMax ε x U)
        (approxLocalVMin M ε x U) (approxLocalVMax M ε x U) := by rfl

/-- Membership characterization for `approxLocalDomain`. -/
@[simp] lemma mem_approxLocalDomain_iff (M : TempleLaw) (ε : ℝ) (x : Fin 3 → ℝ)
    (U : Fin 3 → ℝ × ℝ × ℝ) (W : ℝ × ℝ × ℝ) :
    W ∈ approxLocalDomain M ε x U ↔
      ε < curvJ W ∧ curvPhi W ∈ Ioo 0 1 ∧
        curvK W ∈ Icc (approxLocalKMin ε x U) (approxLocalKMax ε x U) ∧
        curvV M W ∈ Icc (approxLocalVMin M ε x U) (approxLocalVMax M ε x U) := by
  rw [approxLocalDomain_def, mem_omega_iff]

private lemma sInf_eval_quadInterp_le {x : Fin 3 → ℝ} (hx : Function.Injective x)
    (hx01 : x 0 ≤ x 1) (hx12 : x 1 ≤ x 2) (f : Fin 3 → ℝ) :
    sInf ((fun ξ ↦ (quadInterp x f).eval ξ) '' Icc (x 0) (x 2)) ≤ f 1 := by
  have hBdd : BddBelow ((fun ξ ↦ (quadInterp x f).eval ξ) '' Icc (x 0) (x 2)) :=
    isCompact_Icc.bddBelow_image (quadInterp x f).continuous.continuousOn
  have hmem : f 1 ∈ (fun ξ ↦ (quadInterp x f).eval ξ) '' Icc (x 0) (x 2) :=
    ⟨x 1, ⟨hx01, hx12⟩, eval_quadInterp_node hx f 1⟩
  exact csInf_le hBdd hmem

private lemma le_sSup_eval_quadInterp {x : Fin 3 → ℝ} (hx : Function.Injective x)
    (hx01 : x 0 ≤ x 1) (hx12 : x 1 ≤ x 2) (f : Fin 3 → ℝ) :
    f 1 ≤ sSup ((fun ξ ↦ (quadInterp x f).eval ξ) '' Icc (x 0) (x 2)) := by
  have hBdd : BddAbove ((fun ξ ↦ (quadInterp x f).eval ξ) '' Icc (x 0) (x 2)) :=
    isCompact_Icc.bddAbove_image (quadInterp x f).continuous.continuousOn
  have hmem : f 1 ∈ (fun ξ ↦ (quadInterp x f).eval ξ) '' Icc (x 0) (x 2) :=
    ⟨x 1, ⟨hx01, hx12⟩, eval_quadInterp_node hx f 1⟩
  exact le_csSup hBdd hmem

/-- Under ordered injective stencil nodes `x 0 ≤ x 1 ≤ x 2` and non-negative velocity
`0 ≤ curvV M (U 1)`, the center state `U 1` belongs to `approxLocalDomain M ε x U` whenever
`ε < curvJ (U 1)` and `curvPhi (U 1) ∈ Ioo 0 1` (`paper.tex:799`). -/
theorem mem_approxLocalDomain_of_node (M : TempleLaw) {ε : ℝ} (hε : 0 ≤ ε)
    {x : Fin 3 → ℝ} (hx : Function.Injective x) (hx01 : x 0 ≤ x 1) (hx12 : x 1 ≤ x 2)
    (U : Fin 3 → ℝ × ℝ × ℝ) (hJ : ε < curvJ (U 1)) (hφ : curvPhi (U 1) ∈ Ioo 0 1)
    (hv : 0 ≤ curvV M (U 1)) :
    U 1 ∈ approxLocalDomain M ε x U := by
  rw [mem_approxLocalDomain_iff]
  have hkMin : approxLocalKMin ε x U ≤ curvK (U 1) := by
    rw [approxLocalKMin_def]
    linarith [sInf_eval_quadInterp_le hx hx01 hx12 (fun i ↦ curvK (U i))]
  have hkMax : curvK (U 1) ≤ approxLocalKMax ε x U := by
    rw [approxLocalKMax_def]
    linarith [le_sSup_eval_quadInterp hx hx01 hx12 (fun i ↦ curvK (U i))]
  have hvMin : approxLocalVMin M ε x U ≤ curvV M (U 1) := by
    rw [approxLocalVMin_def]
    refine max_le ?_ hv
    linarith [sInf_eval_quadInterp_le hx hx01 hx12 (fun i ↦ curvV M (U i))]
  have hvMax : curvV M (U 1) ≤ approxLocalVMax M ε x U := by
    rw [approxLocalVMax_def]
    linarith [le_sSup_eval_quadInterp hx hx01 hx12 (fun i ↦ curvV M (U i))]
  exact ⟨hJ, hφ, ⟨hkMin, hkMax⟩, ⟨hvMin, hvMax⟩⟩

/-- Convenience corollary of `mem_approxLocalDomain_of_node` from `U 1 ∈ omega1 ε kMin kMax`. -/
theorem mem_approxLocalDomain_of_mem_omega1 (M : TempleLaw) {ε kMin kMax : ℝ} (hε : 0 ≤ ε)
    {x : Fin 3 → ℝ} (hx : Function.Injective x) (hx01 : x 0 ≤ x 1) (hx12 : x 1 ≤ x 2)
    (U : Fin 3 → ℝ × ℝ × ℝ) (hU : U 1 ∈ omega1 ε kMin kMax) (hv : 0 ≤ curvV M (U 1)) :
    U 1 ∈ approxLocalDomain M ε x U := by
  rw [mem_omega1_iff] at hU
  exact mem_approxLocalDomain_of_node M hε hx hx01 hx12 U hU.1 hU.2.1 hv

/-- Approximate initial global invariant domain `\Omega^1 = \bigcup_j \Omega_j^1`
(`paper.tex:775`). -/
def approxGlobalDomainInit {ι : Type*} (Ω : ι → Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  ⋃ j, Ω j

/-- Definitional expansion of `approxGlobalDomainInit`. -/
theorem approxGlobalDomainInit_def {ι : Type*} (Ω : ι → Set (ℝ × ℝ × ℝ)) :
    approxGlobalDomainInit Ω = ⋃ j, Ω j := by rfl

/-- Membership characterization for `approxGlobalDomainInit`. -/
@[simp] lemma mem_approxGlobalDomainInit_iff {ι : Type*} (Ω : ι → Set (ℝ × ℝ × ℝ))
    (W : ℝ × ℝ × ℝ) :
    W ∈ approxGlobalDomainInit Ω ↔ ∃ j, W ∈ Ω j := by
  simp [approxGlobalDomainInit]

/-- Approximate global invariant domain time-level update `\Omega^{n+1} = \Omega^n \cup
\Omega_1^{n+1} \cup \Omega_{N_\xi}^{n+1}` (`paper.tex:782`, `\eqref{764}`). -/
def approxGlobalDomainUpdate (ΩPrev ΩLeft ΩRight : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  ΩPrev ∪ ΩLeft ∪ ΩRight

/-- Definitional expansion of `approxGlobalDomainUpdate`. -/
theorem approxGlobalDomainUpdate_def (ΩPrev ΩLeft ΩRight : Set (ℝ × ℝ × ℝ)) :
    approxGlobalDomainUpdate ΩPrev ΩLeft ΩRight = ΩPrev ∪ ΩLeft ∪ ΩRight := by rfl

/-- Membership characterization for `approxGlobalDomainUpdate`. -/
@[simp] lemma mem_approxGlobalDomainUpdate_iff (ΩPrev ΩLeft ΩRight : Set (ℝ × ℝ × ℝ))
    (W : ℝ × ℝ × ℝ) :
    W ∈ approxGlobalDomainUpdate ΩPrev ΩLeft ΩRight ↔
      W ∈ ΩPrev ∨ W ∈ ΩLeft ∨ W ∈ ΩRight := by
  simp [approxGlobalDomainUpdate, or_assoc]

/-- Each boundary approximate local domain is contained in `approxGlobalDomainUpdate`
(`paper.tex:780-784`, `\eqref{764}`). -/
theorem approxLocalDomain_subset_approxGlobalDomainUpdate (M : TempleLaw) (ε : ℝ)
    (xL xR : Fin 3 → ℝ) (UL UR : Fin 3 → ℝ × ℝ × ℝ) (ΩPrev : Set (ℝ × ℝ × ℝ)) :
    approxLocalDomain M ε xL UL ⊆
        approxGlobalDomainUpdate ΩPrev
          (approxLocalDomain M ε xL UL) (approxLocalDomain M ε xR UR) ∧
      approxLocalDomain M ε xR UR ⊆
        approxGlobalDomainUpdate ΩPrev
          (approxLocalDomain M ε xL UL) (approxLocalDomain M ε xR UR) := by
  refine ⟨?_, ?_⟩
  · intro W hW; exact Or.inl (Or.inr hW)
  · intro W hW; exact Or.inr hW

/-! ### 3. Level-Set Functions `h(U; s)`, Counterexamples, and Convexity Repairs -/

/-- Level-set function `h(U; s) = Jy - Jφ(s + p(Jφ / J))` for the ARZ model
(`paper.tex:805`). -/
def hFunARZ (vRef γ : ℝ) (U : ℝ × ℝ × ℝ) (s : ℝ) : ℝ :=
  U.2.1 - U.1 * (s + arzPressure vRef γ (curvPhi U))

/-- Definitional expansion of `hFunARZ`. -/
theorem hFunARZ_def (vRef γ : ℝ) (U : ℝ × ℝ × ℝ) (s : ℝ) :
    hFunARZ vRef γ U s = U.2.1 - U.1 * (s + arzPressure vRef γ (curvPhi U)) := by rfl

/-- Evaluation formula for `hFunARZ`. -/
@[simp, grind =] lemma hFunARZ_apply (vRef γ : ℝ) (U : ℝ × ℝ × ℝ) (s : ℝ) :
    hFunARZ vRef γ U s = U.2.1 - U.1 * (s + arzPressure vRef γ (curvPhi U)) := by rfl

/-- Level-set function `h(U; s) = (Jy) p(Jφ / J) - (Jφ) s` for the sedimentation model
(`paper.tex:806`). -/
def hFunSed (U : ℝ × ℝ × ℝ) (s : ℝ) : ℝ :=
  U.2.1 * sedimentationPressure (curvPhi U) - U.1 * s

/-- Definitional expansion of `hFunSed`. -/
theorem hFunSed_def (U : ℝ × ℝ × ℝ) (s : ℝ) :
    hFunSed U s = U.2.1 * sedimentationPressure (curvPhi U) - U.1 * s := by rfl

/-- Evaluation formula for `hFunSed`. -/
@[simp, grind =] lemma hFunSed_apply (U : ℝ × ℝ × ℝ) (s : ℝ) :
    hFunSed U s = U.2.1 * sedimentationPressure (curvPhi U) - U.1 * s := by rfl

private lemma fst_pos_of_J_phi {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : 0 < curvPhi U) :
    0 < U.1 := by
  rw [curvPhi_def] at hφ
  rw [curvJ_def] at hJ
  exact (div_pos_iff_of_pos_right hJ).mp hφ

private lemma hFunARZ_eq_mul_sub_arzPos {vRef γ : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ)
    {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : 0 < curvPhi U) (s : ℝ) :
    hFunARZ vRef γ U s = U.1 * (curvV (arzPosLaw vRef γ hvRef hγ) U - s) := by
  have hU1 : U.1 ≠ 0 := (fst_pos_of_J_phi hJ hφ).ne'
  rw [curvJ_def] at hJ
  have hU3 : U.2.2 ≠ 0 := hJ.ne'
  rw [hFunARZ_def, curvV_def, arzPosLaw_vFn, curvPhi_def, curvY_def,
    arzPressure_of_ne_zero vRef hγ.ne']
  field_simp [hU1, hU3]
  ring

private lemma hFunARZ_eq_mul_sub_arzZero {vRef : ℝ} (hvRef : 0 < vRef)
    {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : 0 < curvPhi U) (s : ℝ) :
    hFunARZ vRef 0 U s = U.1 * (curvV (arzZeroLaw vRef hvRef) U - s) := by
  have hU1 : U.1 ≠ 0 := (fst_pos_of_J_phi hJ hφ).ne'
  rw [curvJ_def] at hJ
  have hU3 : U.2.2 ≠ 0 := hJ.ne'
  rw [hFunARZ_def, curvV_def, arzZeroLaw_vFn, curvPhi_def, curvY_def, arzPressure_zero]
  field_simp [hU1, hU3]
  ring

private lemma hFunSed_eq_mul_sub {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : 0 < curvPhi U)
    (s : ℝ) :
    hFunSed U s = U.1 * (curvV sedimentationLaw U - s) := by
  have hU1 : U.1 ≠ 0 := (fst_pos_of_J_phi hJ hφ).ne'
  rw [curvJ_def] at hJ
  have hU3 : U.2.2 ≠ 0 := hJ.ne'
  rw [hFunSed_def, curvV_def, sedimentationLaw_vFn, sedimentationPressure_apply, curvPhi_def,
    curvY_def]
  field_simp [hU1, hU3]

private lemma mul_nonpos_iff_of_pos_left_aux {a b : ℝ} (ha : 0 < a) : a * b ≤ 0 ↔ b ≤ 0 := by
  constructor <;> intro h
  · nlinarith
  · exact mul_nonpos_of_nonneg_of_nonpos ha.le h

/-- Equivalence `0 ≤ hFunARZ vRef γ U s ↔ s ≤ curvK U - arzPressure vRef γ (curvPhi U)`
for `0 < curvJ U` and `0 < curvPhi U`. -/
lemma hFunARZ_nonneg_iff (vRef γ : ℝ) {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U)
    (hφ : 0 < curvPhi U) (s : ℝ) :
    0 ≤ hFunARZ vRef γ U s ↔ s ≤ curvK U - arzPressure vRef γ (curvPhi U) := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ
  have heq : hFunARZ vRef γ U s = U.1 * ((curvK U - arzPressure vRef γ (curvPhi U)) - s) := by
    rw [hFunARZ_def, curvK_def]
    field_simp [hU1.ne']
    ring
  rw [heq, mul_nonneg_iff_of_pos_left hU1, sub_nonneg]

/-- Equivalence `hFunARZ vRef γ U s ≤ 0 ↔ curvK U - arzPressure vRef γ (curvPhi U) ≤ s`
for `0 < curvJ U` and `0 < curvPhi U`. -/
lemma hFunARZ_nonpos_iff (vRef γ : ℝ) {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U)
    (hφ : 0 < curvPhi U) (s : ℝ) :
    hFunARZ vRef γ U s ≤ 0 ↔ curvK U - arzPressure vRef γ (curvPhi U) ≤ s := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ
  have heq : hFunARZ vRef γ U s = U.1 * ((curvK U - arzPressure vRef γ (curvPhi U)) - s) := by
    rw [hFunARZ_def, curvK_def]
    field_simp [hU1.ne']
    ring
  rw [heq, mul_nonpos_iff_of_pos_left_aux hU1, sub_nonpos]

/-- Equivalence `hFunARZ vRef γ U s = 0 ↔ curvK U - arzPressure vRef γ (curvPhi U) = s`
for `0 < curvJ U` and `0 < curvPhi U` (`paper.tex:810`). -/
lemma hFunARZ_eq_zero_iff (vRef γ : ℝ) {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U)
    (hφ : 0 < curvPhi U) (s : ℝ) :
    hFunARZ vRef γ U s = 0 ↔ curvK U - arzPressure vRef γ (curvPhi U) = s := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ
  have heq : hFunARZ vRef γ U s = U.1 * ((curvK U - arzPressure vRef γ (curvPhi U)) - s) := by
    rw [hFunARZ_def, curvK_def]
    field_simp [hU1.ne']
    ring
  rw [heq, mul_eq_zero, or_iff_right hU1.ne', sub_eq_zero]

/-- For `arzPosLaw` (`γ > 0`), `0 ≤ hFunARZ vRef γ U s ↔ s ≤ curvV (arzPosLaw ...) U`. -/
lemma hFunARZPos_nonneg_iff {vRef γ : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ)
    {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : 0 < curvPhi U) (s : ℝ) :
    0 ≤ hFunARZ vRef γ U s ↔ s ≤ curvV (arzPosLaw vRef γ hvRef hγ) U := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ
  rw [hFunARZ_eq_mul_sub_arzPos hvRef hγ hJ hφ, mul_nonneg_iff_of_pos_left hU1, sub_nonneg]

/-- For `arzPosLaw` (`γ > 0`), `hFunARZ vRef γ U s ≤ 0 ↔ curvV (arzPosLaw ...) U ≤ s`. -/
lemma hFunARZPos_nonpos_iff {vRef γ : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ)
    {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : 0 < curvPhi U) (s : ℝ) :
    hFunARZ vRef γ U s ≤ 0 ↔ curvV (arzPosLaw vRef γ hvRef hγ) U ≤ s := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ
  rw [hFunARZ_eq_mul_sub_arzPos hvRef hγ hJ hφ, mul_nonpos_iff_of_pos_left_aux hU1, sub_nonpos]

/-- For `arzPosLaw` (`γ > 0`), `hFunARZ vRef γ U s = 0 ↔ curvV (arzPosLaw ...) U = s`. -/
lemma hFunARZPos_eq_zero_iff {vRef γ : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ)
    {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : 0 < curvPhi U) (s : ℝ) :
    hFunARZ vRef γ U s = 0 ↔ curvV (arzPosLaw vRef γ hvRef hγ) U = s := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ
  rw [hFunARZ_eq_mul_sub_arzPos hvRef hγ hJ hφ, mul_eq_zero, or_iff_right hU1.ne', sub_eq_zero]

/-- For `arzZeroLaw` (`γ = 0`), `0 ≤ hFunARZ vRef 0 U s ↔ s ≤ curvV (arzZeroLaw ...) U`. -/
lemma hFunARZZero_nonneg_iff {vRef : ℝ} (hvRef : 0 < vRef)
    {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : 0 < curvPhi U) (s : ℝ) :
    0 ≤ hFunARZ vRef 0 U s ↔ s ≤ curvV (arzZeroLaw vRef hvRef) U := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ
  rw [hFunARZ_eq_mul_sub_arzZero hvRef hJ hφ, mul_nonneg_iff_of_pos_left hU1, sub_nonneg]

/-- For `arzZeroLaw` (`γ = 0`), `hFunARZ vRef 0 U s ≤ 0 ↔ curvV (arzZeroLaw ...) U ≤ s`. -/
lemma hFunARZZero_nonpos_iff {vRef : ℝ} (hvRef : 0 < vRef)
    {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : 0 < curvPhi U) (s : ℝ) :
    hFunARZ vRef 0 U s ≤ 0 ↔ curvV (arzZeroLaw vRef hvRef) U ≤ s := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ
  rw [hFunARZ_eq_mul_sub_arzZero hvRef hJ hφ, mul_nonpos_iff_of_pos_left_aux hU1, sub_nonpos]

/-- For `arzZeroLaw` (`γ = 0`), `hFunARZ vRef 0 U s = 0 ↔ curvV (arzZeroLaw ...) U = s`. -/
lemma hFunARZZero_eq_zero_iff {vRef : ℝ} (hvRef : 0 < vRef)
    {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : 0 < curvPhi U) (s : ℝ) :
    hFunARZ vRef 0 U s = 0 ↔ curvV (arzZeroLaw vRef hvRef) U = s := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ
  rw [hFunARZ_eq_mul_sub_arzZero hvRef hJ hφ, mul_eq_zero, or_iff_right hU1.ne', sub_eq_zero]

/-- For `sedimentationLaw` on `0 < curvJ U` and `curvPhi U ∈ Ioo 0 1`,
`0 ≤ hFunSed U s ↔ s ≤ curvV sedimentationLaw U`. -/
lemma hFunSed_nonneg_iff {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : curvPhi U ∈ Ioo 0 1)
    (s : ℝ) :
    0 ≤ hFunSed U s ↔ s ≤ curvV sedimentationLaw U := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ.1
  rw [hFunSed_eq_mul_sub hJ hφ.1, mul_nonneg_iff_of_pos_left hU1, sub_nonneg]

/-- For `sedimentationLaw` on `0 < curvJ U` and `curvPhi U ∈ Ioo 0 1`,
`hFunSed U s ≤ 0 ↔ curvV sedimentationLaw U ≤ s`. -/
lemma hFunSed_nonpos_iff {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : curvPhi U ∈ Ioo 0 1)
    (s : ℝ) :
    hFunSed U s ≤ 0 ↔ curvV sedimentationLaw U ≤ s := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ.1
  rw [hFunSed_eq_mul_sub hJ hφ.1, mul_nonpos_iff_of_pos_left_aux hU1, sub_nonpos]

/-- For `sedimentationLaw` on `0 < curvJ U` and `curvPhi U ∈ Ioo 0 1`,
`hFunSed U s = 0 ↔ curvV sedimentationLaw U = s` (`paper.tex:810`). -/
lemma hFunSed_eq_zero_iff {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : curvPhi U ∈ Ioo 0 1)
    (s : ℝ) :
    hFunSed U s = 0 ↔ curvV sedimentationLaw U = s := by
  have hU1 : 0 < U.1 := fst_pos_of_J_phi hJ hφ.1
  rw [hFunSed_eq_mul_sub hJ hφ.1, mul_eq_zero, or_iff_right hU1.ne', sub_eq_zero]

private def projPhiJ : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun U := (U.1, U.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma convex_curvDomain {S : Set ℝ} (hS : Convex ℝ S) {ε : ℝ} (hε : 0 ≤ ε) :
    Convex ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ S} := by
  have hCone : Convex ℝ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ S} := by
    have hpre : Convex ℝ (projPhiJ ⁻¹' {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S}) :=
      (TauCeti.convex_openCone hS).linear_preimage projPhiJ
    have heq :
        {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ S} =
          projPhiJ ⁻¹' {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S} := by
      ext U
      simp [projPhiJ, curvJ_def, curvPhi_def, smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    exact hpre
  have hHalf : Convex ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U} := by
    intro U₁ hU₁ U₂ hU₂ a b ha hb hab
    simp only [mem_ofPred_eq, curvJ_def, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hU₁ hU₂ ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hU₂
    · rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        simpa [ha1] using hU₁
      · nlinarith
  have hinter :
      {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ S} =
        {U : ℝ × ℝ × ℝ | ε < curvJ U} ∩
          {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ S} := by
    ext U
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hε.trans_lt h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hinter]
  exact hHalf.inter hCone

private lemma concaveOn_sub_realPerspective {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f) :
    ConcaveOn ℝ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ S}
      (fun U ↦ U.2.1 - TauCeti.realPerspective f (U.1, U.2.2)) := by
  have heq :
      {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ S} =
        projPhiJ ⁻¹' {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S} := by
    ext U
    simp [projPhiJ, curvJ_def, curvPhi_def, smul_eq_mul, div_eq_inv_mul]
  have hPersp := TauCeti.convexOn_realPerspective hf
  have hComp :
      ConvexOn ℝ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ S}
        (fun U ↦ TauCeti.realPerspective f (U.1, U.2.2)) := by
    rw [heq]
    exact hPersp.comp_linearMap projPhiJ
  have hLin :
      ConcaveOn ℝ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ S}
        (fun U : ℝ × ℝ × ℝ ↦ U.2.1) :=
    ⟨hComp.1, fun _ _ _ _ a b _ _ _ ↦ by
      simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rfl⟩
  refine (hLin.add hComp.neg).congr fun U _ ↦ ?_
  simp [sub_eq_add_neg]

private lemma convex_sub_realPerspective_superlevel {S : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ S f) {ε : ℝ} (hε : 0 ≤ ε) :
    Convex ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ S ∧
      0 ≤ U.2.1 - TauCeti.realPerspective f (U.1, U.2.2)} := by
  have hsub : {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ S} ⊆
      {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ S} :=
    fun _ h ↦ ⟨hε.trans_lt h.1, h.2⟩
  have hconc := (concaveOn_sub_realPerspective hf).subset hsub (convex_curvDomain hf.1 hε)
  have heq :
      {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ S ∧
        0 ≤ U.2.1 - TauCeti.realPerspective f (U.1, U.2.2)} =
      {U ∈ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ S} |
        0 ≤ U.2.1 - TauCeti.realPerspective f (U.1, U.2.2)} := by
    ext U; simp [and_assoc]
  rw [heq]
  exact hconc.convex_ge 0

private lemma convexOn_linear_add {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f) (s : ℝ) :
    ConvexOn ℝ S (fun φ ↦ s * φ + f φ) := by
  have hlin : ConvexOn ℝ S (fun φ : ℝ ↦ s * φ) :=
    ⟨hf.1, fun _ _ _ _ _ _ _ _ _ ↦ by ring_nf; rfl⟩
  exact hlin.add hf

private lemma convexOn_arzPos_yFn {vRef γ : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ) (s : ℝ) :
    ConvexOn ℝ (Ioi 0) (fun φ ↦ φ * (s + (vRef / γ) * φ ^ γ)) := by
  have hbase : ConvexOn ℝ (Ioi 0) (fun φ : ℝ ↦ φ ^ (γ + 1)) :=
    (strictConvexOn_rpow (by linarith : 1 < γ + 1)).convexOn.subset
      Ioi_subset_Ici_self (convex_Ioi 0)
  have hsc := convexOn_linear_add (hbase.smul (div_nonneg hvRef.le hγ.le)) s
  refine hsc.congr fun φ hφ ↦ ?_
  dsimp only [smul_eq_mul]
  rw [Real.rpow_add_one (ne_of_gt hφ)]
  ring

private lemma convexOn_arzZero_yFn {vRef : ℝ} (hvRef : 0 < vRef) (s : ℝ) :
    ConvexOn ℝ (Ioi 0) (fun φ ↦ φ * (s + vRef * Real.log φ)) := by
  have hlog : StrictConvexOn ℝ (Ioi 0) (fun φ : ℝ ↦ φ * Real.log φ) := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) ?_ ?_
    · exact continuousOn_id.mul (Real.continuousOn_log.mono fun _ h ↦ ne_of_gt h)
    · rw [interior_Ioi]
      intro x hx y hy hxy
      have hdx : HasDerivAt (fun φ : ℝ ↦ φ * Real.log φ) (Real.log x + 1) x := by
        have h : HasDerivAt (fun φ : ℝ ↦ id φ * Real.log φ) (1 * Real.log x + x * x⁻¹) x :=
          (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hx))
        simpa [id_eq, mul_inv_cancel₀ (ne_of_gt hx), add_comm] using h
      have hdy : HasDerivAt (fun φ : ℝ ↦ φ * Real.log φ) (Real.log y + 1) y := by
        have h : HasDerivAt (fun φ : ℝ ↦ id φ * Real.log φ) (1 * Real.log y + y * y⁻¹) y :=
          (hasDerivAt_id y).mul (Real.hasDerivAt_log (ne_of_gt hy))
        simpa [id_eq, mul_inv_cancel₀ (ne_of_gt hy), add_comm] using h
      rw [hdx.deriv, hdy.deriv]
      linarith [Real.log_lt_log hx hxy]
  have hsc := convexOn_linear_add (hlog.convexOn.smul hvRef.le) s
  refine hsc.congr fun φ _ ↦ ?_
  dsimp only [smul_eq_mul]
  ring

private lemma convexOn_sed_yFn {s : ℝ} (hs : 0 ≤ s) :
    ConvexOn ℝ (Ioo 0 1) (fun φ ↦ φ * s / (1 - φ) ^ 2) := by
  have hbase : StrictConvexOn ℝ (Ioo 0 1) (fun φ : ℝ ↦ φ / (1 - φ) ^ 2) := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1) ?_ ?_
    · refine continuousOn_id.div ((continuousOn_const.sub continuousOn_id).pow 2) fun x hx ↦ ?_
      exact pow_ne_zero 2 (sub_pos.mpr hx.2).ne'
    · rw [interior_Ioo]
      intro x hx y hy hxy
      have hd : ∀ z ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun φ : ℝ ↦ φ / (1 - φ) ^ 2) ((1 + z) / (1 - z) ^ 3) z := by
        intro z hz
        have hz1 : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
        have hsub : HasDerivAt (fun φ : ℝ ↦ (1 : ℝ) - φ) (-1) z := by
          simpa [sub_eq_add_neg] using ((hasDerivAt_id z).neg.const_add (1 : ℝ))
        have hq := (hasDerivAt_id z).div (hsub.pow 2) (pow_ne_zero 2 hz1)
        refine (hq.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
        dsimp only [id_eq, Pi.div_apply, Pi.pow_apply]
        field_simp [hz1]
        ring
      rw [(hd x hx).deriv, (hd y hy).deriv,
        div_lt_div_iff₀ (pow_pos (sub_pos.mpr hx.2) 3) (pow_pos (sub_pos.mpr hy.2) 3)]
      have h1 : 1 + x < 1 + y := by linarith
      have h2 : (1 - y) ^ 3 < (1 - x) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (sub_pos.mpr hy.2).le (by decide)
      have hp1 : 0 < 1 + x := by linarith [hx.1]
      have hp2 : 0 < (1 - y) ^ 3 := pow_pos (sub_pos.mpr hy.2) 3
      nlinarith
  refine (hbase.convexOn.smul hs).congr fun φ _ ↦ ?_
  dsimp only [smul_eq_mul]
  ring

/-- For the ARZ model with `γ > 0`, `hFunARZ vRef γ · s` is concave on
`{U | 0 < curvJ U ∧ curvPhi U ∈ Ioi 0}` for every `s : ℝ` (`paper.tex:810`). -/
theorem concaveOn_hFunARZPos {vRef γ : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ) (s : ℝ) :
    ConcaveOn ℝ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioi 0}
      (fun U ↦ hFunARZ vRef γ U s) := by
  refine (concaveOn_sub_realPerspective (convexOn_arzPos_yFn hvRef hγ s)).congr fun U hU ↦ ?_
  have hJ : 0 < curvJ U := hU.1
  rw [curvJ_def] at hJ
  dsimp only
  rw [TauCeti.realPerspective_of_pos _ (p := (U.1, U.2.2)) hJ, hFunARZ_def, smul_eq_mul,
    inv_mul_eq_div, arzPressure_of_ne_zero vRef hγ.ne', curvPhi_def]
  field_simp [hJ.ne']

/-- For the ARZ model with `γ = 0`, `hFunARZ vRef 0 · s` is concave on
`{U | 0 < curvJ U ∧ curvPhi U ∈ Ioi 0}` for every `s : ℝ` (`paper.tex:810`). -/
theorem concaveOn_hFunARZZero {vRef : ℝ} (hvRef : 0 < vRef) (s : ℝ) :
    ConcaveOn ℝ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioi 0}
      (fun U ↦ hFunARZ vRef 0 U s) := by
  refine (concaveOn_sub_realPerspective (convexOn_arzZero_yFn hvRef s)).congr fun U hU ↦ ?_
  have hJ : 0 < curvJ U := hU.1
  rw [curvJ_def] at hJ
  dsimp only
  rw [TauCeti.realPerspective_of_pos _ (p := (U.1, U.2.2)) hJ, hFunARZ_def, smul_eq_mul,
    inv_mul_eq_div, arzPressure_zero, curvPhi_def]
  field_simp [hJ.ne']

/-- Quasiconcavity of `hFunARZ vRef γ · s` for `γ > 0` and `0 ≤ ε`. -/
theorem quasiconcaveOn_hFunARZPos {vRef γ ε : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ)
    (hε : 0 ≤ ε) (s : ℝ) :
    QuasiconcaveOn ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0}
      (fun U ↦ hFunARZ vRef γ U s) := by
  have hsub : {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0} ⊆
      {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioi 0} :=
    fun _ h ↦ ⟨hε.trans_lt h.1, h.2⟩
  exact ((concaveOn_hFunARZPos hvRef hγ s).subset hsub
    (convex_curvDomain (convex_Ioi 0) hε)).quasiconcaveOn

/-- Quasiconcavity of `hFunARZ vRef 0 · s` for `γ = 0` and `0 ≤ ε`. -/
theorem quasiconcaveOn_hFunARZZero {vRef ε : ℝ} (hvRef : 0 < vRef) (hε : 0 ≤ ε) (s : ℝ) :
    QuasiconcaveOn ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0}
      (fun U ↦ hFunARZ vRef 0 U s) := by
  have hsub : {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0} ⊆
      {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioi 0} :=
    fun _ h ↦ ⟨hε.trans_lt h.1, h.2⟩
  exact ((concaveOn_hFunARZZero hvRef s).subset hsub
    (convex_curvDomain (convex_Ioi 0) hε)).quasiconcaveOn

/-- Convexity of the zero superlevel `{U | ε < curvJ U ∧ curvPhi U ∈ Ioi 0 ∧ 0 ≤ hFunARZ ...}`
for the ARZ model with `γ > 0` (`paper.tex:810, 896`). -/
theorem convex_superlevel_hFunARZPos {vRef γ ε : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ)
    (hε : 0 ≤ ε) (s : ℝ) :
    Convex ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0 ∧ 0 ≤ hFunARZ vRef γ U s} := by
  have hsub : {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0} ⊆
      {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioi 0} :=
    fun _ h ↦ ⟨hε.trans_lt h.1, h.2⟩
  have heq :
      {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0 ∧ 0 ≤ hFunARZ vRef γ U s} =
        {U ∈ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0} | 0 ≤ hFunARZ vRef γ U s} := by
    ext U; simp [and_assoc]
  rw [heq]
  exact ((concaveOn_hFunARZPos hvRef hγ s).subset hsub
    (convex_curvDomain (convex_Ioi 0) hε)).convex_ge 0

/-- Convexity of the zero superlevel `{U | ε < curvJ U ∧ curvPhi U ∈ Ioi 0 ∧ 0 ≤ hFunARZ ...}`
for the ARZ model with `γ = 0` (`paper.tex:810, 896`). -/
theorem convex_superlevel_hFunARZZero {vRef ε : ℝ} (hvRef : 0 < vRef) (hε : 0 ≤ ε) (s : ℝ) :
    Convex ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0 ∧ 0 ≤ hFunARZ vRef 0 U s} := by
  have hsub : {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0} ⊆
      {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioi 0} :=
    fun _ h ↦ ⟨hε.trans_lt h.1, h.2⟩
  have heq :
      {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0 ∧ 0 ≤ hFunARZ vRef 0 U s} =
        {U ∈ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0} | 0 ≤ hFunARZ vRef 0 U s} := by
    ext U; simp [and_assoc]
  rw [heq]
  exact ((concaveOn_hFunARZZero hvRef s).subset hsub
    (convex_curvDomain (convex_Ioi 0) hε)).convex_ge 0

/-- Quasiconcavity of `curvV (arzPosLaw ...)` on `{U | ε < curvJ U ∧ curvPhi U ∈ Ioi 0}`. -/
theorem quasiconcaveOn_curvV_arzPos {vRef γ ε : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ)
    (hε : 0 ≤ ε) :
    QuasiconcaveOn ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0}
      (curvV (arzPosLaw vRef γ hvRef hγ)) := by
  intro r
  have heq :
      {U ∈ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0} |
          r ≤ curvV (arzPosLaw vRef γ hvRef hγ) U} =
        {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0 ∧ 0 ≤ hFunARZ vRef γ U r} := by
    ext U
    simp only [mem_ofPred_eq, and_assoc]
    refine and_congr_right fun hJ ↦ and_congr_right fun hφ ↦ ?_
    exact (hFunARZPos_nonneg_iff hvRef hγ (hε.trans_lt hJ) hφ r).symm
  rw [heq]
  exact convex_superlevel_hFunARZPos hvRef hγ hε r

/-- Quasiconcavity of `curvV (arzZeroLaw ...)` on `{U | ε < curvJ U ∧ curvPhi U ∈ Ioi 0}`. -/
theorem quasiconcaveOn_curvV_arzZero {vRef ε : ℝ} (hvRef : 0 < vRef) (hε : 0 ≤ ε) :
    QuasiconcaveOn ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0}
      (curvV (arzZeroLaw vRef hvRef)) := by
  intro r
  have heq :
      {U ∈ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0} |
          r ≤ curvV (arzZeroLaw vRef hvRef) U} =
        {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioi 0 ∧ 0 ≤ hFunARZ vRef 0 U r} := by
    ext U
    simp only [mem_ofPred_eq, and_assoc]
    refine and_congr_right fun hJ ↦ and_congr_right fun hφ ↦ ?_
    exact (hFunARZZero_nonneg_iff hvRef (hε.trans_lt hJ) hφ r).symm
  rw [heq]
  exact convex_superlevel_hFunARZZero hvRef hε r

/-- Counterexample refuting concavity of `hFunSed · 0` on
`{U | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1}` (`paper.tex:810`): at `U₀ = (0.2, 1.0, 1)` and
`U₁ = (0.8, 0.2, 1)`, the midpoint `(0.5, 0.6, 1)` satisfies `hFunSed = 0.15 < 0.324`. -/
theorem not_concaveOn_hFunSed :
    ¬ ConcaveOn ℝ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1}
      (fun U ↦ hFunSed U 0) := by
  intro hConc
  let U₀ : ℝ × ℝ × ℝ := (1 / 5, 1, 1)
  let U₁ : ℝ × ℝ × ℝ := (4 / 5, 1 / 5, 1)
  have hU₀ : U₀ ∈ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1} := by
    simp only [U₀, mem_ofPred_eq, curvJ_mk, curvPhi_mk, mem_Ioo]
    norm_num
  have hU₁ : U₁ ∈ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1} := by
    simp only [U₁, mem_ofPred_eq, curvJ_mk, curvPhi_mk, mem_Ioo]
    norm_num
  have hineq := hConc.2 hU₀ hU₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [U₀, U₁, hFunSed_apply, sedimentationPressure_apply, curvPhi_mk, smul_eq_mul,
    Prod.smul_mk, Prod.mk_add_mk] at hineq
  norm_num at hineq

/-- Counterexample refuting `QuasiconcaveOn` for `hFunSed · 0` even on nonnegative-velocity
states `{U | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ curvY U}` (`paper.tex:810`): at level
`r = 1`, `U₀ = (1, 4, 2)` and `U₁ = (6, 16, 8)` satisfy `hFunSed = 1`, while their midpoint
`(7/2, 10, 5)` satisfies `hFunSed = 9/10 < 1`. -/
theorem not_quasiconcaveOn_hFunSed :
    ¬ QuasiconcaveOn ℝ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ curvY U}
      (fun U ↦ hFunSed U 0) := by
  intro hQc
  let U₀ : ℝ × ℝ × ℝ := (1, 4, 2)
  let U₁ : ℝ × ℝ × ℝ := (6, 16, 8)
  have hU₀ : U₀ ∈ {U ∈ {U : ℝ × ℝ × ℝ |
      0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ curvY U} | 1 ≤ hFunSed U 0} := by
    simp only [U₀, mem_ofPred_eq, curvJ_mk, curvPhi_mk, curvY_mk, hFunSed_apply,
      sedimentationPressure_apply, mem_Ioo]
    norm_num
  have hU₁ : U₁ ∈ {U ∈ {U : ℝ × ℝ × ℝ |
      0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ curvY U} | 1 ≤ hFunSed U 0} := by
    simp only [U₁, mem_ofPred_eq, curvJ_mk, curvPhi_mk, curvY_mk, hFunSed_apply,
      sedimentationPressure_apply, mem_Ioo]
    norm_num
  have hmid := (hQc 1) hU₀ hU₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [U₀, U₁, mem_ofPred_eq, hFunSed_apply, sedimentationPressure_apply, curvPhi_mk,
    Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hmid
  norm_num at hmid

/-- Sharp superlevel-convexity repair for sedimentation (`paper.tex:810, 896`): for every
`ε ≥ 0` and `s ≥ 0`, `{U | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U s}` is convex. -/
theorem convex_superlevel_hFunSed {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) :
    Convex ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U s} := by
  have heq :
      {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U s} =
        {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧
          0 ≤ U.2.1 - TauCeti.realPerspective (fun φ ↦ φ * s / (1 - φ) ^ 2) (U.1, U.2.2)} := by
    ext U
    simp only [mem_ofPred_eq]
    refine and_congr_right fun hJ ↦ and_congr_right fun hφ ↦ ?_
    have hJpos : 0 < curvJ U := hε.trans_lt hJ
    rw [curvJ_def] at hJpos
    rw [TauCeti.realPerspective_of_pos _ (p := (U.1, U.2.2)) hJpos, hFunSed_def,
      sedimentationPressure_apply, curvPhi_def, smul_eq_mul, inv_mul_eq_div, sub_nonneg,
      sub_nonneg]
    have h1 : 0 < 1 - U.1 / U.2.2 := sub_pos.mpr (by simpa [curvPhi_def] using hφ.2)
    have hsq : 0 < (1 - U.1 / U.2.2) ^ 2 := pow_pos h1 2
    constructor <;> intro h
    · calc
        U.2.2 * ((U.1 / U.2.2) * s / (1 - U.1 / U.2.2) ^ 2) =
            U.1 * s / (1 - U.1 / U.2.2) ^ 2 := by
          field_simp [hJpos.ne', h1.ne']
        _ ≤ U.2.1 := (div_le_iff₀ hsq).mpr h
    · have h' : U.1 * s / (1 - U.1 / U.2.2) ^ 2 ≤ U.2.1 := by
        calc
          U.1 * s / (1 - U.1 / U.2.2) ^ 2 =
              U.2.2 * ((U.1 / U.2.2) * s / (1 - U.1 / U.2.2) ^ 2) := by
            field_simp [hJpos.ne', h1.ne']
          _ ≤ U.2.1 := h
      exact (div_le_iff₀ hsq).mp h'
  rw [heq]
  exact convex_sub_realPerspective_superlevel (convexOn_sed_yFn hs) hε

/-- Convex-combination closure of `0 ≤ hFunSed U s` for `s ≥ 0` (`paper.tex:896`). -/
theorem hFunSed_nonneg_convex_combo {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {U₀ U₁ : ℝ × ℝ × ℝ}
    (hJ₀ : 0 < curvJ U₀) (hφ₀ : curvPhi U₀ ∈ Ioo 0 1) (hh₀ : 0 ≤ hFunSed U₀ s)
    (hJ₁ : 0 < curvJ U₁) (hφ₁ : curvPhi U₁ ∈ Ioo 0 1) (hh₁ : 0 ≤ hFunSed U₁ s) :
    0 ≤ hFunSed (a • U₀ + b • U₁) s :=
  (convex_superlevel_hFunSed le_rfl hs ⟨hJ₀, hφ₀, hh₀⟩ ⟨hJ₁, hφ₁, hh₁⟩ ha hb hab).2.2

/-- Quasiconcavity of `curvV sedimentationLaw` on nonnegative-velocity curvilinear states
`{U | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ curvY U}` (`paper.tex:810`). -/
theorem quasiconcaveOn_curvV_sedimentation {ε : ℝ} (hε : 0 ≤ ε) :
    QuasiconcaveOn ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ curvY U}
      (curvV sedimentationLaw) := by
  have hDom :
      {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ curvY U} =
        {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U 0} := by
    ext U
    simp only [mem_ofPred_eq]
    refine and_congr_right fun hJ ↦ and_congr_right fun hφ ↦ ?_
    have hJpos : 0 < curvJ U := hε.trans_lt hJ
    rw [curvJ_def] at hJpos
    have hsq : 0 < sedimentationPressure (curvPhi U) := by
      rw [sedimentationPressure_apply]
      exact pow_pos (sub_pos.mpr hφ.2) 2
    rw [hFunSed_def, mul_zero, sub_zero, curvY_def, mul_nonneg_iff_of_pos_right hsq]
    exact ⟨fun h ↦ (div_nonneg_iff.mp h).elim And.left
      (fun ⟨_, h2⟩ ↦ absurd hJpos (not_lt.mpr h2)), fun h ↦ div_nonneg h hJpos.le⟩
  intro r
  rw [hDom]
  rcases le_or_gt r 0 with hr | hr
  · have heq :
        {U ∈ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U 0} |
            r ≤ curvV sedimentationLaw U} =
          {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U 0} := by
      ext U
      simp only [mem_ofPred_eq]
      refine ⟨fun h ↦ h.1, fun ⟨hJ, hφ, h0⟩ ↦ ⟨⟨hJ, hφ, h0⟩, ?_⟩⟩
      exact hr.trans ((hFunSed_nonneg_iff (hε.trans_lt hJ) hφ 0).mp h0)
    rw [heq]
    exact convex_superlevel_hFunSed hε (le_refl 0)
  · have heq :
        {U ∈ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U 0} |
            r ≤ curvV sedimentationLaw U} =
          {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U r} := by
      ext U
      simp only [mem_ofPred_eq]
      refine ⟨fun ⟨⟨hJ, hφ, _⟩, hV⟩ ↦ ⟨hJ, hφ, ?_⟩,
        fun ⟨hJ, hφ, hr0⟩ ↦ ⟨⟨hJ, hφ, ?_⟩, ?_⟩⟩
      · exact (hFunSed_nonneg_iff (hε.trans_lt hJ) hφ r).mpr hV
      · exact (hFunSed_nonneg_iff (hε.trans_lt hJ) hφ 0).mpr
          (hr.le.trans ((hFunSed_nonneg_iff (hε.trans_lt hJ) hφ r).mp hr0))
      · exact (hFunSed_nonneg_iff (hε.trans_lt hJ) hφ r).mp hr0
    rw [heq]
    exact convex_superlevel_hFunSed hε hr.le

/-- Normalized level-set function `U ↦ hFunSed U s / U.1` is quasiconcave on
`{U | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U s}` for `0 ≤ ε` and `0 ≤ s`. -/
theorem quasiconcaveOn_hFunSed_div_fst {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) :
    QuasiconcaveOn ℝ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U s}
      (fun U ↦ hFunSed U s / U.1) := by
  intro r
  rcases le_or_gt r 0 with hr | hr
  · have heq :
        {U ∈ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U s} |
            r ≤ hFunSed U s / U.1} =
          {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U s} := by
      ext U
      simp only [mem_ofPred_eq]
      refine ⟨fun h ↦ h.1, fun ⟨hJ, hφ, hh⟩ ↦ ⟨⟨hJ, hφ, hh⟩, ?_⟩⟩
      have hU1 : 0 < U.1 := fst_pos_of_J_phi (hε.trans_lt hJ) hφ.1
      exact hr.trans (div_nonneg hh hU1.le)
    rw [heq]
    exact convex_superlevel_hFunSed hε hs
  · have heq :
        {U ∈ {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U s} |
            r ≤ hFunSed U s / U.1} =
          {U : ℝ × ℝ × ℝ | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U (s + r)} := by
      ext U
      simp only [mem_ofPred_eq]
      refine ⟨fun ⟨⟨hJ, hφ, _⟩, hdiv⟩ ↦ ⟨hJ, hφ, ?_⟩,
        fun ⟨hJ, hφ, hsr⟩ ↦ ⟨⟨hJ, hφ, ?_⟩, ?_⟩⟩
      · have hJpos : 0 < curvJ U := hε.trans_lt hJ
        have hU1 : 0 < U.1 := fst_pos_of_J_phi hJpos hφ.1
        rw [hFunSed_eq_mul_sub hJpos hφ.1, mul_div_cancel_left₀ _ hU1.ne'] at hdiv
        rw [hFunSed_nonneg_iff hJpos hφ (s + r)]
        linarith
      · have hJpos : 0 < curvJ U := hε.trans_lt hJ
        rw [hFunSed_nonneg_iff hJpos hφ s]
        exact le_trans (by linarith) ((hFunSed_nonneg_iff hJpos hφ (s + r)).mp hsr)
      · have hJpos : 0 < curvJ U := hε.trans_lt hJ
        have hU1 : 0 < U.1 := fst_pos_of_J_phi hJpos hφ.1
        rw [hFunSed_eq_mul_sub hJpos hφ.1, mul_div_cancel_left₀ _ hU1.ne']
        have hv := (hFunSed_nonneg_iff hJpos hφ (s + r)).mp hsr
        linarith
    rw [heq]
    exact convex_superlevel_hFunSed hε (by linarith)

end Papers.arxiv_2510_04123


