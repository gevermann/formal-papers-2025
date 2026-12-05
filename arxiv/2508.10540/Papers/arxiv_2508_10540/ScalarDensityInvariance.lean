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
public import Papers.arxiv_2508_10540.ScalarDensityJet
public import Papers.arxiv_2508_10540.VariationalJet

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Papers.arxiv_2508_10540.TensorFieldCurrents
import Papers.arxiv_2508_10540.VariationalCalculus
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

/-!
# Section 5 (Supporting Theory): Off-Shell Diffeomorphism Invariance of `scalarDensityLagrangian`

Proves off-shell diffeomorphism invariance `δL_m + ∂_ρ(L_m ξ^ρ) = 0` (`K = 0`) for the `2D`
scalar density `scalarDensityLagrangian` across all smooth symmetric metrics `g` with
`det g ∈ (3, 5)` and all smooth vector fields `V` and parameters `ξ`, under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open Topology Filter
open scoped ContDiff

/-- Off-shell diffeomorphism invariance `fderiv L_m (j^1 φ)(j^1 δφ) + ∂_ρ(L_m ξ^ρ) = 0`
for `scalarDensityLagrangian` on smooth symmetric `2D` metrics with `det g ∈ (3, 5)`. -/
theorem scalarDensityLagrangian_diffeo_fderiv_add_div
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hg : ContDiff ℝ ∞ g) (hsymm : ∀ z, (g z).toBilinForm.IsSymm)
    (hdet3 : ∀ z, 3 < mat2Det (metricComp g · · z))
    (hdet5 : ∀ z, mat2Det (metricComp g · · z) < 5)
    {V ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hV : ∀ I, ContDiff ℝ ∞ (V I)) (hξ : ∀ a, ContDiff ℝ ∞ (ξ a))
    (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ scalarDensityLagrangian
        (jetProlongation (diffeoMatterConfig g V) y)
        (jetProlongation (localSymmetryVariation (diffeoMatterSymCoeff g (vecFieldMatCoeff V)) ξ)
          y) +
      spacetimeDiv (fun ρ z ↦
        scalarDensityLagrangian (jetProlongation (diffeoMatterConfig g V) z) * ξ ρ z) y = 0 := by
  let cfg := diffeoMatterConfig g V
  let δcfg := localSymmetryVariation (diffeoMatterSymCoeff g (vecFieldMatCoeff V)) ξ
  have hcfg : ∀ K, ContDiff ℝ ∞ (cfg K) := contDiff_top_diffeoMatterConfig hg hV
  have hf_cd : ∀ K ν₁ k μ, ContDiff ℝ ∞ (diffeoMatterSymCoeff g (vecFieldMatCoeff V) K ν₁ k μ) :=
    contDiff_top_diffeoMatterSymCoeff hg (fun I a k μ ↦ contDiff_top_vecFieldMatCoeff hV I a k μ)
  have hδcfg : ∀ K, ContDiff ℝ ∞ (δcfg K) := contDiff_top_localSymmetryVariation hf_cd hξ
  let j₀ : JetFiber 2 (2 * 2 + 2) 1 := jetProlongation cfg y
  let v₀ : JetFiber 2 (2 * 2 + 2) 1 := jetProlongation δcfg y
  let w : Fin 2 → JetFiber 2 (2 * 2 + 2) 1 := fun ρ ↦
    fderiv ℝ (jetProlongation (n := 1) cfg) y (EuclideanSpace.single ρ 1)
  have hw_eval : ∀ ρ K (k : Fin 2) (μ : Fin k → Fin 2),
      w ρ K k μ = partialDeriv ρ (iteratedPartial μ (cfg K)) y := fun ρ K k μ ↦ by
    have hcomp := (dJetProjCLM K k μ).hasFDerivAt.comp y
      ((contDiff_top_jetProlongation hcfg).differentiable (by simp) y).hasFDerivAt
    have hfn : (dJetProjCLM K k μ ∘ jetProlongation (n := 1) cfg) =
        iteratedPartial μ (cfg K) := by
      ext z; rfl
    rw [hfn] at hcomp
    have heq := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
      f (EuclideanSpace.single ρ 1)) hcomp.fderiv
    exact heq.symm
  have hdivL : spacetimeDiv (fun ρ z ↦
        scalarDensityLagrangian (jetProlongation cfg z) * ξ ρ z) y =
      (∑ ρ : Fin 2, ξ ρ y * fderiv ℝ scalarDensityLagrangian j₀ (w ρ)) +
        scalarDensityLagrangian j₀ * ∑ ρ : Fin 2, partialDeriv ρ (ξ ρ) y := by
    rw [spacetimeDiv_apply]
    have heach : ∀ ρ : Fin 2,
        partialDeriv ρ (fun z ↦ scalarDensityLagrangian (jetProlongation cfg z) * ξ ρ z) y =
        ξ ρ y * fderiv ℝ scalarDensityLagrangian j₀ (w ρ) +
          scalarDensityLagrangian j₀ * partialDeriv ρ (ξ ρ) y := fun ρ ↦ by
      have hLdiff : DifferentiableAt ℝ
          (fun z ↦ scalarDensityLagrangian (jetProlongation cfg z)) y :=
        (contDiff_top_scalarDensityLagrangian.comp
          (contDiff_top_jetProlongation hcfg)).differentiable (by simp) y
      rw [partialDeriv_mul ρ hLdiff ((hξ ρ).differentiable (by simp) y)]
      have hcomp := (contDiff_top_scalarDensityLagrangian.differentiable (by simp)
        j₀).hasFDerivAt.comp y
        ((contDiff_top_jetProlongation hcfg).differentiable (by simp) y).hasFDerivAt
      have hpd : partialDeriv ρ (fun z ↦ scalarDensityLagrangian (jetProlongation cfg z)) y =
          fderiv ℝ scalarDensityLagrangian j₀ (w ρ) := by
        change fderiv ℝ (scalarDensityLagrangian ∘ jetProlongation cfg) y
          (EuclideanSpace.single ρ 1) = _
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      rw [hpd]; ring
    simp_rw [heach, Finset.sum_add_distrib, ← Finset.mul_sum]
  let Δj : JetFiber 2 (2 * 2 + 2) 1 := v₀ + ∑ ρ : Fin 2, ξ ρ y • w ρ
  have hsum_fderiv : fderiv ℝ scalarDensityLagrangian j₀ v₀ +
      ∑ ρ : Fin 2, ξ ρ y * fderiv ℝ scalarDensityLagrangian j₀ (w ρ) =
      fderiv ℝ scalarDensityLagrangian j₀ Δj := by
    change _ = fderiv ℝ scalarDensityLagrangian j₀ (v₀ + ∑ ρ : Fin 2, ξ ρ y • w ρ)
    rw [map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  have h0s0 : ∀ α β, j₀ (dmIdx α β) 0 Fin.elim0 = j₀ (dmIdx β α) 0 Fin.elim0 := fun α β ↦ by
    change iteratedPartial Fin.elim0 (cfg (Fin.castAdd 2 (finProdFinEquiv (α, β)))) y =
      iteratedPartial Fin.elim0 (cfg (Fin.castAdd 2 (finProdFinEquiv (β, α)))) y
    simp only [iteratedPartial_zero_order, cfg, diffeoMatterConfig_metric,
      metricComp_symm (hsymm y) α β]
  have h0s1 : ∀ α β ρ, j₀ (dmIdx α β) 1 (fun _ ↦ ρ) = j₀ (dmIdx β α) 1 (fun _ ↦ ρ) :=
    fun α β ρ ↦ by
      change iteratedPartial (fun _ : Fin 1 ↦ ρ)
        (cfg (Fin.castAdd 2 (finProdFinEquiv (α, β)))) y =
        iteratedPartial (fun _ : Fin 1 ↦ ρ)
          (cfg (Fin.castAdd 2 (finProdFinEquiv (β, α)))) y
      have hmeq : metricComp g α β = metricComp g β α :=
        funext fun z ↦ metricComp_symm (hsymm z) α β
      simp only [iteratedPartial_one, cfg, diffeoMatterConfig_metric, hmeq]
  have hδg_eq : ∀ α β, δcfg (dmIdx α β) = diffeoMetricVariation g ξ α β := fun α β ↦
    funext fun z ↦ localSymmetryVariation_diffeoMatterSymCoeff_metric g (vecFieldMatCoeff V) ξ α β z
  have hΔs0 : ∀ α β, Δj (dmIdx α β) 0 Fin.elim0 = Δj (dmIdx β α) 0 Fin.elim0 := fun α β ↦ by
    have hv : v₀ (dmIdx α β) 0 Fin.elim0 = v₀ (dmIdx β α) 0 Fin.elim0 := by
      change iteratedPartial Fin.elim0 (δcfg (dmIdx α β)) y =
        iteratedPartial Fin.elim0 (δcfg (dmIdx β α)) y
      rw [iteratedPartial_zero_order, iteratedPartial_zero_order, hδg_eq, hδg_eq,
        diffeoMetricVariation_symm]
    have hw : ∀ ρ, w ρ (dmIdx α β) 0 Fin.elim0 = w ρ (dmIdx β α) 0 Fin.elim0 := fun ρ ↦ by
      rw [hw_eval, hw_eval]
      have hmeq : cfg (dmIdx α β) = cfg (dmIdx β α) :=
        funext fun z ↦ by
          dsimp only [cfg]
          rw [dmIdx_apply, dmIdx_apply, diffeoMatterConfig_metric, diffeoMatterConfig_metric]
          exact metricComp_symm (hsymm z) α β
      simp only [hmeq]
    simp only [Δj, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv]
    congr 1; exact Finset.sum_congr rfl fun ρ _ ↦ by rw [hw ρ]
  have hΔs1 : ∀ α β σ, Δj (dmIdx α β) 1 (fun _ ↦ σ) = Δj (dmIdx β α) 1 (fun _ ↦ σ) :=
    fun α β σ ↦ by
      have hv : v₀ (dmIdx α β) 1 (fun _ ↦ σ) = v₀ (dmIdx β α) 1 (fun _ ↦ σ) := by
        change iteratedPartial (fun _ : Fin 1 ↦ σ) (δcfg (dmIdx α β)) y =
          iteratedPartial (fun _ : Fin 1 ↦ σ) (δcfg (dmIdx β α)) y
        have heq : δcfg (dmIdx α β) = δcfg (dmIdx β α) :=
          funext fun z ↦ by rw [hδg_eq, hδg_eq, diffeoMetricVariation_symm]
        rw [heq]
      have hw : ∀ ρ, w ρ (dmIdx α β) 1 (fun _ ↦ σ) = w ρ (dmIdx β α) 1 (fun _ ↦ σ) := fun ρ ↦ by
        rw [hw_eval, hw_eval]
        have hmeq : cfg (dmIdx α β) = cfg (dmIdx β α) :=
          funext fun z ↦ by
            dsimp only [cfg]
            rw [dmIdx_apply, dmIdx_apply, diffeoMatterConfig_metric, diffeoMatterConfig_metric]
            exact metricComp_symm (hsymm z) α β
        rw [hmeq]
      simp only [Δj, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv]
      congr 1; exact Finset.sum_congr rfl fun ρ _ ↦ by rw [hw ρ]
  have hj_mat0 : ∀ α γ, j₀ (dmIdx α γ) 0 Fin.elim0 = metricComp g α γ y := fun α γ ↦ by
    change iteratedPartial Fin.elim0 (cfg (Fin.castAdd 2 (finProdFinEquiv (α, γ)))) y = _
    rw [iteratedPartial_zero_order]; exact congrFun (diffeoMatterConfig_metric g V α γ) y
  have hj_mat1 : ∀ α γ β, j₀ (dmIdx α γ) 1 (fun _ ↦ β) = partialDeriv β (metricComp g α γ) y :=
    fun α γ β ↦ by
      change iteratedPartial (fun _ : Fin 1 ↦ β)
        (cfg (Fin.castAdd 2 (finProdFinEquiv (α, γ)))) y = _
      rw [iteratedPartial_one, congrFun (congrArg (partialDeriv β)
        (diffeoMatterConfig_metric g V α γ)) y]
  have hj_vec0 : ∀ β, j₀ (dvIdx β) 0 Fin.elim0 = V β y := fun β ↦ by
    change iteratedPartial Fin.elim0 (cfg (Fin.natAdd (2 * 2) β)) y = _
    rw [iteratedPartial_zero_order]; exact congrFun (diffeoMatterConfig_matter g V β) y
  have hj_vec1 : ∀ α, j₀ (dvIdx α) 1 (fun _ ↦ α) = partialDeriv α (V α) y := fun α ↦ by
    change iteratedPartial (fun _ : Fin 1 ↦ α) (cfg (Fin.natAdd (2 * 2) α)) y = _
    rw [iteratedPartial_one, congrFun (congrArg (partialDeriv α)
      (diffeoMatterConfig_matter g V α)) y]
  have hdet_j0 : jetMetricMat j₀ = fun α γ ↦ metricComp g α γ y := by
    ext α γ; exact hj_mat0 α γ
  have h3_j0 : 3 < mat2Det (jetMetricMat j₀) := by rw [hdet_j0]; exact hdet3 y
  have h5_j0 : mat2Det (jetMetricMat j₀) < 5 := by rw [hdet_j0]; exact hdet5 y
  have hΔ_mat0 : ∀ α γ, Δj (dmIdx α γ) 0 Fin.elim0 =
      -(∑ ρ : Fin 2, metricComp g ρ α y * partialDeriv γ (ξ ρ) y +
        ∑ ρ : Fin 2, metricComp g ρ γ y * partialDeriv α (ξ ρ) y) := fun α γ ↦ by
    have hv : v₀ (dmIdx α γ) 0 Fin.elim0 = diffeoMetricVariation g ξ α γ y := by
      change iteratedPartial Fin.elim0 (δcfg (dmIdx α γ)) y = _
      rw [iteratedPartial_zero_order, hδg_eq]
    have hw : ∀ ρ, w ρ (dmIdx α γ) 0 Fin.elim0 = partialDeriv ρ (metricComp g α γ) y := fun ρ ↦ by
      rw [hw_eval, show iteratedPartial (Fin.elim0 : Fin ((0 : Fin 2) : ℕ) → Fin 2)
          (cfg (dmIdx α γ)) = metricComp g α γ from funext fun z ↦ by
        rw [iteratedPartial_zero_order]; exact congrFun (diffeoMatterConfig_metric g V α γ) z]
    have hlie := diffeoMetricVariation_eq_neg_lieDeriv ξ (hg.differentiable (by simp) y)
      (Eventually.of_forall hsymm) α γ
    simp only [Δj, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv, hw, hlie]
    have hswap : (∑ ρ : Fin 2, ξ ρ y * partialDeriv ρ (metricComp g α γ) y) =
        ∑ χ : Fin 2, partialDeriv χ (metricComp g α γ) y * ξ χ y :=
      Finset.sum_congr rfl fun ρ _ ↦ mul_comm _ _
    rw [hswap]; ring
  have hΔ_vec0 : ∀ β, Δj (dvIdx β) 0 Fin.elim0 = ∑ ρ : Fin 2, V ρ y * partialDeriv ρ (ξ β) y :=
    fun β ↦ by
      have hv : v₀ (dvIdx β) 0 Fin.elim0 =
          -(∑ ρ : Fin 2, ξ ρ y * partialDeriv ρ (V β) y) +
            ∑ ρ : Fin 2, V ρ y * partialDeriv ρ (ξ β) y := by
        change iteratedPartial Fin.elim0 (δcfg (dvIdx β)) y = _
        rw [iteratedPartial_zero_order]
        exact localSymmetryVariation_diffeoMatterSymCoeff_vec g V ξ β y
      have hw : ∀ ρ, w ρ (dvIdx β) 0 Fin.elim0 = partialDeriv ρ (V β) y := fun ρ ↦ by
        rw [hw_eval, show iteratedPartial (Fin.elim0 : Fin ((0 : Fin 2) : ℕ) → Fin 2)
            (cfg (dvIdx β)) = V β from funext fun z ↦ by
          rw [iteratedPartial_zero_order]; exact congrFun (diffeoMatterConfig_matter g V β) z]
      simp only [Δj, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv, hw]
      ring
  have hΔ_vec1 : (∑ α : Fin 2, Δj (dvIdx α) 1 (fun _ ↦ α)) =
      ∑ α : Fin 2, ∑ ρ : Fin 2, V ρ y * partialDeriv α (partialDeriv ρ (ξ α)) y := by
    have heach : ∀ α : Fin 2, Δj (dvIdx α) 1 (fun _ ↦ α) =
        -(∑ ρ : Fin 2, partialDeriv α (ξ ρ) y * partialDeriv ρ (V α) y) +
          ∑ ρ : Fin 2, partialDeriv α (V ρ) y * partialDeriv ρ (ξ α) y +
          ∑ ρ : Fin 2, V ρ y * partialDeriv α (partialDeriv ρ (ξ α)) y := fun α ↦ by
      have hfn : δcfg (dvIdx α) = fun z ↦
          -(∑ ρ : Fin 2, ξ ρ z * partialDeriv ρ (V α) z) +
            ∑ ρ : Fin 2, V ρ z * partialDeriv ρ (ξ α) z :=
        funext fun z ↦ localSymmetryVariation_diffeoMatterSymCoeff_vec g V ξ α z
      have hv : v₀ (dvIdx α) 1 (fun _ ↦ α) =
          -(∑ ρ : Fin 2, (partialDeriv α (ξ ρ) y * partialDeriv ρ (V α) y +
            ξ ρ y * partialDeriv α (partialDeriv ρ (V α)) y)) +
          ∑ ρ : Fin 2, (partialDeriv α (V ρ) y * partialDeriv ρ (ξ α) y +
            V ρ y * partialDeriv α (partialDeriv ρ (ξ α)) y) := by
        change iteratedPartial (fun _ : Fin 1 ↦ α) (δcfg (dvIdx α)) y = _
        rw [iteratedPartial_one, hfn]
        have hd1 : ContDiff ℝ ∞ (fun z ↦ ∑ ρ : Fin 2, ξ ρ z * partialDeriv ρ (V α) z) :=
          ContDiff.sum fun ρ _ ↦ (hξ ρ).mul (contDiff_top_partialDeriv ρ (hV α))
        have hd2 : ContDiff ℝ ∞ (fun z ↦ ∑ ρ : Fin 2, V ρ z * partialDeriv ρ (ξ α) z) :=
          ContDiff.sum fun ρ _ ↦ (hV ρ).mul (contDiff_top_partialDeriv ρ (hξ α))
        rw [partialDeriv_add α (hd1.neg.differentiable (by simp) y)
            (hd2.differentiable (by simp) y),
          partialDeriv_fun_neg α (fun z ↦ ∑ ρ : Fin 2, ξ ρ z * partialDeriv ρ (V α) z) y,
          partialDeriv_sum α Finset.univ fun ρ _ ↦
            ((hξ ρ).mul (contDiff_top_partialDeriv ρ (hV α))).differentiable (by simp) y,
          partialDeriv_sum α Finset.univ fun ρ _ ↦
            ((hV ρ).mul (contDiff_top_partialDeriv ρ (hξ α))).differentiable (by simp) y]
        congr 1
        · refine congrArg Neg.neg (Finset.sum_congr rfl fun ρ _ ↦ ?_)
          exact partialDeriv_mul α ((hξ ρ).differentiable (by simp) y)
            ((contDiff_top_partialDeriv ρ (hV α)).differentiable (by simp) y)
        · refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          exact partialDeriv_mul α ((hV ρ).differentiable (by simp) y)
            ((contDiff_top_partialDeriv ρ (hξ α)).differentiable (by simp) y)
      have hw : ∀ ρ, w ρ (dvIdx α) 1 (fun _ ↦ α) =
          partialDeriv α (partialDeriv ρ (V α)) y := fun ρ ↦ by
        rw [hw_eval, show iteratedPartial (fun _ : Fin ((1 : Fin 2) : ℕ) ↦ α) (cfg (dvIdx α)) =
            partialDeriv α (V α) from funext fun z ↦ by
          rw [iteratedPartial_one]
          exact congrFun (congrArg (partialDeriv α) (diffeoMatterConfig_matter g V α)) z]
        exact partialDeriv_comm ρ α ((hV α).contDiffAt.of_le (by simp))
      simp only [Δj, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv, hw]
      simp_rw [Finset.sum_add_distrib]
      ring
    simp_rw [heach, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hcan : (∑ α : Fin 2, ∑ ρ : Fin 2, partialDeriv α (ξ ρ) y * partialDeriv ρ (V α) y) =
        ∑ α : Fin 2, ∑ ρ : Fin 2, partialDeriv α (V ρ) y * partialDeriv ρ (ξ α) y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun ρ _ ↦ by ring
    rw [hcan]; ring
  have hΔ_mat1 : ∀ α γ β, Δj (dmIdx α γ) 1 (fun _ ↦ β) =
      -(∑ ρ : Fin 2, partialDeriv ρ (metricComp g α γ) y * partialDeriv β (ξ ρ) y +
        ∑ ρ : Fin 2, (partialDeriv β (metricComp g ρ α) y * partialDeriv γ (ξ ρ) y +
          metricComp g ρ α y * partialDeriv β (partialDeriv γ (ξ ρ)) y) +
        ∑ ρ : Fin 2, (partialDeriv β (metricComp g ρ γ) y * partialDeriv α (ξ ρ) y +
          metricComp g ρ γ y * partialDeriv β (partialDeriv α (ξ ρ)) y)) := fun α γ β ↦ by
    have hfn : δcfg (dmIdx α γ) = fun z ↦
        -(∑ ρ : Fin 2, partialDeriv ρ (metricComp g α γ) z * ξ ρ z +
          ∑ ρ : Fin 2, metricComp g ρ α z * partialDeriv γ (ξ ρ) z +
          ∑ ρ : Fin 2, metricComp g ρ γ z * partialDeriv α (ξ ρ) z) :=
      funext fun z ↦ by
        rw [hδg_eq]
        exact diffeoMetricVariation_eq_neg_lieDeriv ξ (hg.differentiable (by simp) z)
          (Eventually.of_forall hsymm) α γ
    have h1 : ContDiff ℝ ∞ (fun z ↦ ∑ ρ : Fin 2, partialDeriv ρ (metricComp g α γ) z * ξ ρ z) :=
      ContDiff.sum fun ρ _ ↦ (contDiff_top_partialDeriv ρ (contDiff_top_metricComp hg α γ)).mul
        (hξ ρ)
    have h2 : ContDiff ℝ ∞ (fun z ↦ ∑ ρ : Fin 2, metricComp g ρ α z * partialDeriv γ (ξ ρ) z) :=
      ContDiff.sum fun ρ _ ↦
        (contDiff_top_metricComp hg ρ α).mul (contDiff_top_partialDeriv γ (hξ ρ))
    have h3 : ContDiff ℝ ∞ (fun z ↦ ∑ ρ : Fin 2, metricComp g ρ γ z * partialDeriv α (ξ ρ) z) :=
      ContDiff.sum fun ρ _ ↦
        (contDiff_top_metricComp hg ρ γ).mul (contDiff_top_partialDeriv α (hξ ρ))
    have hv : v₀ (dmIdx α γ) 1 (fun _ ↦ β) =
        -(∑ ρ : Fin 2, (partialDeriv β (partialDeriv ρ (metricComp g α γ)) y * ξ ρ y +
            partialDeriv ρ (metricComp g α γ) y * partialDeriv β (ξ ρ) y) +
          ∑ ρ : Fin 2, (partialDeriv β (metricComp g ρ α) y * partialDeriv γ (ξ ρ) y +
            metricComp g ρ α y * partialDeriv β (partialDeriv γ (ξ ρ)) y) +
          ∑ ρ : Fin 2, (partialDeriv β (metricComp g ρ γ) y * partialDeriv α (ξ ρ) y +
            metricComp g ρ γ y * partialDeriv β (partialDeriv α (ξ ρ)) y)) := by
      change iteratedPartial (fun _ : Fin 1 ↦ β) (δcfg (dmIdx α γ)) y = _
      rw [iteratedPartial_one, hfn,
        partialDeriv_fun_neg β _ y,
        partialDeriv_add β ((h1.add h2).differentiable (by simp) y) (h3.differentiable (by simp) y),
        partialDeriv_add β (h1.differentiable (by simp) y) (h2.differentiable (by simp) y),
        partialDeriv_sum β Finset.univ fun ρ _ ↦ ((contDiff_top_partialDeriv ρ
          (contDiff_top_metricComp hg α γ)).mul (hξ ρ)).differentiable (by simp) y,
        partialDeriv_sum β Finset.univ fun ρ _ ↦ ((contDiff_top_metricComp hg ρ α).mul
          (contDiff_top_partialDeriv γ (hξ ρ))).differentiable (by simp) y,
        partialDeriv_sum β Finset.univ fun ρ _ ↦ ((contDiff_top_metricComp hg ρ γ).mul
          (contDiff_top_partialDeriv α (hξ ρ))).differentiable (by simp) y]
      congr 1; congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun ρ _ ↦ partialDeriv_mul β
            ((contDiff_top_partialDeriv ρ (contDiff_top_metricComp hg α γ)).differentiable
              (by simp) y)
            ((hξ ρ).differentiable (by simp) y)
        · exact Finset.sum_congr rfl fun ρ _ ↦ partialDeriv_mul β
            ((contDiff_top_metricComp hg ρ α).differentiable (by simp) y)
            ((contDiff_top_partialDeriv γ (hξ ρ)).differentiable (by simp) y)
      · exact Finset.sum_congr rfl fun ρ _ ↦ partialDeriv_mul β
          ((contDiff_top_metricComp hg ρ γ).differentiable (by simp) y)
          ((contDiff_top_partialDeriv α (hξ ρ)).differentiable (by simp) y)
    have hw : ∀ ρ, w ρ (dmIdx α γ) 1 (fun _ ↦ β) =
        partialDeriv β (partialDeriv ρ (metricComp g α γ)) y := fun ρ ↦ by
      rw [hw_eval, show iteratedPartial (fun _ : Fin ((1 : Fin 2) : ℕ) ↦ β) (cfg (dmIdx α γ)) =
          partialDeriv β (metricComp g α γ) from funext fun z ↦ by
        rw [iteratedPartial_one]
        exact congrFun (congrArg (partialDeriv β) (diffeoMatterConfig_metric g V α γ)) z]
      exact partialDeriv_comm ρ β ((contDiff_top_metricComp hg α γ).contDiffAt.of_le (by simp))
    simp only [Δj, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv, hw]
    simp_rw [Finset.sum_add_distrib]
    have hswp : (∑ x : Fin 2, ξ x y * partialDeriv β (partialDeriv x (metricComp g α γ)) y) =
        ∑ ρ : Fin 2, partialDeriv β (partialDeriv ρ (metricComp g α γ)) y * ξ ρ y :=
      Finset.sum_congr rfl fun ρ _ ↦ mul_comm _ _
    rw [hswp]; ring
  have hsymDivDeriv_zero : symDivDeriv j₀ Δj = 0 := by
    let G : Fin 2 → Fin 2 → ℝ := fun α γ ↦ metricComp g α γ y
    have hdet_ne : mat2Det G ≠ 0 := by linarith [hdet3 y]
    have hG_invL : ∀ α ρ, (∑ σ : Fin 2, mat2Inv G α σ * G σ ρ) = if α = ρ then 1 else 0 :=
      mat2_mul_inv_left hdet_ne
    have hG_invR : ∀ ρ γ, (∑ τ : Fin 2, G ρ τ * mat2Inv G τ γ) = if ρ = γ then 1 else 0 :=
      mat2_mul_inv_right hdet_ne
    have hG_symm : ∀ α γ, G α γ = G γ α := fun α γ ↦ metricComp_symm (hsymm y) α γ
    have hinv_symm : ∀ α γ, mat2Inv G α γ = mat2Inv G γ α := mat2Inv_symm hG_symm
    have hinv_eq : mat2Inv (jetMetricMat j₀) = mat2Inv G := by rw [hdet_j0]
    have hinv_Δg : ∀ α γ,
        -(∑ σ : Fin 2, ∑ τ : Fin 2,
          mat2Inv G α σ * Δj (dmIdx σ τ) 0 Fin.elim0 * mat2Inv G τ γ) =
        (∑ ρ : Fin 2, mat2Inv G ρ γ * partialDeriv ρ (ξ α) y) +
          (∑ ρ : Fin 2, mat2Inv G α ρ * partialDeriv ρ (ξ γ) y) := fun α γ ↦ by
      simp_rw [hΔ_mat0, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg]
      have hs1 : (∑ σ : Fin 2, ∑ τ : Fin 2, mat2Inv G α σ *
            (∑ ρ : Fin 2, G ρ σ * partialDeriv τ (ξ ρ) y) * mat2Inv G τ γ) =
          ∑ ρ : Fin 2, mat2Inv G ρ γ * partialDeriv ρ (ξ α) y := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        have h1 : (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α σ * (G ρ σ * partialDeriv τ (ξ ρ) y) * mat2Inv G τ γ) =
            ∑ τ : Fin 2, ∑ ρ : Fin 2,
              (∑ σ : Fin 2, mat2Inv G α σ * G σ ρ) * partialDeriv τ (ξ ρ) y * mat2Inv G τ γ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [hG_symm ρ σ]; ring
        rw [h1]
        have h2 : ∀ τ : Fin 2, (∑ ρ : Fin 2, (if α = ρ then 1 else 0) *
              partialDeriv τ (ξ ρ) y * mat2Inv G τ γ) =
            partialDeriv τ (ξ α) y * mat2Inv G τ γ := fun τ ↦ by
          rw [Finset.sum_eq_single α (fun ρ _ h ↦ by simp [h.symm])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
        simp_rw [hG_invL, h2]
        exact Finset.sum_congr rfl fun ρ _ ↦ by ring
      have hs2 : (∑ σ : Fin 2, ∑ τ : Fin 2, mat2Inv G α σ *
            (∑ ρ : Fin 2, G ρ τ * partialDeriv σ (ξ ρ) y) * mat2Inv G τ γ) =
          ∑ ρ : Fin 2, mat2Inv G α ρ * partialDeriv ρ (ξ γ) y := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        have h1 : (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α σ * (G ρ τ * partialDeriv σ (ξ ρ) y) * mat2Inv G τ γ) =
            ∑ σ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α σ * (∑ τ : Fin 2, G ρ τ * mat2Inv G τ γ) * partialDeriv σ (ξ ρ) y := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun τ _ ↦ by ring
        rw [h1]
        have h2 : ∀ σ : Fin 2, (∑ ρ : Fin 2, mat2Inv G α σ *
              (if ρ = γ then 1 else 0) * partialDeriv σ (ξ ρ) y) =
            mat2Inv G α σ * partialDeriv σ (ξ γ) y := fun σ ↦ by
          rw [Finset.sum_eq_single γ (fun ρ _ h ↦ by simp [h])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
        simp_rw [hG_invR, h2]
      calc
        ∑ σ : Fin 2, ∑ τ : Fin 2, mat2Inv G α σ *
            (∑ ρ : Fin 2, metricComp g ρ σ y * partialDeriv τ (ξ ρ) y +
              ∑ ρ : Fin 2, metricComp g ρ τ y * partialDeriv σ (ξ ρ) y) * mat2Inv G τ γ =
          (∑ σ : Fin 2, ∑ τ : Fin 2, mat2Inv G α σ *
              (∑ ρ : Fin 2, G ρ σ * partialDeriv τ (ξ ρ) y) * mat2Inv G τ γ) +
            (∑ σ : Fin 2, ∑ τ : Fin 2, mat2Inv G α σ *
              (∑ ρ : Fin 2, G ρ τ * partialDeriv σ (ξ ρ) y) * mat2Inv G τ γ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun σ _ ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun τ _ ↦ by dsimp only [G]; ring
        _ = _ := by rw [hs1, hs2]
    rw [symDivDeriv_apply, hΔ_vec1, hinv_eq]
    have hterm_mat : (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
          (-(∑ σ : Fin 2, ∑ τ : Fin 2,
              mat2Inv G α σ * Δj (dmIdx σ τ) 0 Fin.elim0 * mat2Inv G τ γ) *
              j₀ (dmIdx α γ) 1 (fun _ ↦ β) * j₀ (dvIdx β) 0 Fin.elim0 +
            mat2Inv G α γ * Δj (dmIdx α γ) 1 (fun _ ↦ β) * j₀ (dvIdx β) 0 Fin.elim0 +
            mat2Inv G α γ * j₀ (dmIdx α γ) 1 (fun _ ↦ β) * Δj (dvIdx β) 0 Fin.elim0)) =
        -(2 * ∑ α : Fin 2, ∑ ρ : Fin 2, V ρ y * partialDeriv α (partialDeriv ρ (ξ α)) y) := by
      simp_rw [hinv_Δg, hj_mat1, hj_vec0, hΔ_vec0, hΔ_mat1]
      have hd2 : ∀ β : Fin 2,
          (∑ α : Fin 2, ∑ γ : Fin 2, mat2Inv G α γ *
            (-(∑ ρ : Fin 2, partialDeriv ρ (metricComp g α γ) y * partialDeriv β (ξ ρ) y +
              ∑ ρ : Fin 2, (partialDeriv β (metricComp g ρ α) y * partialDeriv γ (ξ ρ) y +
                metricComp g ρ α y * partialDeriv β (partialDeriv γ (ξ ρ)) y) +
              ∑ ρ : Fin 2, (partialDeriv β (metricComp g ρ γ) y * partialDeriv α (ξ ρ) y +
                metricComp g ρ γ y * partialDeriv β (partialDeriv α (ξ ρ)) y))) * V β y) =
          -(∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * partialDeriv ρ (metricComp g α γ) y *
                partialDeriv β (ξ ρ) y * V β y) -
            (∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * partialDeriv β (metricComp g ρ α) y *
                partialDeriv γ (ξ ρ) y * V β y) -
            (∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * partialDeriv β (metricComp g ρ γ) y *
                partialDeriv α (ξ ρ) y * V β y) -
            2 * ∑ ρ : Fin 2, V β y * partialDeriv β (partialDeriv ρ (ξ ρ)) y := fun β ↦ by
        have hsec1 : (∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * (G ρ α * partialDeriv β (partialDeriv γ (ξ ρ)) y) * V β y) =
            ∑ ρ : Fin 2, V β y * partialDeriv β (partialDeriv ρ (ξ ρ)) y := by
          rw [Finset.sum_comm]
          have h1 : ∀ γ : Fin 2, (∑ α : Fin 2, ∑ ρ : Fin 2,
                mat2Inv G α γ * (G ρ α * partialDeriv β (partialDeriv γ (ξ ρ)) y) * V β y) =
              ∑ ρ : Fin 2, (∑ α : Fin 2, G ρ α * mat2Inv G α γ) *
                partialDeriv β (partialDeriv γ (ξ ρ)) y * V β y := fun γ ↦ by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun α _ ↦ by ring
          have h2 : ∀ γ : Fin 2, (∑ ρ : Fin 2, (if ρ = γ then 1 else 0) *
                partialDeriv β (partialDeriv γ (ξ ρ)) y * V β y) =
              V β y * partialDeriv β (partialDeriv γ (ξ γ)) y := fun γ ↦ by
            rw [Finset.sum_eq_single γ (fun ρ _ h ↦ by simp [h])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp; ring
          simp_rw [h1, hG_invR, h2]
        have hsec2 : (∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * (G ρ γ * partialDeriv β (partialDeriv α (ξ ρ)) y) * V β y) =
            ∑ ρ : Fin 2, V β y * partialDeriv β (partialDeriv ρ (ξ ρ)) y := by
          have h1 : ∀ α : Fin 2, (∑ γ : Fin 2, ∑ ρ : Fin 2,
                mat2Inv G α γ * (G ρ γ * partialDeriv β (partialDeriv α (ξ ρ)) y) * V β y) =
              ∑ ρ : Fin 2, (∑ γ : Fin 2, mat2Inv G α γ * G γ ρ) *
                partialDeriv β (partialDeriv α (ξ ρ)) y * V β y := fun α ↦ by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [hG_symm ρ γ]; ring
          have h2 : ∀ α : Fin 2, (∑ ρ : Fin 2, (if α = ρ then 1 else 0) *
                partialDeriv β (partialDeriv α (ξ ρ)) y * V β y) =
              V β y * partialDeriv β (partialDeriv α (ξ α)) y := fun α ↦ by
            rw [Finset.sum_eq_single α (fun ρ _ h ↦ by simp [h.symm])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp; ring
          simp_rw [h1, hG_invL, h2]
        conv_lhs =>
          simp only [mul_neg, neg_mul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
            Finset.sum_neg_distrib, Finset.sum_add_distrib]
        have hs1_eq : (∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * (metricComp g ρ α y * partialDeriv β (partialDeriv γ (ξ ρ)) y) *
                V β y) =
            ∑ ρ : Fin 2, V β y * partialDeriv β (partialDeriv ρ (ξ ρ)) y := hsec1
        have hs2_eq : (∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * (metricComp g ρ γ y * partialDeriv β (partialDeriv α (ξ ρ)) y) *
                V β y) =
            ∑ ρ : Fin 2, V β y * partialDeriv β (partialDeriv ρ (ξ ρ)) y := hsec2
        rw [hs1_eq, hs2_eq]
        conv_lhs => simp only [← mul_assoc]
        ring
      have hc1 : (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
            ((∑ ρ : Fin 2, mat2Inv G ρ γ * partialDeriv ρ (ξ α) y) +
              (∑ ρ : Fin 2, mat2Inv G α ρ * partialDeriv ρ (ξ γ) y)) *
              partialDeriv β (metricComp g α γ) y * V β y) =
          (∑ β : Fin 2, ∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * partialDeriv β (metricComp g ρ α) y *
                partialDeriv γ (ξ ρ) y * V β y) +
            (∑ β : Fin 2, ∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * partialDeriv β (metricComp g ρ γ) y *
                partialDeriv α (ξ ρ) y * V β y) := by
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ' _ ↦ Finset.sum_congr rfl fun ρ' _ ↦ ?_
          rw [hinv_symm γ' α']; ring
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun γ' _ ↦
            Finset.sum_congr rfl fun ρ' _ ↦ ?_
          rw [hinv_symm γ' α']
          have hmeq : metricComp g γ' ρ' = metricComp g ρ' γ' :=
            funext fun z ↦ metricComp_symm (hsymm z) γ' ρ'
          rw [hmeq]; ring
      have hc2 : (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
            mat2Inv G α γ * partialDeriv β (metricComp g α γ) y *
              (∑ ρ : Fin 2, V ρ y * partialDeriv ρ (ξ β) y)) =
          ∑ β : Fin 2, ∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
            mat2Inv G α γ * partialDeriv ρ (metricComp g α γ) y *
              partialDeriv β (ξ ρ) y * V β y := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun α _ ↦
            (Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm).trans Finset.sum_comm,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun β' _ ↦ Finset.sum_congr rfl fun α' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ' _ ↦ Finset.sum_congr rfl fun ρ' _ ↦ by ring
      have hcomm2 : (∑ β : Fin 2, 2 * ∑ ρ : Fin 2,
            V β y * partialDeriv β (partialDeriv ρ (ξ ρ)) y) =
          2 * ∑ α : Fin 2, ∑ ρ : Fin 2, V ρ y * partialDeriv α (partialDeriv ρ (ξ α)) y := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [partialDeriv_comm ρ α ((hξ α).contDiffAt.of_le (by simp))]
      have hterm123 : ∀ (F1 F2 F3 : Fin 2 → Fin 2 → Fin 2 → ℝ),
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, (F1 α β γ + F2 α β γ + F3 α β γ)) =
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, F1 α β γ) +
            (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, F2 α β γ) +
            (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, F3 α β γ) := fun F1 F2 F3 ↦ by
        simp only [Finset.sum_add_distrib]
      rw [hterm123 _ _ _]
      have hS2 : (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
            mat2Inv G α γ *
              (-(∑ ρ : Fin 2, partialDeriv ρ (metricComp g α γ) y * partialDeriv β (ξ ρ) y +
                ∑ ρ : Fin 2, (partialDeriv β (metricComp g ρ α) y * partialDeriv γ (ξ ρ) y +
                  metricComp g ρ α y * partialDeriv β (partialDeriv γ (ξ ρ)) y) +
                ∑ ρ : Fin 2, (partialDeriv β (metricComp g ρ γ) y * partialDeriv α (ξ ρ) y +
                  metricComp g ρ γ y * partialDeriv β (partialDeriv α (ξ ρ)) y))) * V β y) =
          -(∑ β : Fin 2, ∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * partialDeriv ρ (metricComp g α γ) y *
                partialDeriv β (ξ ρ) y * V β y) -
            (∑ β : Fin 2, ∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * partialDeriv β (metricComp g ρ α) y *
                partialDeriv γ (ξ ρ) y * V β y) -
            (∑ β : Fin 2, ∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
              mat2Inv G α γ * partialDeriv β (metricComp g ρ γ) y *
                partialDeriv α (ξ ρ) y * V β y) -
            2 * ∑ α : Fin 2, ∑ ρ : Fin 2, V ρ y * partialDeriv α (partialDeriv ρ (ξ α)) y := by
        rw [Finset.sum_comm]
        simp_rw [hd2, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        rw [hcomm2]
      rw [hc1, hS2, hc2]; ring
    rw [hterm_mat]; ring
  have htr : (∑ α : Fin 2, ∑ γ : Fin 2,
        mat2Inv (jetMetricMat j₀) α γ * Δj (dmIdx α γ) 0 Fin.elim0) =
      -2 * ∑ ρ : Fin 2, partialDeriv ρ (ξ ρ) y := by
    let G : Fin 2 → Fin 2 → ℝ := fun α γ ↦ metricComp g α γ y
    have hdet_ne : mat2Det G ≠ 0 := by linarith [hdet3 y]
    have hG_invL : ∀ α ρ, (∑ σ : Fin 2, mat2Inv G α σ * G σ ρ) = if α = ρ then 1 else 0 :=
      mat2_mul_inv_left hdet_ne
    have hG_invR : ∀ ρ γ, (∑ τ : Fin 2, G ρ τ * mat2Inv G τ γ) = if ρ = γ then 1 else 0 :=
      mat2_mul_inv_right hdet_ne
    have hG_symm : ∀ α γ, G α γ = G γ α := fun α γ ↦ metricComp_symm (hsymm y) α γ
    rw [hdet_j0]
    conv_lhs =>
      simp only [hΔ_mat0, mul_neg, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
    have ht1 : (∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
          mat2Inv G α γ * (metricComp g ρ α y * partialDeriv γ (ξ ρ) y)) =
        ∑ ρ : Fin 2, partialDeriv ρ (ξ ρ) y := by
      rw [Finset.sum_comm]
      have h1 : ∀ γ : Fin 2, (∑ α : Fin 2, ∑ ρ : Fin 2,
            mat2Inv G α γ * (metricComp g ρ α y * partialDeriv γ (ξ ρ) y)) =
          ∑ ρ : Fin 2, (∑ α : Fin 2, G ρ α * mat2Inv G α γ) * partialDeriv γ (ξ ρ) y :=
        fun γ ↦ by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun α _ ↦ by dsimp only [G]; ring
      have h2 : ∀ γ : Fin 2, (∑ ρ : Fin 2, (if ρ = γ then 1 else 0) * partialDeriv γ (ξ ρ) y) =
          partialDeriv γ (ξ γ) y := fun γ ↦ by
        rw [Finset.sum_eq_single γ (fun ρ _ h ↦ by simp [h])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      simp_rw [h1, hG_invR, h2]
    have ht2 : (∑ α : Fin 2, ∑ γ : Fin 2, ∑ ρ : Fin 2,
          mat2Inv G α γ * (metricComp g ρ γ y * partialDeriv α (ξ ρ) y)) =
        ∑ ρ : Fin 2, partialDeriv ρ (ξ ρ) y := by
      have h1 : ∀ α : Fin 2, (∑ γ : Fin 2, ∑ ρ : Fin 2,
            mat2Inv G α γ * (metricComp g ρ γ y * partialDeriv α (ξ ρ) y)) =
          ∑ ρ : Fin 2, (∑ γ : Fin 2, mat2Inv G α γ * G γ ρ) * partialDeriv α (ξ ρ) y :=
        fun α ↦ by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          dsimp only [G]; rw [metricComp_symm (hsymm y) ρ γ]; ring
      have h2 : ∀ α : Fin 2, (∑ ρ : Fin 2, (if α = ρ then 1 else 0) * partialDeriv α (ξ ρ) y) =
          partialDeriv α (ξ α) y := fun α ↦ by
        rw [Finset.sum_eq_single α (fun ρ _ h ↦ by simp [h.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      simp_rw [h1, hG_invL, h2]
    rw [ht1, ht2]
    ring
  have hsd_eq : symDiv j₀ = jetDivV j₀ :=
    (symDiv_eq_jetDivV h0s0 h0s1 (le_of_lt h3_j0) (le_of_lt h5_j0)).symm
  have hpos_eq : posDet (mat2Det (jetMetricMat j₀)) = mat2Det (jetMetricMat j₀) :=
    posDet_eq_of_mem (le_of_lt h3_j0) (le_of_lt h5_j0)
  rw [hdivL, ← add_assoc, hsum_fderiv,
    fderiv_scalarDensityLagrangian_apply h0s0 h0s1 hΔs0 hΔs1 h3_j0 h5_j0,
    hsymDivDeriv_zero, htr, scalarDensityLagrangian_apply, hsd_eq, hpos_eq]
  ring

/-- Off-shell Noether invariance identity `∑_K EL_K δφ_K - ∂_μ J^μ = 0` (`K = 0`) for
`scalarDensityLagrangian` across all smooth symmetric `2D` metrics with `det g ∈ (3, 5)`. -/
theorem offShell_diffeo_invariance_scalarDensity
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hg : ContDiff ℝ ∞ g) (hsymm : ∀ z, (g z).toBilinForm.IsSymm)
    (hdet3 : ∀ z, 3 < mat2Det (metricComp g · · z))
    (hdet5 : ∀ z, mat2Det (metricComp g · · z) < 5)
    {V ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hV : ∀ I, ContDiff ℝ ∞ (V I)) (hξ : ∀ a, ContDiff ℝ ∞ (ξ a))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ∑ K : Fin (2 * 2 + 2),
      eulerLagrangeExpr scalarDensityLagrangian (diffeoMatterConfig g V) K y *
        localSymmetryVariation (diffeoMatterSymCoeff g (vecFieldMatCoeff V)) ξ K y -
      spacetimeDiv (expandedCurrent
        (fullNoetherJetCoeff scalarDensityLagrangian (diffeoMatterConfig g V)
          (diffeoMatterSymCoeff g (vecFieldMatCoeff V)) diffeoCoordCoeff 0) ξ) y = 0 := by
  have hcfg : ∀ K, ContDiff ℝ ∞ (diffeoMatterConfig g V K) := contDiff_top_diffeoMatterConfig hg hV
  have hf_cd : ∀ K ν₁ k μ,
      ContDiff ℝ ∞ (diffeoMatterSymCoeff g (vecFieldMatCoeff V) K ν₁ k μ) :=
    contDiff_top_diffeoMatterSymCoeff hg (fun I a k μ ↦ contDiff_top_vecFieldMatCoeff hV I a k μ)
  have hδcfg : ∀ K, ContDiff ℝ ∞
      (localSymmetryVariation (diffeoMatterSymCoeff g (vecFieldMatCoeff V)) ξ K) :=
    contDiff_top_localSymmetryVariation hf_cd hξ
  have hexp : expandedCurrent
      (fullNoetherJetCoeff scalarDensityLagrangian (diffeoMatterConfig g V)
        (diffeoMatterSymCoeff g (vecFieldMatCoeff V)) diffeoCoordCoeff 0) ξ =
      boundaryCurrentB scalarDensityLagrangian (diffeoMatterConfig g V)
        (localSymmetryVariation (diffeoMatterSymCoeff g (vecFieldMatCoeff V)) ξ) ξ := by
    ext μ₀ z
    rw [expandedCurrent_fullNoetherJetCoeff contDiff_top_scalarDensityLagrangian hcfg hf_cd
      diffeoCoordCoeff 0 hξ, noetherCurrent_apply]
    have hx : expandedCurrent (diffeoCoordCoeff (D := 2) (P := max 1 1 + 0)) ξ = ξ := by
      ext μ' w; exact expandedCurrent_diffeoCoordCoeff ξ μ' w
    have hk0 : expandedCurrent (D := 2) (A := 2) (P := max 1 1 + 0) 0 ξ = 0 := by
      ext μ' w; simp [expandedCurrent_apply]
    rw [hx, hk0, Pi.zero_apply, Pi.zero_apply, add_zero]
  rw [hexp]
  have hvar := lagrangian_variation_eq_eulerLagrange_sub_div contDiff_top_scalarDensityLagrangian
    hcfg hδcfg hξ y
  have hinv := scalarDensityLagrangian_diffeo_fderiv_add_div hg hsymm hdet3 hdet5 hV hξ y
  linarith [hvar, hinv]

end Papers.arxiv_2508_10540
