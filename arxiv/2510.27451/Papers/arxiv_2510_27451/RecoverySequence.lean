module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27451.GammaApprox
public import Papers.arxiv_2510_27451.KernelDiscrepancy

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Glued Recovery Construction and Admissibility Lemma

This module formalizes the four-variable kernel-glued recovery construction (`\lambda_n`, `z_n`,
`\zeta_n`, `(\gamma_n, q_n)`), its Jensen $L^2$ contraction, and Lemma 1 (`\label{ssec:limsup}`,
admissibility `(\gamma_n, q_n) \in \Gamma Q(\mu_n, \nu_n)`) from Section 6.3 of Karol Bołbotowski,
*"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_27451.recoveryGlueKernel`,
  `Papers.arxiv_2510_27451.recoveryGlueMeasure`,
  `Papers.arxiv_2510_27451.recoveryDrift`,
  `Papers.arxiv_2510_27451.recoveryCondDrift`,
  `Papers.arxiv_2510_27451.recoveryMeasurePair`,
  `Papers.arxiv_2510_27451.recoveryPair`: the glued four-point plan $\lambda_n$, drift $z_n$,
  conditional drift $\zeta_n$, and recovery pair $(\gamma_n, q_n)$ (`L1816–1835`).
* `Papers.arxiv_2510_27451.memLp_two_and_integral_norm_sq_recoveryCondDrift_le`: Jensen $L^2$
  contraction $\int \|\zeta_n\|^2\,\mathrm{d}\gamma_n \le \int \|z_n\|^2\,\mathrm{d}\lambda_n$
  (`L1900–1902`).
* `Papers.arxiv_2510_27451.recoveryPair_mem_bimartingalePairs`,
  `Papers.arxiv_2510_27451.isFeasiblePair_recoveryPair`: Lemma 1 (`L1838–1854`, admissibility
  $(\gamma_n, q_n) \in \Gamma Q(\mu_n, \nu_n)$).

## Source correspondence

* Section `\label{ssec:limsup}` (`L1816–1854`, `L1900–1902`).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

/-! ### Glued four-point plan $\lambda_n$, drift $z_n$, and conditional drift $\zeta_n$ -/

section GluedConstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Product conditional kernel $(x, y) \mapsto \hat{\gamma}_x \otimes \check{\gamma}_y$ built from
the regular conditional kernels of $\hat{\gamma}$ and $\check{\gamma}$ (`L1817–1823`). -/
@[expose] noncomputable def recoveryGlueKernel (γHat γCheck : Measure (E × E))
    [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    Kernel (E × E) (E × E) :=
  (γHat.condKernel.comap Prod.fst measurable_fst) ×ₖ
    (γCheck.condKernel.comap Prod.snd measurable_snd)

/-- Definitional unfolding of `recoveryGlueKernel`. -/
lemma recoveryGlueKernel_def (γHat γCheck : Measure (E × E))
    [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    recoveryGlueKernel γHat γCheck =
      (γHat.condKernel.comap Prod.fst measurable_fst) ×ₖ
        (γCheck.condKernel.comap Prod.snd measurable_snd) :=
  rfl

/-- `recoveryGlueKernel` is a Markov kernel. -/
instance instIsMarkovKernelRecoveryGlueKernel (γHat γCheck : Measure (E × E))
    [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    IsMarkovKernel (recoveryGlueKernel γHat γCheck) := by
  rw [recoveryGlueKernel_def]
  infer_instance

/-- Pointwise evaluation of `recoveryGlueKernel`:
`(recoveryGlueKernel γHat γCheck) xy = (γHat.condKernel xy.1).prod (γCheck.condKernel xy.2)`. -/
lemma recoveryGlueKernel_apply (γHat γCheck : Measure (E × E))
    [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] (xy : E × E) :
    recoveryGlueKernel γHat γCheck xy =
      (γHat.condKernel xy.1).prod (γCheck.condKernel xy.2) := by
  rw [recoveryGlueKernel_def, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]

/-- Glued four-variable measure $\lambda = \gamma \otimes (\hat{\gamma}_x \otimes \check{\gamma}_y)$
on $(E \times E) \times (E \times E)$ with coordinates $((x, y), (\xi, \eta))$ (`L1821–1823`). -/
@[expose] noncomputable def recoveryGlueMeasure (γ γHat γCheck : Measure (E × E))
    [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    Measure ((E × E) × (E × E)) :=
  γ ⊗ₘ recoveryGlueKernel γHat γCheck

/-- Definitional unfolding of `recoveryGlueMeasure`. -/
lemma recoveryGlueMeasure_def (γ γHat γCheck : Measure (E × E))
    [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    recoveryGlueMeasure γ γHat γCheck = γ ⊗ₘ recoveryGlueKernel γHat γCheck :=
  rfl

/-- When `γ` is a finite measure, `recoveryGlueMeasure γ γHat γCheck` is finite. -/
instance instIsFiniteMeasureRecoveryGlueMeasure (γ γHat γCheck : Measure (E × E))
    [IsFiniteMeasure γ] [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    IsFiniteMeasure (recoveryGlueMeasure γ γHat γCheck) := by
  rw [recoveryGlueMeasure_def]
  infer_instance

/-- When `γ` is a probability measure, `recoveryGlueMeasure γ γHat γCheck` is a probability
measure. -/
instance instIsProbabilityMeasureRecoveryGlueMeasure (γ γHat γCheck : Measure (E × E))
    [IsProbabilityMeasure γ] [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    IsProbabilityMeasure (recoveryGlueMeasure γ γHat γCheck) := by
  rw [recoveryGlueMeasure_def]
  infer_instance

/-- First marginal of `recoveryGlueMeasure`: `λ.fst = γ` (`\pi_{1,3} \# \lambda_n = \gamma`). -/
@[simp] lemma fst_recoveryGlueMeasure (γ γHat γCheck : Measure (E × E))
    [SFinite γ] [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    (recoveryGlueMeasure γ γHat γCheck).fst = γ := by
  rw [recoveryGlueMeasure_def, Measure.fst_compProd]

/-- Marginal `(x, ξ)` of `recoveryGlueMeasure`:
`λ.map (fun p ↦ (p.1.1, p.2.1)) = γHat` (`\pi_{1,2} \# \lambda_n = \hat{\gamma}_n`). -/
lemma map_fst_fst_recoveryGlueMeasure {μ ν μ' : Measure E} [IsFiniteMeasure μ]
    {γ γHat : Measure (E × E)} (γCheck : Measure (E × E))
    [IsFiniteMeasure γCheck] (hcoup : TauCeti.IsCoupling γ μ ν)
    (hcoupHat : TauCeti.IsCoupling γHat μ μ') :
    have := hcoup.isFiniteMeasure
    have := hcoupHat.isFiniteMeasure
    (recoveryGlueMeasure γ γHat γCheck).map (fun p : (E × E) × (E × E) ↦ (p.1.1, p.2.1)) =
      γHat := by
  have := hcoup.isFiniteMeasure
  have := hcoupHat.isFiniteMeasure
  let π₁₂ : (E × E) × (E × E) → E × E := fun p ↦ (p.1.1, p.2.1)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.fst.prodMk measurable_snd.fst
  ext s hs
  rw [Measure.map_apply hπ₁₂ hs, recoveryGlueMeasure_def, Measure.compProd_apply (hπ₁₂ hs)]
  have hsec : ∀ xy : E × E,
      recoveryGlueKernel γHat γCheck xy (Prod.mk xy ⁻¹' (π₁₂ ⁻¹' s)) =
        γHat.condKernel xy.1 (Prod.mk xy.1 ⁻¹' s) := fun xy ↦ by
    have hpre : Prod.mk xy ⁻¹' (π₁₂ ⁻¹' s) = (Prod.mk xy.1 ⁻¹' s) ×ˢ Set.univ := by
      ext ξη; simp [π₁₂]
    rw [hpre, recoveryGlueKernel_apply, Measure.prod_prod, measure_univ, mul_one]
  simp_rw [hsec]
  rw [hcoup.lintegral_comp_fst (Kernel.measurable_kernel_prodMk_left hs).aemeasurable,
    ← Measure.compProd_apply hs, hcoupHat.compProd_condKernel]

/-- Swap symmetry of `recoveryGlueMeasure` under simultaneous coordinate swaps `(x, y) ↦ (y, x)`
and `(ξ, η) ↦ (η, ξ)`. -/
lemma map_swap_prodMap_recoveryGlueMeasure (γ γHat γCheck : Measure (E × E))
    [IsFiniteMeasure γ] [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    (recoveryGlueMeasure γ γHat γCheck).map (Prod.map Prod.swap Prod.swap) =
      recoveryGlueMeasure (γ.map Prod.swap) γCheck γHat := by
  have hsw : Measurable (Prod.map (Prod.swap : E × E → E × E) (Prod.swap : E × E → E × E)) :=
    measurable_swap.prodMap measurable_swap
  ext s hs
  rw [Measure.map_apply hsw hs, recoveryGlueMeasure_def, Measure.compProd_apply (hsw hs),
    recoveryGlueMeasure_def, Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_swap]
  refine lintegral_congr fun xy ↦ ?_
  have hpre : Prod.mk xy ⁻¹' (Prod.map Prod.swap Prod.swap ⁻¹' s) =
      Prod.swap ⁻¹' (Prod.mk xy.swap ⁻¹' s) := by
    ext ξη; simp [Prod.map]
  rw [hpre, ← Measure.map_apply measurable_swap (measurable_prodMk_left hs),
    recoveryGlueKernel_apply, Measure.prod_swap, recoveryGlueKernel_apply,
    Prod.fst_swap, Prod.snd_swap]

/-- Marginal `(y, η)` of `recoveryGlueMeasure`:
`λ.map (fun p ↦ (p.1.2, p.2.2)) = γCheck` (`\pi_{3,4} \# \lambda_n = \check{\gamma}_n`). -/
lemma map_snd_snd_recoveryGlueMeasure {μ ν ν' : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {γ γCheck : Measure (E × E)} (γHat : Measure (E × E))
    [IsFiniteMeasure γHat] (hcoup : TauCeti.IsCoupling γ μ ν)
    (hcoupCheck : TauCeti.IsCoupling γCheck ν ν') :
    have := hcoup.isFiniteMeasure
    have := hcoupCheck.isFiniteMeasure
    (recoveryGlueMeasure γ γHat γCheck).map (fun p : (E × E) × (E × E) ↦ (p.1.2, p.2.2)) =
      γCheck := by
  have := hcoup.isFiniteMeasure
  have := hcoupCheck.isFiniteMeasure
  let π₁₂ : (E × E) × (E × E) → E × E := fun p ↦ (p.1.1, p.2.1)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.fst.prodMk measurable_snd.fst
  have hsw : Measurable (Prod.map (Prod.swap : E × E → E × E) (Prod.swap : E × E → E × E)) :=
    measurable_swap.prodMap measurable_swap
  have hcomp : (fun p : (E × E) × (E × E) ↦ (p.1.2, p.2.2)) =
      π₁₂ ∘ Prod.map Prod.swap Prod.swap := rfl
  dsimp only
  rw [hcomp, ← Measure.map_map hπ₁₂ hsw, map_swap_prodMap_recoveryGlueMeasure]
  exact map_fst_fst_recoveryGlueMeasure γHat hcoup.swap hcoupCheck

/-- The `(ξ, η)` marginal `γₙ := (recoveryGlueMeasure γ γHat γCheck).snd` is a coupling of `μ'`
and `ν'` (`\pi_{2,4} \# \lambda_n \in \Gamma(\mu_n, \nu_n)`). -/
lemma isCoupling_snd_recoveryGlueMeasure {μ ν μ' ν' : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {γ γHat γCheck : Measure (E × E)} (hcoup : TauCeti.IsCoupling γ μ ν)
    (hcoupHat : TauCeti.IsCoupling γHat μ μ')
    (hcoupCheck : TauCeti.IsCoupling γCheck ν ν') :
    have := hcoup.isFiniteMeasure
    have := hcoupHat.isFiniteMeasure
    have := hcoupCheck.isFiniteMeasure
    TauCeti.IsCoupling (recoveryGlueMeasure γ γHat γCheck).snd μ' ν' := by
  have := hcoup.isFiniteMeasure
  have := hcoupHat.isFiniteMeasure
  have := hcoupCheck.isFiniteMeasure
  let π₁₂ : (E × E) × (E × E) → E × E := fun p ↦ (p.1.1, p.2.1)
  let π₃₄ : (E × E) × (E × E) → E × E := fun p ↦ (p.1.2, p.2.2)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.fst.prodMk measurable_snd.fst
  have hπ₃₄ : Measurable π₃₄ := measurable_fst.snd.prodMk measurable_snd.snd
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_snd]
    have heq : (Prod.fst ∘ Prod.snd : (E × E) × (E × E) → E) = Prod.snd ∘ π₁₂ := rfl
    rw [heq, ← Measure.map_map measurable_snd hπ₁₂,
      map_fst_fst_recoveryGlueMeasure γCheck hcoup hcoupHat, ← Measure.snd, hcoupHat.snd_eq]
  · rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd]
    have heq : (Prod.snd ∘ Prod.snd : (E × E) × (E × E) → E) = Prod.snd ∘ π₃₄ := rfl
    rw [heq, ← Measure.map_map measurable_snd hπ₃₄,
      map_snd_snd_recoveryGlueMeasure γHat hcoup hcoupCheck, ← Measure.snd, hcoupCheck.snd_eq]

/-- Four-variable drift $z_n((x, y), (\xi, \eta)) = \zeta(x, y) + \hat{\zeta}(x, \xi) +
\check{\zeta}(y, \eta) - x - y$ (`L1829–1831`). -/
@[expose] def recoveryDrift (ζ ζHat ζCheck : E × E → E) (p : (E × E) × (E × E)) : E :=
  ζ p.1 + ζHat (p.1.1, p.2.1) + ζCheck (p.1.2, p.2.2) - p.1.1 - p.1.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `recoveryDrift`. -/
lemma recoveryDrift_apply (ζ ζHat ζCheck : E × E → E) (p : (E × E) × (E × E)) :
    recoveryDrift ζ ζHat ζCheck p =
      ζ p.1 + ζHat (p.1.1, p.2.1) + ζCheck (p.1.2, p.2.2) - p.1.1 - p.1.2 :=
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Decomposition of `recoveryDrift` as `ζ(x, y) + (ζHat(x, ξ) - x) + (ζCheck(y, η) - y)`. -/
lemma recoveryDrift_eq_add_sub (ζ ζHat ζCheck : E × E → E) (p : (E × E) × (E × E)) :
    recoveryDrift ζ ζHat ζCheck p =
      ζ p.1 + (ζHat (p.1.1, p.2.1) - p.1.1) + (ζCheck (p.1.2, p.2.2) - p.1.2) := by
  rw [recoveryDrift_apply]
  abel

/-- Measurability of `recoveryDrift`. -/
lemma measurable_recoveryDrift {ζ ζHat ζCheck : E × E → E}
    (hζ : Measurable ζ) (hζHat : Measurable ζHat) (hζCheck : Measurable ζCheck) :
    Measurable (recoveryDrift ζ ζHat ζCheck) := by
  unfold recoveryDrift
  exact ((((hζ.comp measurable_fst).add
    (hζHat.comp (measurable_fst.fst.prodMk measurable_snd.fst))).add
    (hζCheck.comp (measurable_fst.snd.prodMk measurable_snd.snd))).sub
    measurable_fst.fst).sub measurable_fst.snd

/-- Square-integrability `MemLp (recoveryDrift ζ ζHat ζCheck) 2 λ` under `L²` marginals and
`L²` densities. -/
lemma memLp_two_recoveryDrift {μ ν μ' ν' : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {γ γHat γCheck : Measure (E × E)}
    (hcoup : TauCeti.IsCoupling γ μ ν)
    (hcoupHat : TauCeti.IsCoupling γHat μ μ')
    (hcoupCheck : TauCeti.IsCoupling γCheck ν ν')
    {ζ ζHat ζCheck : E × E → E}
    (hζ : MemLp ζ 2 γ) (hζHat : MemLp ζHat 2 γHat) (hζCheck : MemLp ζCheck 2 γCheck) :
    have := hcoup.isFiniteMeasure
    have := hcoupHat.isFiniteMeasure
    have := hcoupCheck.isFiniteMeasure
    MemLp (recoveryDrift ζ ζHat ζCheck) 2 (recoveryGlueMeasure γ γHat γCheck) := by
  have := hcoup.isFiniteMeasure
  have := hcoupHat.isFiniteMeasure
  have := hcoupCheck.isFiniteMeasure
  let lam := recoveryGlueMeasure γ γHat γCheck
  have hfst : lam.map Prod.fst = γ := fst_recoveryGlueMeasure γ γHat γCheck
  have h12 : lam.map (fun p : (E × E) × (E × E) ↦ (p.1.1, p.2.1)) = γHat :=
    map_fst_fst_recoveryGlueMeasure γCheck hcoup hcoupHat
  have h34 : lam.map (fun p : (E × E) × (E × E) ↦ (p.1.2, p.2.2)) = γCheck :=
    map_snd_snd_recoveryGlueMeasure γHat hcoup hcoupCheck
  have h1 : MemLp (fun p : (E × E) × (E × E) ↦ ζ p.1) 2 lam :=
    (memLp_map_measure_iff (hfst ▸ hζ.aestronglyMeasurable) measurable_fst.aemeasurable).mp
      (hfst ▸ hζ)
  have h2 : MemLp (fun p : (E × E) × (E × E) ↦ ζHat (p.1.1, p.2.1)) 2 lam :=
    (memLp_map_measure_iff (h12 ▸ hζHat.aestronglyMeasurable)
      (measurable_fst.fst.prodMk measurable_snd.fst).aemeasurable).mp (h12 ▸ hζHat)
  have h3 : MemLp (fun p : (E × E) × (E × E) ↦ ζCheck (p.1.2, p.2.2)) 2 lam :=
    (memLp_map_measure_iff (h34 ▸ hζCheck.aestronglyMeasurable)
      (measurable_fst.snd.prodMk measurable_snd.snd).aemeasurable).mp (h34 ▸ hζCheck)
  have hx_γ : MemLp (Prod.fst : E × E → E) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rw [← Measure.fst, hcoup.fst_eq]; exact hμ2)
  have hy_γ : MemLp (Prod.snd : E × E → E) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rw [← Measure.snd, hcoup.snd_eq]; exact hν2)
  have h4 : MemLp (fun p : (E × E) × (E × E) ↦ p.1.1) 2 lam :=
    (memLp_map_measure_iff (hfst ▸ hx_γ.aestronglyMeasurable) measurable_fst.aemeasurable).mp
      (hfst ▸ hx_γ)
  have h5 : MemLp (fun p : (E × E) × (E × E) ↦ p.1.2) 2 lam :=
    (memLp_map_measure_iff (hfst ▸ hy_γ.aestronglyMeasurable) measurable_fst.aemeasurable).mp
      (hfst ▸ hy_γ)
  exact (((h1.add h2).add h3).sub h4).sub h5

/-- Conditioned drift $\zeta_n(\xi, \eta) = \iint z_n((x, y), (\xi, \eta))\,
\lambda^n_{\xi,\eta}(\mathrm{d}x\mathrm{d}y)$ obtained via the conditional kernel of
`λ.map Prod.swap` (`L1832–1835`). -/
@[expose] noncomputable def recoveryCondDrift (lam : Measure ((E × E) × (E × E)))
    [IsFiniteMeasure lam] (z : (E × E) × (E × E) → E) (ξη : E × E) : E :=
  ∫ xy : E × E, z (xy, ξη) ∂((lam.map Prod.swap).condKernel ξη)

/-- Definitional unfolding of `recoveryCondDrift`. -/
lemma recoveryCondDrift_apply (lam : Measure ((E × E) × (E × E))) [IsFiniteMeasure lam]
    (z : (E × E) × (E × E) → E) (ξη : E × E) :
    recoveryCondDrift lam z ξη =
      ∫ xy : E × E, z (xy, ξη) ∂((lam.map Prod.swap).condKernel ξη) :=
  rfl

/-- Measurability of `recoveryCondDrift lam z` when `z` is Borel measurable. -/
lemma measurable_recoveryCondDrift (lam : Measure ((E × E) × (E × E))) [IsFiniteMeasure lam]
    {z : (E × E) × (E × E) → E} (hz : Measurable z) :
    Measurable (recoveryCondDrift lam z) := by
  unfold recoveryCondDrift
  exact (hz.stronglyMeasurable.integral_kernel_prod_left'
    (κ := (lam.map Prod.swap).condKernel)).measurable

/-- Jensen `L²` contraction and `MemLp · 2` for `recoveryCondDrift`:
$\int \|\zeta_n(\xi, \eta)\|^2\,\mathrm{d}\gamma_n \le \int \|z_n\|^2\,\mathrm{d}\lambda_n$
(`L1900–1902`). -/
lemma memLp_two_and_integral_norm_sq_recoveryCondDrift_le
    (lam : Measure ((E × E) × (E × E))) [IsFiniteMeasure lam]
    {z : (E × E) × (E × E) → E} (hz_meas : Measurable z) (hz2 : MemLp z 2 lam) :
    MemLp (recoveryCondDrift lam z) 2 lam.snd ∧
      ∫ ξη : E × E, ‖recoveryCondDrift lam z ξη‖ ^ 2 ∂lam.snd ≤
        ∫ p : (E × E) × (E × E), ‖z p‖ ^ 2 ∂lam := by
  let lam' : Measure ((E × E) × (E × E)) := lam.map Prod.swap
  have hfst_lam' : lam'.fst = lam.snd := Measure.fst_map_swap
  let z' : (E × E) × (E × E) → E := z ∘ Prod.swap
  have hz'_meas : Measurable z' := hz_meas.comp measurable_swap
  have hz_sq : Integrable (fun p : (E × E) × (E × E) ↦ ‖z p‖ ^ 2) lam :=
    hz2.integrable_norm_pow two_ne_zero
  have hz'_lp : MemLp z' 2 lam' :=
    (memLp_map_measure_iff hz'_meas.aestronglyMeasurable measurable_swap.aemeasurable).mpr
      (by simpa [z', Function.comp_def] using hz2)
  have hz'_int : Integrable z' lam' := hz'_lp.integrable one_le_two
  have hz'_sq : Integrable (fun q : (E × E) × (E × E) ↦ ‖z' q‖ ^ 2) lam' :=
    hz'_lp.integrable_norm_pow two_ne_zero
  have hcond_meas : Measurable (recoveryCondDrift lam z) :=
    measurable_recoveryCondDrift lam hz_meas
  have hpt_jensen : ∀ᵐ ξη ∂lam.snd,
      ‖recoveryCondDrift lam z ξη‖ ^ 2 ≤
        ∫ xy : E × E, ‖z (xy, ξη)‖ ^ 2 ∂(lam'.condKernel ξη) := by
    rw [← hfst_lam']
    filter_upwards [hz'_int.condKernel_ae, hz'_sq.condKernel_ae] with ξη h1 h2
    have hprob : IsProbabilityMeasure (lam'.condKernel ξη) :=
      IsMarkovKernel.isProbabilityMeasure ξη
    have h1_norm : Integrable (fun xy : E × E ↦ ‖z (xy, ξη)‖) (lam'.condKernel ξη) :=
      h1.norm
    have hle1 : ‖recoveryCondDrift lam z ξη‖ ^ 2 ≤
        (∫ xy : E × E, ‖z (xy, ξη)‖ ∂(lam'.condKernel ξη)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
    set m : ℝ := ∫ xy : E × E, ‖z (xy, ξη)‖ ∂(lam'.condKernel ξη)
    have hvar_nn : 0 ≤ ∫ xy : E × E, (‖z (xy, ξη)‖ - m) ^ 2 ∂(lam'.condKernel ξη) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hvar_eq : ∫ xy : E × E, (‖z (xy, ξη)‖ - m) ^ 2 ∂(lam'.condKernel ξη) =
        (∫ xy : E × E, ‖z (xy, ξη)‖ ^ 2 ∂(lam'.condKernel ξη)) - m ^ 2 := by
      have h2' : Integrable (fun xy : E × E ↦ ‖z (xy, ξη)‖ ^ 2) (lam'.condKernel ξη) := h2
      have hsub_int : Integrable (fun xy : E × E ↦ ‖z (xy, ξη)‖ ^ 2 - 2 * m * ‖z (xy, ξη)‖)
          (lam'.condKernel ξη) := h2'.sub (h1_norm.const_mul (2 * m))
      have hexp : (fun xy : E × E ↦ (‖z (xy, ξη)‖ - m) ^ 2) =
          fun xy ↦ (‖z (xy, ξη)‖ ^ 2 - 2 * m * ‖z (xy, ξη)‖) + m ^ 2 := by
        ext xy; ring
      rw [hexp, integral_add hsub_int (integrable_const _),
        integral_sub h2' (h1_norm.const_mul (2 * m)), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      ring
    exact hle1.trans (by linarith)
  have hrhs_int : Integrable
      (fun ξη : E × E ↦ ∫ xy : E × E, ‖z (xy, ξη)‖ ^ 2 ∂(lam'.condKernel ξη)) lam.snd := by
    rw [← hfst_lam']
    exact hz'_sq.integral_condKernel
  have hcond_sq_int : Integrable (fun ξη : E × E ↦ ‖recoveryCondDrift lam z ξη‖ ^ 2) lam.snd := by
    refine hrhs_int.mono' (hcond_meas.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hpt_jensen] with ξη hξη
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hξη
  have hcond_lp : MemLp (recoveryCondDrift lam z) 2 lam.snd :=
    (memLp_two_iff_integrable_sq_norm hcond_meas.aestronglyMeasurable).mpr hcond_sq_int
  refine ⟨hcond_lp, ?_⟩
  have hmono : ∫ ξη : E × E, ‖recoveryCondDrift lam z ξη‖ ^ 2 ∂lam.snd ≤
      ∫ ξη : E × E, (∫ xy : E × E, ‖z (xy, ξη)‖ ^ 2 ∂(lam'.condKernel ξη)) ∂lam.snd :=
    integral_mono_ae hcond_sq_int hrhs_int hpt_jensen
  have hdisint : ∫ ξη : E × E, (∫ xy : E × E, ‖z (xy, ξη)‖ ^ 2 ∂(lam'.condKernel ξη)) ∂lam.snd =
      ∫ p : (E × E) × (E × E), ‖z p‖ ^ 2 ∂lam := by
    rw [← hfst_lam']
    exact (Measure.integral_condKernel hz'_sq).trans
      (integral_map measurable_swap.aemeasurable hz'_sq.1)
  exact hmono.trans_eq hdisint

/-- Identity `qₙ = (λ.withDensityᵥ zₙ).map Prod.snd` relating the conditioned vector measure
`γₙ.withDensityᵥ ζₙ` to the second-marginal pushforward of `zₙ λ` (`L1834–1846`). -/
lemma withDensityᵥ_recoveryCondDrift_eq_map_snd
    (lam : Measure ((E × E) × (E × E))) [IsFiniteMeasure lam]
    {z : (E × E) × (E × E) → E} (hz_meas : Measurable z) (hz_int : Integrable z lam) :
    lam.snd.withDensityᵥ (recoveryCondDrift lam z) =
      (lam.withDensityᵥ z).map Prod.snd := by
  let lam' : Measure ((E × E) × (E × E)) := lam.map Prod.swap
  have hfst_lam' : lam'.fst = lam.snd := Measure.fst_map_swap
  let z' : (E × E) × (E × E) → E := z ∘ Prod.swap
  have hz'_meas : Measurable z' := hz_meas.comp measurable_swap
  have hz'_int : Integrable z' lam' :=
    (integrable_map_measure hz'_meas.aestronglyMeasurable measurable_swap.aemeasurable).mpr
      (by simpa [z', Function.comp_def] using hz_int)
  have hcond_int : Integrable (recoveryCondDrift lam z) lam.snd := by
    rw [← hfst_lam']
    exact hz'_int.integral_condKernel
  ext s hs
  rw [withDensityᵥ_apply hcond_int hs, VectorMeasure.map_apply _ measurable_snd hs,
    withDensityᵥ_apply hz_int (measurable_snd hs)]
  have hpre : Prod.swap ⁻¹' (s ×ˢ (Set.univ : Set (E × E))) = Prod.snd ⁻¹' s := by
    ext p; simp
  have hcond_set : ∫ ξη in s, recoveryCondDrift lam z ξη ∂lam.snd =
      ∫ q in s ×ˢ Set.univ, z' q ∂lam' := by
    rw [← hfst_lam']
    exact Measure.setIntegral_condKernel_univ_right hs hz'_int.integrableOn
  rw [hcond_set, setIntegral_map (hs.prod MeasurableSet.univ) hz'_int.1
    measurable_swap.aemeasurable, hpre]
  rfl

/-- Unbundled glued recovery pair $(\gamma_n, q_n) = (\pi_{2,4}\#\lambda_n, \zeta_n \gamma_n)$
(`L1826–1835`). -/
@[expose] noncomputable def recoveryMeasurePair (γ : Measure (E × E)) (q : VectorMeasure (E × E) E)
    (γHat : Measure (E × E)) (qHat : VectorMeasure (E × E) E)
    (γCheck : Measure (E × E)) (qCheck : VectorMeasure (E × E) E)
    [IsFiniteMeasure γ] [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    Measure (E × E) × VectorMeasure (E × E) E :=
  let lam := recoveryGlueMeasure γ γHat γCheck
  let z := recoveryDrift (vecRnDeriv q γ) (vecRnDeriv qHat γHat) (vecRnDeriv qCheck γCheck)
  (lam.snd, lam.snd.withDensityᵥ (recoveryCondDrift lam z))

/-- Bundled recovery pair in `BimartingaleMeasurePair E`. -/
@[expose] noncomputable def recoveryPair (γ : Measure (E × E)) (q : VectorMeasure (E × E) E)
    (γHat : Measure (E × E)) (qHat : VectorMeasure (E × E) E)
    (γCheck : Measure (E × E)) (qCheck : VectorMeasure (E × E) E)
    [IsFiniteMeasure γ] [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    BimartingaleMeasurePair E :=
  let lam := recoveryGlueMeasure γ γHat γCheck
  let z := recoveryDrift (vecRnDeriv q γ) (vecRnDeriv qHat γHat) (vecRnDeriv qCheck γCheck)
  ⟨lam.snd.toSignedMeasure, lam.snd.withDensityᵥ (recoveryCondDrift lam z)⟩

/-- Definitional unfolding of `recoveryMeasurePair`. -/
lemma recoveryMeasurePair_def (γ : Measure (E × E)) (q : VectorMeasure (E × E) E)
    (γHat : Measure (E × E)) (qHat : VectorMeasure (E × E) E)
    (γCheck : Measure (E × E)) (qCheck : VectorMeasure (E × E) E)
    [IsFiniteMeasure γ] [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    recoveryMeasurePair γ q γHat qHat γCheck qCheck =
      let lam := recoveryGlueMeasure γ γHat γCheck
      let z := recoveryDrift (vecRnDeriv q γ) (vecRnDeriv qHat γHat) (vecRnDeriv qCheck γCheck)
      (lam.snd, lam.snd.withDensityᵥ (recoveryCondDrift lam z)) :=
  rfl

/-- Definitional unfolding of `recoveryPair`. -/
lemma recoveryPair_def (γ : Measure (E × E)) (q : VectorMeasure (E × E) E)
    (γHat : Measure (E × E)) (qHat : VectorMeasure (E × E) E)
    (γCheck : Measure (E × E)) (qCheck : VectorMeasure (E × E) E)
    [IsFiniteMeasure γ] [IsFiniteMeasure γHat] [IsFiniteMeasure γCheck] :
    recoveryPair γ q γHat qHat γCheck qCheck =
      let lam := recoveryGlueMeasure γ γHat γCheck
      let z := recoveryDrift (vecRnDeriv q γ) (vecRnDeriv qHat γHat) (vecRnDeriv qCheck γCheck)
      ⟨lam.snd.toSignedMeasure, lam.snd.withDensityᵥ (recoveryCondDrift lam z)⟩ :=
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Swap symmetry of `recoveryDrift`: swapping coordinates exchanges `(ζHat, ζCheck)` and
conjugates `ζ` by `Prod.swap`. -/
private lemma recoveryDrift_swap (ζ ζHat ζCheck : E × E → E) (p : (E × E) × (E × E)) :
    recoveryDrift ζ ζHat ζCheck (Prod.map Prod.swap Prod.swap p) =
      recoveryDrift (ζ ∘ Prod.swap) ζCheck ζHat p := by
  simp only [recoveryDrift_apply, Prod.map, Prod.fst_swap, Prod.snd_swap, Function.comp_apply]
  abel

/-! ### Lemma 1 (`L1838–1854`): admissibility $(\gamma_n, q_n) \in \Gamma Q(\mu_n, \nu_n)$ -/

/-- Helper checking the first-marginal vector coupling identity
`((λ.withDensityᵥ z).map Prod.snd).map Prod.fst = μ'.withDensityᵥ id` (`L1842–1853`). -/
private lemma map_fst_recoveryMeasurePair_snd_eq
    {μ ν μ' ν' : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hμ'2 : MemLp (id : E → E) 2 μ') (hν'2 : MemLp (id : E → E) 2 ν')
    {γ : Measure (E × E)} {q : VectorMeasure (E × E) E}
    {γHat : Measure (E × E)} {qHat : VectorMeasure (E × E) E}
    {γCheck : Measure (E × E)} {qCheck : VectorMeasure (E × E) E}
    (hp : (γ, q) ∈ bimartingalePairs μ ν)
    (hpHat : (γHat, qHat) ∈ bimartingalePairs μ μ')
    (hpCheck : (γCheck, qCheck) ∈ bimartingalePairs ν ν')
    (hζ2 : MemLp (vecRnDeriv q γ) 2 γ)
    (hζHat2 : MemLp (vecRnDeriv qHat γHat) 2 γHat)
    (hζCheck2 : MemLp (vecRnDeriv qCheck γCheck) 2 γCheck) :
    have : IsFiniteMeasure γ := (mem_bimartingalePairs_iff.mp hp).1.isFiniteMeasure
    have : IsFiniteMeasure γHat := (mem_bimartingalePairs_iff.mp hpHat).1.isFiniteMeasure
    have : IsFiniteMeasure γCheck := (mem_bimartingalePairs_iff.mp hpCheck).1.isFiniteMeasure
    ((recoveryGlueMeasure γ γHat γCheck).withDensityᵥ
      (recoveryDrift (vecRnDeriv q γ) (vecRnDeriv qHat γHat) (vecRnDeriv qCheck γCheck))).map
        (fun p : (E × E) × (E × E) ↦ p.2.1) =
      μ'.withDensityᵥ (id : E → E) := by
  have hcoup : TauCeti.IsCoupling γ μ ν := (mem_bimartingalePairs_iff.mp hp).1
  have hcoupHat : TauCeti.IsCoupling γHat μ μ' := (mem_bimartingalePairs_iff.mp hpHat).1
  have hcoupCheck : TauCeti.IsCoupling γCheck ν ν' := (mem_bimartingalePairs_iff.mp hpCheck).1
  have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
  have : IsFiniteMeasure γHat := hcoupHat.isFiniteMeasure
  have : IsFiniteMeasure γCheck := hcoupCheck.isFiniteMeasure
  have hμ_ffm : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
  have hν_ffm : HasFiniteFirstMoment ν :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩
  have hμ'_ffm : HasFiniteFirstMoment μ' :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ'2.integrable one_le_two⟩
  have hν'_ffm : HasFiniteFirstMoment ν' :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν'2.integrable one_le_two⟩
  let ζ := vecRnDeriv q γ
  let ζHat := vecRnDeriv qHat γHat
  let ζCheck := vecRnDeriv qCheck γCheck
  let lam := recoveryGlueMeasure γ γHat γCheck
  let z := recoveryDrift ζ ζHat ζCheck
  have hz2 : MemLp z 2 lam := memLp_two_recoveryDrift hμ2 hν2 hcoup hcoupHat hcoupCheck
    hζ2 hζHat2 hζCheck2
  have hz_int : Integrable z lam := hz2.integrable one_le_two
  ext s hs
  suffices hzero : ∀ v : E,
      ⟪v, ((lam.withDensityᵥ z).map (fun p : (E × E) × (E × E) ↦ p.2.1)) s -
        (μ'.withDensityᵥ (id : E → E)) s⟫ = 0 by
    have hself := hzero (((lam.withDensityᵥ z).map (fun p : (E × E) × (E × E) ↦ p.2.1)) s -
      (μ'.withDensityᵥ (id : E → E)) s)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  intro v
  let Φ : E → E := s.indicator fun _ ↦ v
  have hΦ_meas : Measurable Φ := measurable_const.indicator hs
  have hΦ_bd : ∀ x : E, ‖Φ x‖ ≤ ‖v‖ := fun x ↦ by
    by_cases hx : x ∈ s <;> simp [Φ, hx]
  let ΦHat : E → E := fun x ↦ ∫ ξ : E, Φ ξ ∂(γHat.condKernel x)
  have hΦHat_meas : Measurable ΦHat :=
    (hΦ_meas.stronglyMeasurable.integral_kernel).measurable
  have hΦHat_bd : ∀ x : E, ‖ΦHat x‖ ≤ ‖v‖ := fun x ↦ by
    have : IsProbabilityMeasure (γHat.condKernel x) := IsMarkovKernel.isProbabilityMeasure x
    have hΦ_int : Integrable Φ (γHat.condKernel x) :=
      Integrable.of_bound hΦ_meas.aestronglyMeasurable ‖v‖ (ae_of_all _ hΦ_bd)
    calc ‖∫ ξ : E, Φ ξ ∂(γHat.condKernel x)‖
        ≤ ∫ ξ : E, ‖Φ ξ‖ ∂(γHat.condKernel x) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : E, ‖v‖ ∂(γHat.condKernel x) :=
          integral_mono hΦ_int.norm (integrable_const ‖v‖) hΦ_bd
      _ = ‖v‖ := by rw [integral_const, probReal_univ, one_smul]
  have hlhs : ⟪v, ((lam.withDensityᵥ z).map (fun p : (E × E) × (E × E) ↦ p.2.1)) s⟫ =
      ∫ p : (E × E) × (E × E), ⟪Φ p.2.1, z p⟫ ∂lam := by
    have hm21 : Measurable (fun p : (E × E) × (E × E) ↦ p.2.1) := measurable_snd.fst
    rw [VectorMeasure.map_apply _ hm21 hs, withDensityᵥ_apply hz_int (hm21 hs),
      show ⟪v, ∫ p in (fun p : (E × E) × (E × E) ↦ p.2.1) ⁻¹' s, z p ∂lam⟫ =
        ∫ p in (fun p : (E × E) × (E × E) ↦ p.2.1) ⁻¹' s, ⟪v, z p⟫ ∂lam from
        ((innerSL ℝ v).integral_comp_comm hz_int.integrableOn).symm,
      ← integral_indicator (hm21 hs)]
    refine integral_congr_ae (ae_of_all lam fun p ↦ ?_)
    by_cases hp_s : p.2.1 ∈ s <;> simp [Φ, hp_s]
  have hrhs : ⟪v, (μ'.withDensityᵥ (id : E → E)) s⟫ = ∫ ξ : E, ⟪Φ ξ, ξ⟫ ∂μ' := by
    rw [withDensityᵥ_apply hμ'_ffm.integrable_id hs]
    have hid_eq : ∫ x in s, (id : E → E) x ∂μ' = ∫ ξ in s, ξ ∂μ' := rfl
    rw [hid_eq,
      show ⟪v, ∫ ξ in s, ξ ∂μ'⟫ = ∫ ξ in s, ⟪v, ξ⟫ ∂μ' from
        ((innerSL ℝ v).integral_comp_comm hμ'_ffm.integrable_id.integrableOn).symm,
      ← integral_indicator hs]
    refine integral_congr_ae (ae_of_all μ' fun ξ ↦ ?_)
    by_cases hξ_s : ξ ∈ s <;> simp [Φ, hξ_s]
  have hz_split : ∀ p : (E × E) × (E × E),
      ⟪Φ p.2.1, z p⟫ =
        ⟪Φ p.2.1, ζHat (p.1.1, p.2.1)⟫ +
          ⟪Φ p.2.1, ζ p.1 - p.1.1⟫ +
          ⟪Φ p.2.1, ζCheck (p.1.2, p.2.2) - p.1.2⟫ := fun p ↦ by
    have hz_eq : z p = ζHat (p.1.1, p.2.1) + (ζ p.1 - p.1.1) + (ζCheck (p.1.2, p.2.2) - p.1.2) := by
      dsimp only [z]; rw [recoveryDrift_apply]; abel
    rw [hz_eq, inner_add_right, inner_add_right]
  have h_int_bdd {g : (E × E) × (E × E) → E} (hg : Integrable g lam) :
      Integrable (fun p : (E × E) × (E × E) ↦ ⟪Φ p.2.1, g p⟫) lam := by
    refine (hg.norm.const_mul ‖v‖).mono'
      ((hΦ_meas.comp measurable_snd.fst).aestronglyMeasurable.inner (𝕜 := ℝ) hg.1)
      (ae_of_all lam fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hΦ_bd p.2.1) (norm_nonneg _))
  have hg1_int : Integrable (fun p : (E × E) × (E × E) ↦ ζHat (p.1.1, p.2.1)) lam := by
    have hm : Measurable (fun p : (E × E) × (E × E) ↦ (p.1.1, p.2.1)) :=
      measurable_fst.fst.prodMk measurable_snd.fst
    exact (integrable_map_measure (measurable_vecRnDeriv qHat γHat).aestronglyMeasurable
      hm.aemeasurable).mp (by
        rw [map_fst_fst_recoveryGlueMeasure γCheck hcoup hcoupHat]
        exact hζHat2.integrable one_le_two)
  have hg2_int : Integrable (fun p : (E × E) × (E × E) ↦ ζ p.1 - p.1.1) lam := by
    have hx_γ : Integrable (Prod.fst : E × E → E) γ :=
      hcoup.integrable_comp_fst hμ_ffm.integrable_id
    have hsub : Integrable (fun xy : E × E ↦ ζ xy - xy.1) γ :=
      (hζ2.integrable one_le_two).sub hx_γ
    have hfst : lam.map Prod.fst = γ := fst_recoveryGlueMeasure γ γHat γCheck
    exact (integrable_map_measure (hfst ▸ hsub.1) measurable_fst.aemeasurable).mp (hfst ▸ hsub)
  have hg3_int : Integrable (fun p : (E × E) × (E × E) ↦ ζCheck (p.1.2, p.2.2) - p.1.2) lam := by
    have hm : Measurable (fun p : (E × E) × (E × E) ↦ (p.1.2, p.2.2)) :=
      measurable_fst.snd.prodMk measurable_snd.snd
    have hy_γc : Integrable (Prod.fst : E × E → E) γCheck :=
      hcoupCheck.integrable_comp_fst hν_ffm.integrable_id
    have hsub : Integrable (fun yη : E × E ↦ ζCheck yη - yη.1) γCheck :=
      (hζCheck2.integrable one_le_two).sub hy_γc
    have hsnd : lam.map (fun p : (E × E) × (E × E) ↦ (p.1.2, p.2.2)) = γCheck :=
      map_snd_snd_recoveryGlueMeasure γHat hcoup hcoupCheck
    exact (integrable_map_measure (by rw [hsnd]; exact hsub.1) hm.aemeasurable).mp
      (by rw [hsnd]; exact hsub)
  have hi1 := h_int_bdd hg1_int
  have hi2 := h_int_bdd hg2_int
  have hi3 := h_int_bdd hg3_int
  have hterm1 : ∫ p : (E × E) × (E × E), ⟪Φ p.2.1, ζHat (p.1.1, p.2.1)⟫ ∂lam =
      ∫ ξ : E, ⟪Φ ξ, ξ⟫ ∂μ' := by
    have hm : Measurable (fun p : (E × E) × (E × E) ↦ (p.1.1, p.2.1)) :=
      measurable_fst.fst.prodMk measurable_snd.fst
    have hmap : ∫ p : (E × E) × (E × E), ⟪Φ p.2.1, ζHat (p.1.1, p.2.1)⟫ ∂lam =
        ∫ xξ : E × E, ⟪Φ xξ.2, ζHat xξ⟫ ∂γHat := by
      rw [← map_fst_fst_recoveryGlueMeasure γCheck hcoup hcoupHat]
      exact (integral_map hm.aemeasurable
        ((hΦ_meas.comp measurable_snd).aestronglyMeasurable.inner (𝕜 := ℝ)
          (measurable_vecRnDeriv qHat γHat).aestronglyMeasurable)).symm
    have hmart := ((bimartingalePairs_iff_moment_martingale hμ_ffm hμ'_ffm
      (mem_bimartingalePairs_iff.mp hpHat).2.2).mp hpHat).2.2 Φ hΦ_meas ⟨‖v‖, hΦ_bd⟩
    have ha : Integrable (fun xξ : E × E ↦ ⟪Φ xξ.2, ζHat xξ⟫) γHat := by
      refine ((hζHat2.integrable one_le_two).norm.const_mul ‖v‖).mono'
        ((hΦ_meas.comp measurable_snd).aestronglyMeasurable.inner (𝕜 := ℝ)
          (measurable_vecRnDeriv qHat γHat).aestronglyMeasurable)
        (ae_of_all γHat fun xξ ↦ (Real.norm_eq_abs _).trans_le
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hΦ_bd xξ.2) (norm_nonneg _))))
    have hb : Integrable (fun xξ : E × E ↦ ⟪Φ xξ.2, xξ.2⟫) γHat := by
      have h2 : Integrable (Prod.snd : E × E → E) γHat :=
        hcoupHat.integrable_comp_snd hμ'_ffm.integrable_id
      refine (h2.norm.const_mul ‖v‖).mono'
        ((hΦ_meas.comp measurable_snd).aestronglyMeasurable.inner (𝕜 := ℝ)
          continuous_snd.aestronglyMeasurable)
        (ae_of_all γHat fun xξ ↦ (Real.norm_eq_abs _).trans_le
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hΦ_bd xξ.2) (norm_nonneg _))))
    have hsub_eq : (fun xξ : E × E ↦ ⟪Φ xξ.2, ζHat xξ - xξ.2⟫) =
        fun xξ ↦ ⟪Φ xξ.2, ζHat xξ⟫ - ⟪Φ xξ.2, xξ.2⟫ := by
      ext xξ; exact inner_sub_right _ _ _
    rw [hsub_eq, integral_sub ha hb, sub_eq_zero] at hmart
    rw [hmap, hmart]
    exact hcoupHat.integral_comp_snd
      (hΦ_meas.aestronglyMeasurable.inner (𝕜 := ℝ) continuous_id.aestronglyMeasurable)
  have hterm2 : ∫ p : (E × E) × (E × E), ⟪Φ p.2.1, ζ p.1 - p.1.1⟫ ∂lam = 0 := by
    rw [show lam = γ ⊗ₘ recoveryGlueKernel γHat γCheck from rfl] at hi2 ⊢
    rw [Measure.integral_compProd hi2]
    have hinner : ∀ xy : E × E,
        ∫ ξη : E × E, ⟪Φ ξη.1, ζ xy - xy.1⟫ ∂(recoveryGlueKernel γHat γCheck xy) =
          ⟪ΦHat xy.1, ζ xy - xy.1⟫ := fun xy ↦ by
      have : IsProbabilityMeasure (γHat.condKernel xy.1) :=
        IsMarkovKernel.isProbabilityMeasure xy.1
      have : IsProbabilityMeasure (γCheck.condKernel xy.2) :=
        IsMarkovKernel.isProbabilityMeasure xy.2
      have hΦ_int_x : Integrable Φ (γHat.condKernel xy.1) :=
        Integrable.of_bound hΦ_meas.aestronglyMeasurable ‖v‖ (ae_of_all _ hΦ_bd)
      have h1 : Integrable (fun ξ : E ↦ ⟪Φ ξ, ζ xy - xy.1⟫) (γHat.condKernel xy.1) := by
        refine (hΦ_int_x.norm.const_mul ‖ζ xy - xy.1‖).mono'
          (hΦ_meas.aestronglyMeasurable.inner (𝕜 := ℝ) aestronglyMeasurable_const)
          (ae_of_all _ fun ξ ↦ ?_)
        rw [Real.norm_eq_abs, mul_comm]
        exact abs_real_inner_le_norm _ _
      have hprod_int : Integrable (fun ξη : E × E ↦ ⟪Φ ξη.1, ζ xy - xy.1⟫)
          ((γHat.condKernel xy.1).prod (γCheck.condKernel xy.2)) :=
        h1.comp_fst (γCheck.condKernel xy.2)
      rw [recoveryGlueKernel_apply, integral_prod _ hprod_int]
      simp_rw [integral_const, probReal_univ, one_smul]
      have hcomm : ∫ ξ : E, ⟪Φ ξ, ζ xy - xy.1⟫ ∂(γHat.condKernel xy.1) =
          ⟪∫ ξ : E, Φ ξ ∂(γHat.condKernel xy.1), ζ xy - xy.1⟫ := by
        have hrew : (fun ξ : E ↦ ⟪Φ ξ, ζ xy - xy.1⟫) =
            fun ξ ↦ innerSL ℝ (ζ xy - xy.1) (Φ ξ) := by
          ext ξ; exact real_inner_comm (ζ xy - xy.1) (Φ ξ)
        rw [hrew, ContinuousLinearMap.integral_comp_comm _ hΦ_int_x, innerSL_apply_apply,
          real_inner_comm]
      exact hcomm
    simp_rw [hinner]
    exact ((bimartingalePairs_iff_moment_martingale hμ_ffm hν_ffm
      (mem_bimartingalePairs_iff.mp hp).2.2).mp hp).2.1 ΦHat hΦHat_meas ⟨‖v‖, hΦHat_bd⟩
  have hterm3 : ∫ p : (E × E) × (E × E), ⟪Φ p.2.1, ζCheck (p.1.2, p.2.2) - p.1.2⟫ ∂lam = 0 := by
    have hbmCheck : IsBimartingale γCheck ζCheck ν ν' := by
      have hqCheck_wd : γCheck.withDensityᵥ ζCheck = qCheck :=
        (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq qCheck γCheck).mp
          (mem_bimartingalePairs_iff.mp hpCheck).2.2
      exact (isBimartingale_iff_mem_bimartingalePairs hν_ffm hν'_ffm
        (measurable_vecRnDeriv qCheck γCheck) (integrable_vecRnDeriv qCheck γCheck)).mpr
        (by rwa [hqCheck_wd])
    have hdisCheck : ∀ᵐ y ∂ν, ∫ η : E, ζCheck (y, η) ∂(γCheck.condKernel y) = y :=
      ((isBimartingale_iff_disintegration hν_ffm hν'_ffm).mp hbmCheck).2.2.2.1
    have hη_int_ν : ∀ᵐ y ∂ν, Integrable (fun η : E ↦ ζCheck (y, η) - y) (γCheck.condKernel y) := by
      have hy_γc : Integrable (Prod.fst : E × E → E) γCheck :=
        hcoupCheck.integrable_comp_fst hν_ffm.integrable_id
      have hsub : Integrable (fun yη : E × E ↦ ζCheck yη - yη.1) γCheck :=
        (integrable_vecRnDeriv qCheck γCheck).sub hy_γc
      simpa only [hcoupCheck.fst_eq] using hsub.condKernel_ae
    have hae_γ : ∀ᵐ xy ∂γ,
        (∫ η : E, ζCheck (xy.2, η) ∂(γCheck.condKernel xy.2) = xy.2) ∧
          Integrable (fun η : E ↦ ζCheck (xy.2, η) - xy.2) (γCheck.condKernel xy.2) :=
      hcoup.measurePreserving_snd.quasiMeasurePreserving.ae (hdisCheck.and hη_int_ν)
    rw [show lam = γ ⊗ₘ recoveryGlueKernel γHat γCheck from rfl] at hi3 ⊢
    rw [Measure.integral_compProd hi3]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_γ] with xy ⟨hy_mean, hy_int⟩
    have : IsProbabilityMeasure (γHat.condKernel xy.1) :=
      IsMarkovKernel.isProbabilityMeasure xy.1
    have : IsProbabilityMeasure (γCheck.condKernel xy.2) :=
      IsMarkovKernel.isProbabilityMeasure xy.2
    have hprod_int : Integrable (fun ξη : E × E ↦ ⟪Φ ξη.1, ζCheck (xy.2, ξη.2) - xy.2⟫)
        ((γHat.condKernel xy.1).prod (γCheck.condKernel xy.2)) := by
      have h2_meas : Measurable (fun ξη : E × E ↦ ζCheck (xy.2, ξη.2) - xy.2) :=
        ((measurable_vecRnDeriv qCheck γCheck).comp
          (measurable_const.prodMk measurable_snd)).sub measurable_const
      refine ((hy_int.norm.const_mul ‖v‖).comp_snd (γHat.condKernel xy.1)).mono'
        ((hΦ_meas.comp measurable_fst).aestronglyMeasurable.inner (𝕜 := ℝ)
          h2_meas.aestronglyMeasurable)
        (ae_of_all _ fun ξη ↦ (Real.norm_eq_abs _).trans_le
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hΦ_bd ξη.1) (norm_nonneg _))))
    have hη_zero : ∫ η : E, (ζCheck (xy.2, η) - xy.2) ∂(γCheck.condKernel xy.2) = 0 := by
      have h1 : Integrable (fun η : E ↦ ζCheck (xy.2, η)) (γCheck.condKernel xy.2) := by
        refine (hy_int.add (integrable_const xy.2)).congr (ae_of_all _ fun η ↦ ?_)
        dsimp only [Pi.add_apply]
        exact sub_add_cancel _ _
      rw [integral_sub h1 (integrable_const xy.2), integral_const, probReal_univ, one_smul,
        hy_mean, sub_self]
    rw [recoveryGlueKernel_apply, integral_prod _ hprod_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [show (fun η : E ↦ ⟪Φ ξ, ζCheck (xy.2, η) - xy.2⟫) =
        fun η ↦ innerSL ℝ (Φ ξ) (ζCheck (xy.2, η) - xy.2) from rfl,
      ContinuousLinearMap.integral_comp_comm _ hy_int, innerSL_apply_apply, hη_zero,
      inner_zero_right]
  have hi12 : Integrable
      (fun p : (E × E) × (E × E) ↦ ⟪Φ p.2.1, ζHat (p.1.1, p.2.1)⟫ + ⟪Φ p.2.1, ζ p.1 - p.1.1⟫)
      lam := hi1.add hi2
  rw [inner_sub_right, hlhs, hrhs,
    integral_congr_ae (ae_of_all lam hz_split),
    integral_add hi12 hi3, integral_add hi1 hi2,
    hterm1, hterm2, hterm3, add_zero, add_zero, sub_self]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- Composition law `(v.map f).map g = v.map (g ∘ f)` for vector measures. -/
private lemma vectorMeasure_map_comp {α β δ F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    (v : VectorMeasure α F) {f : α → β} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (v.map f).map g = v.map (g ∘ f) := by
  ext s hs
  rw [VectorMeasure.map_apply _ hg hs, VectorMeasure.map_apply _ hf (hg hs),
    VectorMeasure.map_apply _ (hg.comp hf) hs, Set.preimage_comp]

/-- **Admissibility of the glued recovery pair**: for every square-integrable triple `(γ, q) ∈
ΓQ(μ, ν)`, `(γHat, qHat) ∈ ΓQ(μ, μ')`, and `(γCheck, qCheck) ∈ ΓQ(ν, ν')`, the glued pair
`recoveryMeasurePair γ q γHat qHat γCheck qCheck` belongs to `bimartingalePairs μ' ν'`. -/
theorem recoveryPair_mem_bimartingalePairs
    {μ ν μ' ν' : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hμ'2 : MemLp (id : E → E) 2 μ') (hν'2 : MemLp (id : E → E) 2 ν')
    {γ : Measure (E × E)} {q : VectorMeasure (E × E) E}
    {γHat : Measure (E × E)} {qHat : VectorMeasure (E × E) E}
    {γCheck : Measure (E × E)} {qCheck : VectorMeasure (E × E) E}
    (hp : (γ, q) ∈ bimartingalePairs μ ν)
    (hpHat : (γHat, qHat) ∈ bimartingalePairs μ μ')
    (hpCheck : (γCheck, qCheck) ∈ bimartingalePairs ν ν')
    (hζ2 : MemLp (vecRnDeriv q γ) 2 γ)
    (hζHat2 : MemLp (vecRnDeriv qHat γHat) 2 γHat)
    (hζCheck2 : MemLp (vecRnDeriv qCheck γCheck) 2 γCheck) :
    have : IsFiniteMeasure γ := (mem_bimartingalePairs_iff.mp hp).1.isFiniteMeasure
    have : IsFiniteMeasure γHat := (mem_bimartingalePairs_iff.mp hpHat).1.isFiniteMeasure
    have : IsFiniteMeasure γCheck := (mem_bimartingalePairs_iff.mp hpCheck).1.isFiniteMeasure
    recoveryMeasurePair γ q γHat qHat γCheck qCheck ∈ bimartingalePairs μ' ν' := by
  have hcoup : TauCeti.IsCoupling γ μ ν := (mem_bimartingalePairs_iff.mp hp).1
  have hcoupHat : TauCeti.IsCoupling γHat μ μ' := (mem_bimartingalePairs_iff.mp hpHat).1
  have hcoupCheck : TauCeti.IsCoupling γCheck ν ν' := (mem_bimartingalePairs_iff.mp hpCheck).1
  have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
  have : IsFiniteMeasure γHat := hcoupHat.isFiniteMeasure
  have : IsFiniteMeasure γCheck := hcoupCheck.isFiniteMeasure
  let ζ := vecRnDeriv q γ
  let ζHat := vecRnDeriv qHat γHat
  let ζCheck := vecRnDeriv qCheck γCheck
  let lam := recoveryGlueMeasure γ γHat γCheck
  let z := recoveryDrift ζ ζHat ζCheck
  have hz_meas : Measurable z := measurable_recoveryDrift (measurable_vecRnDeriv q γ)
    (measurable_vecRnDeriv qHat γHat) (measurable_vecRnDeriv qCheck γCheck)
  have hz2 : MemLp z 2 lam := memLp_two_recoveryDrift hμ2 hν2 hcoup hcoupHat hcoupCheck
    hζ2 hζHat2 hζCheck2
  have hz_int : Integrable z lam := hz2.integrable one_le_two
  have hcoup_snd : TauCeti.IsCoupling lam.snd μ' ν' :=
    isCoupling_snd_recoveryGlueMeasure hcoup hcoupHat hcoupCheck
  have hwd_snd : lam.snd.withDensityᵥ (recoveryCondDrift lam z) =
      (lam.withDensityᵥ z).map Prod.snd :=
    withDensityᵥ_recoveryCondDrift_eq_map_snd lam hz_meas hz_int
  have hac : lam.snd.withDensityᵥ (recoveryCondDrift lam z) ≪ᵥ
      lam.snd.toENNRealVectorMeasure :=
    withDensityᵥ_absolutelyContinuous_toENNReal _ _
  dsimp only
  rw [recoveryMeasurePair_def, mem_bimartingalePairs_iff]
  dsimp only
  refine ⟨hcoup_snd, mem_couplingSpaceQ_iff.mpr ⟨?_, ?_⟩, hac⟩
  · rw [hwd_snd, vectorMeasure_map_comp _ measurable_snd measurable_fst]
    exact map_fst_recoveryMeasurePair_snd_eq hμ2 hν2 hμ'2 hν'2 hp hpHat hpCheck
      hζ2 hζHat2 hζCheck2
  · rw [hwd_snd, vectorMeasure_map_comp _ measurable_snd measurable_snd]
    let γSw := γ.map Prod.swap
    let qSw := (γ.withDensityᵥ ζ).map Prod.swap
    have hq_wd : γ.withDensityᵥ ζ = q :=
      (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq q γ).mp
        (mem_bimartingalePairs_iff.mp hp).2.2
    have hζ_sw_meas : Measurable (ζ ∘ Prod.swap) :=
      (measurable_vecRnDeriv q γ).comp measurable_swap
    have hζ_sw2 : MemLp (ζ ∘ Prod.swap) 2 γSw :=
      (memLp_map_measure_iff hζ_sw_meas.aestronglyMeasurable measurable_swap.aemeasurable).mpr
        (by simpa [Function.comp_def] using hζ2)
    have hζ_sw_int : Integrable (ζ ∘ Prod.swap) γSw := hζ_sw2.integrable one_le_two
    have hqSw_eq : qSw = γSw.withDensityᵥ (ζ ∘ Prod.swap) := by
      ext s hs
      rw [VectorMeasure.map_apply _ measurable_swap hs,
        withDensityᵥ_apply (hζ2.integrable one_le_two) (measurable_swap hs),
        withDensityᵥ_apply hζ_sw_int hs,
        setIntegral_map hs hζ_sw_int.1 measurable_swap.aemeasurable]
      simp only [Function.comp_apply, Prod.swap_swap]; rfl
    have hpSw : (γSw, qSw) ∈ bimartingalePairs ν μ := by
      have hp_mem := mem_bimartingalePairs_iff.mp hp
      have hpQ := mem_couplingSpaceQ_iff.mp hp_mem.2.1
      rw [mem_bimartingalePairs_iff, mem_couplingSpaceQ_iff]
      refine ⟨hcoup.swap, ⟨?_, ?_⟩, hqSw_eq ▸ withDensityᵥ_absolutelyContinuous_toENNReal _ _⟩
      · rw [show qSw = q.map Prod.swap by dsimp only [qSw]; rw [hq_wd],
          vectorMeasure_map_comp _ measurable_swap measurable_fst]
        exact hpQ.2
      · rw [show qSw = q.map Prod.swap by dsimp only [qSw]; rw [hq_wd],
          vectorMeasure_map_comp _ measurable_swap measurable_snd]
        exact hpQ.1
    have hae_rn_sw : vecRnDeriv qSw γSw =ᵐ[γSw] (ζ ∘ Prod.swap) :=
      (ae_eq_vecRnDeriv_of_withDensityᵥ_eq hζ_sw_int hqSw_eq.symm).symm
    have hrn_sw2 : MemLp (vecRnDeriv qSw γSw) 2 γSw := hζ_sw2.ae_eq hae_rn_sw.symm
    have hfst_sw := map_fst_recoveryMeasurePair_snd_eq hν2 hμ2 hν'2 hμ'2 hpSw hpCheck hpHat
      hrn_sw2 hζCheck2 hζHat2
    let sw4 : (E × E) × (E × E) → (E × E) × (E × E) := Prod.map Prod.swap Prod.swap
    have hsw4 : Measurable sw4 := measurable_swap.prodMap measurable_swap
    have hlam_sw : lam.map sw4 = recoveryGlueMeasure γSw γCheck γHat :=
      map_swap_prodMap_recoveryGlueMeasure γ γHat γCheck
    let zSw := recoveryDrift (vecRnDeriv qSw γSw) ζCheck ζHat
    have hzSw2 : MemLp zSw 2 (recoveryGlueMeasure γSw γCheck γHat) :=
      memLp_two_recoveryDrift hν2 hμ2 hcoup.swap hcoupCheck hcoupHat hrn_sw2 hζCheck2 hζHat2
    have hzSw_int : Integrable zSw (recoveryGlueMeasure γSw γCheck γHat) :=
      hzSw2.integrable one_le_two
    have hz_ae_sw : zSw =ᵐ[recoveryGlueMeasure γSw γCheck γHat]
        recoveryDrift (ζ ∘ Prod.swap) ζCheck ζHat := by
      have hae_fst : (fun p : (E × E) × (E × E) ↦ vecRnDeriv qSw γSw p.1) =ᵐ[
          recoveryGlueMeasure γSw γCheck γHat] fun p ↦ (ζ ∘ Prod.swap) p.1 := by
        have hmp : MeasurePreserving Prod.fst (recoveryGlueMeasure γSw γCheck γHat) γSw :=
          ⟨measurable_fst, fst_recoveryGlueMeasure γSw γCheck γHat⟩
        exact hmp.quasiMeasurePreserving.ae_eq_comp hae_rn_sw
      filter_upwards [hae_fst] with p hp_eq
      dsimp only [zSw, recoveryDrift] at hp_eq ⊢
      rw [hp_eq]
    ext s hs
    have h1 := congrArg (fun m : VectorMeasure E E ↦ m s) hfst_sw
    rw [VectorMeasure.map_apply _ measurable_snd.fst hs,
      withDensityᵥ_apply hzSw_int (measurable_snd.fst hs)] at h1
    have hcongr_sw : ∫ p in (fun p : (E × E) × (E × E) ↦ p.2.1) ⁻¹' s, zSw p
        ∂recoveryGlueMeasure γSw γCheck γHat =
        ∫ p in (fun p : (E × E) × (E × E) ↦ p.2.1) ⁻¹' s,
          recoveryDrift (ζ ∘ Prod.swap) ζCheck ζHat p ∂(lam.map sw4) := by
      rw [hlam_sw]
      exact setIntegral_congr_ae (measurable_snd.fst hs) (hz_ae_sw.mono fun _ hx _ ↦ hx)
    have hrw_map : ∫ p in (fun p : (E × E) × (E × E) ↦ p.2.1) ⁻¹' s,
          recoveryDrift (ζ ∘ Prod.swap) ζCheck ζHat p ∂(lam.map sw4) =
        ∫ p in (Prod.snd ∘ Prod.snd) ⁻¹' s, z p ∂lam := by
      have hmeas_d : Measurable (recoveryDrift (ζ ∘ Prod.swap) ζCheck ζHat) :=
        measurable_recoveryDrift hζ_sw_meas (measurable_vecRnDeriv qCheck γCheck)
          (measurable_vecRnDeriv qHat γHat)
      rw [setIntegral_map (measurable_snd.fst hs) hmeas_d.aestronglyMeasurable hsw4.aemeasurable]
      have hpre : sw4 ⁻¹' ((fun p : (E × E) × (E × E) ↦ p.2.1) ⁻¹' s) =
          (Prod.snd ∘ Prod.snd) ⁻¹' s := by
        ext p; simp [sw4, Prod.map]
      rw [hpre]
      refine setIntegral_congr_ae ((measurable_snd.comp measurable_snd) hs)
        (ae_of_all lam fun p _ ↦ ?_)
      simpa [sw4, Prod.map, z] using (recoveryDrift_swap ζ ζHat ζCheck (sw4 p)).symm
    rw [VectorMeasure.map_apply _ (measurable_snd.comp measurable_snd) hs,
      withDensityᵥ_apply hz_int ((measurable_snd.comp measurable_snd) hs),
      ← hrw_map, ← hcongr_sw, h1]

/-- Feasibility `isFeasiblePair μ' ν' (recoveryPair ...)` in `BimartingaleMeasurePair E`. -/
theorem isFeasiblePair_recoveryPair
    {μ ν μ' ν' : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hμ'2 : MemLp (id : E → E) 2 μ') (hν'2 : MemLp (id : E → E) 2 ν')
    {γ : Measure (E × E)} {q : VectorMeasure (E × E) E}
    {γHat : Measure (E × E)} {qHat : VectorMeasure (E × E) E}
    {γCheck : Measure (E × E)} {qCheck : VectorMeasure (E × E) E}
    (hp : (γ, q) ∈ bimartingalePairs μ ν)
    (hpHat : (γHat, qHat) ∈ bimartingalePairs μ μ')
    (hpCheck : (γCheck, qCheck) ∈ bimartingalePairs ν ν')
    (hζ2 : MemLp (vecRnDeriv q γ) 2 γ)
    (hζHat2 : MemLp (vecRnDeriv qHat γHat) 2 γHat)
    (hζCheck2 : MemLp (vecRnDeriv qCheck γCheck) 2 γCheck) :
    have : IsFiniteMeasure γ := (mem_bimartingalePairs_iff.mp hp).1.isFiniteMeasure
    have : IsFiniteMeasure γHat := (mem_bimartingalePairs_iff.mp hpHat).1.isFiniteMeasure
    have : IsFiniteMeasure γCheck := (mem_bimartingalePairs_iff.mp hpCheck).1.isFiniteMeasure
    isFeasiblePair μ' ν' (recoveryPair γ q γHat qHat γCheck qCheck) := by
  have : IsFiniteMeasure γ := (mem_bimartingalePairs_iff.mp hp).1.isFiniteMeasure
  have : IsFiniteMeasure γHat := (mem_bimartingalePairs_iff.mp hpHat).1.isFiniteMeasure
  have : IsFiniteMeasure γCheck := (mem_bimartingalePairs_iff.mp hpCheck).1.isFiniteMeasure
  have hmem := recoveryPair_mem_bimartingalePairs hμ2 hν2 hμ'2 hν'2 hp hpHat hpCheck
    hζ2 hζHat2 hζCheck2
  let lam := recoveryGlueMeasure γ γHat γCheck
  exact ⟨⟨lam.snd, inferInstance⟩, rfl, hmem⟩

end GluedConstruction

end Papers.arxiv_2510_27451


