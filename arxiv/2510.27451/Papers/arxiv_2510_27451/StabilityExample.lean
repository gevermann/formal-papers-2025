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

public import Papers.arxiv_2510_27451.GammaConvergence
public import Papers.arxiv_2510_27451.KernelDiscrepancy

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Demonstration of the Stabilization Effect for the Approximation of $(\mathrm{MOT})$

This module formalizes Section 7.3 (`\label{ex:stability}`, `bimartingale_arXiv.tex:2083-2141`) of
Karol Bołbotowski, *"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`),
under standard Lean axioms on `EuclideanSpace ℝ (Fin 2)` with `stabDistCost (x, y) = ‖x - y‖`:

1. **Limit marginals and strict uniqueness in $(\mathrm{MOT})$**: 0-indexed `stabX : Fin 2 → _` and
   `stabY : Fin 4 → _` represent $x_1, x_2$ and $y_1, \dots, y_4$. For `stabMu` and `stabNu`, both
   `stabOptPlan` ($\gamma$, cost $\frac{2}{3}$) and `stabSuboptPlan` ($\tilde\gamma$, cost $1$) lie
   in $\Gamma_{\mathrm{M}}(\mu, \nu)$, and `stabOptPlan` is the strict unique minimizer.
2. **Brückerhoff--Juillet rotated sequence and $(\mathrm{MOT})$ instability**: whenever
   `Real.sin θ ≠ 0` (including `stabTheta n = π / (2 (n + 1))` and `π / (2 m)` for `1 ≤ m`),
   `{γ | IsMartingaleCouplingMeasure γ stabMu (stabNuRot θ)} = {stabTildePlan θ}` of cost $1$,
   converging weakly to `stabSuboptPlan` ($1 > \frac{2}{3}$).
3. **Explicit $W_2$, $Z_2$, and $\varepsilon_n$ rate bounds**: $\sigma_\nu = \sigma_{\nu_\theta} =
   \frac{\sqrt{5}}{2}$, $Z_2(\nu, \nu_\theta) \le \frac{\sqrt{5}}{2}(2\sin(\theta/2)) \le
   \frac{\sqrt{5}}{2}\theta$ on $[0, \pi]$, and `(Z₂(μ, μ) + Z₂(ν, ν_n)) / ε_n → 0` for `stabEps`.
4. **Limit $(\mathrm{M^2OT})$ uniqueness and full-sequence convergence upgrades**: `stabOptPair` is
   the unique global minimizer of `m2otLimitFunctional`, yielding Urysohn full-sequence convergence
   and convergence of the bare transport cost $\iint \|x - y\|\,\mathrm{d}\gamma_n \to \frac{2}{3}$.

## Main declarations

* `Papers.arxiv_2510_27451.stabDistCost`, `Papers.arxiv_2510_27451.stabMu`,
  `Papers.arxiv_2510_27451.stabNu`, `Papers.arxiv_2510_27451.stabOptPlan`,
  `Papers.arxiv_2510_27451.stabSuboptPlan`,
  `Papers.arxiv_2510_27451.integral_stabDistCost_eq_two_thirds_iff`
* `Papers.arxiv_2510_27451.stabNuRot`, `Papers.arxiv_2510_27451.stabTildePlan`,
  `Papers.arxiv_2510_27451.stabTheta`,
  `Papers.arxiv_2510_27451.martingaleCouplings_stabMu_stabNuRot_eq_singleton`,
  `Papers.arxiv_2510_27451.martingaleCouplings_pi_div_two_mul_eq_singleton`
* `Papers.arxiv_2510_27451.zolotarev2Dist_stabNu_stabNuRot_le_sin`,
  `Papers.arxiv_2510_27451.stabEps`,
  `Papers.arxiv_2510_27451.tendsto_zolotarev2Dist_div_stabEps`
* `Papers.arxiv_2510_27451.stabOptPair`,
  `Papers.arxiv_2510_27451.isMinOn_m2otLimitFunctional_stab_iff`,
  `Papers.arxiv_2510_27451.tendsto_of_forall_subseq_tendsto_stabOptPlan`,
  `Papers.arxiv_2510_27451.tendsto_integral_stabDistCost_of_tendsto_stabOptPlan`
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

section DiscreteHelpers

private lemma integrable_fintype_smul_dirac {ι α F : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup F]
    {c : ι → ℝ≥0∞} (hc : ∀ i, c i ≠ ∞) (p : ι → α) (f : α → F) :
    Integrable f (∑ i : ι, c i • Measure.dirac (p i)) :=
  integrable_finsetSum_measure.mpr fun i _ ↦ (integrable_dirac (by simp)).smul_measure (hc i)

private lemma integral_fintype_smul_dirac {ι α F : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {c : ι → ℝ≥0∞} (hc : ∀ i, c i ≠ ∞) (p : ι → α) (f : α → F) :
    ∫ z, f z ∂(∑ i : ι, c i • Measure.dirac (p i)) = ∑ i : ι, (c i).toReal • f (p i) := by
  rw [integral_finsetSum_measure fun i _ ↦ (integrable_dirac (by simp)).smul_measure (hc i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_smul_measure, integral_dirac]

private lemma integral_prod_smul_dirac {ι κ α β F : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass (α × β)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {c : ι → κ → ℝ≥0∞} (hc : ∀ i j, c i j ≠ ∞) (x : ι → α) (y : κ → β) (f : α × β → F) :
    ∫ z, f z ∂(∑ i : ι, ∑ j : κ, c i j • Measure.dirac (x i, y j)) =
      ∑ i : ι, ∑ j : κ, (c i j).toReal • f (x i, y j) := by
  rw [integral_finsetSum_measure fun i _ ↦
    integrable_fintype_smul_dirac (hc i) (fun j ↦ (x i, y j)) f]
  exact Finset.sum_congr rfl fun i _ ↦ integral_fintype_smul_dirac (hc i) (fun j ↦ (x i, y j)) f

private lemma memLp_two_fintype_smul_dirac {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {c : ι → ℝ≥0∞} (hc : ∀ i, c i ≠ ∞) (p : ι → E) :
    MemLp (id : E → E) 2 (∑ i : ι, c i • Measure.dirac (p i)) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (integrable_fintype_smul_dirac hc p fun x ↦ ‖x‖ ^ 2)

private lemma map_fintype_smul_dirac {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β] {g : α → β} (hg : Measurable g)
    (c : ι → ℝ≥0∞) (p : ι → α) :
    (∑ i : ι, c i • Measure.dirac (p i)).map g = ∑ i : ι, c i • Measure.dirac (g (p i)) := by
  ext s hs; rw [Measure.map_apply hg hs]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hg hs),
    Measure.dirac_apply' _ hs]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : g (p i) ∈ s <;> simp [h]

private lemma fst_prod_smul_dirac {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] [MeasurableSpace β] (c : ι → κ → ℝ≥0∞) (x : ι → α) (y : κ → β) :
    (∑ i : ι, ∑ j : κ, c i j • Measure.dirac (x i, y j)).fst =
      ∑ i : ι, (∑ j : κ, c i j) • Measure.dirac (x i) := by
  ext s hs; rw [Measure.fst_apply hs]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurable_fst hs),
    Measure.dirac_apply' _ hs, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    by_cases h : x i ∈ s <;> simp [h]

private lemma snd_prod_smul_dirac {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] [MeasurableSpace β] (c : ι → κ → ℝ≥0∞) (x : ι → α) (y : κ → β) :
    (∑ i : ι, ∑ j : κ, c i j • Measure.dirac (x i, y j)).snd =
      ∑ j : κ, (∑ i : ι, c i j) • Measure.dirac (y j) := by
  ext s hs; rw [Measure.snd_apply hs]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurable_snd hs),
    Measure.dirac_apply' _ hs, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    by_cases h : y j ∈ s <;> simp [h]

private lemma ae_mem_image_of_eq_sum_dirac {ι α : Type*} [Fintype ι] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} {c : ι → ℝ≥0∞} {x : ι → α} (hμ : μ = ∑ i : ι, c i • Measure.dirac (x i)) :
    ∀ᵐ a ∂μ, a ∈ Finset.univ.image x := by
  rw [hμ, ae_finsetSum_measure_iff]; intro i _
  refine Measure.ae_smul_measure ?_ (c i)
  let s : Set α := ↑(Finset.univ.image x)
  have hs : MeasurableSet s := (Finset.univ.image x).measurableSet
  exact ((ae_dirac_iff hs).mpr
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i)))).mono
    fun _ ha ↦ Finset.mem_coe.mp ha

private lemma isMartingaleCouplingMeasure_of_prod_smul_dirac {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    {c : ι → κ → ℝ≥0} {x : ι → E} {y : κ → E} {γ : Measure (E × E)}
    (hγ : γ = ∑ i : ι, ∑ j : κ, (c i j : ℝ≥0∞) • Measure.dirac (x i, y j))
    (hfst : γ.fst = μ) (hsnd : γ.snd = ν)
    (hmart : ∀ i : ι, ∑ j : κ, (c i j : ℝ) • (y j - x i) = 0) :
    IsMartingaleCouplingMeasure γ μ ν := by
  rw [isMartingaleCouplingMeasure_iff_forall_bounded_inner hμ hν]
  refine ⟨⟨hfst, hsnd⟩, fun Φ _ _ ↦ ?_⟩
  rw [hγ, integral_prod_smul_dirac (fun _ _ ↦ ENNReal.coe_ne_top) x y]
  have hterm : ∀ i : ι, ∑ j : κ, ((c i j : ℝ≥0∞).toReal) • ⟪Φ (x i), y j - x i⟫ =
      ⟪Φ (x i), ∑ j : κ, (c i j : ℝ) • (y j - x i)⟫ := fun i ↦ by
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.coe_toReal, real_inner_smul_right, smul_eq_mul]
  simp_rw [hterm, hmart, inner_zero_right, Finset.sum_const_zero]

private lemma martingale_weights_of_isMartingaleCouplingMeasure {ι κ : Type*} [Fintype ι]
    [Fintype κ] {a : ι → ℝ≥0∞} {b : κ → ℝ≥0∞} (ha : ∀ i, a i ≠ ∞) (hb : ∀ j, b j ≠ ∞)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {y : κ → EuclideanSpace ℝ (Fin 2)}
    (hx : Function.Injective x) (hy : Function.Injective y)
    {μ ν : Measure (EuclideanSpace ℝ (Fin 2))}
    (hμ_prob : IsProbabilityMeasure μ) (hν_prob : IsProbabilityMeasure ν)
    (hμ : μ = ∑ i : ι, a i • Measure.dirac (x i))
    (hν : ν = ∑ j : κ, b j • Measure.dirac (y j))
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hγ : IsMartingaleCouplingMeasure γ μ ν) :
    (γ = ∑ i : ι, ∑ j : κ, γ {(x i, y j)} • Measure.dirac (x i, y j)) ∧
      (∀ i, ∑ j : κ, γ.real {(x i, y j)} = (a i).toReal) ∧
      (∀ j, ∑ i : ι, γ.real {(x i, y j)} = (b j).toReal) ∧
      (∀ (i : ι) (d : Fin 2), ∑ j : κ, γ.real {(x i, y j)} * (y j d - x i d) = 0) := by
  classical
  have := hγ.isFiniteMeasure
  let sx : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image x
  let sy : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image y
  have h1 : ∀ᵐ p ∂γ, p.1 ∈ sx := (ae_map_iff measurable_fst.aemeasurable sx.measurableSet).mp
    (by rw [← Measure.fst, hγ.fst_eq]; exact ae_mem_image_of_eq_sum_dirac hμ)
  have h2 : ∀ᵐ p ∂γ, p.2 ∈ sy := (ae_map_iff measurable_snd.aemeasurable sy.measurableSet).mp
    (by rw [← Measure.snd, hγ.snd_eq]; exact ae_mem_image_of_eq_sum_dirac hν)
  have hprod : ∀ᵐ p ∂γ, p ∈ sx ×ˢ sy := by
    filter_upwards [h1, h2] with p hp1 hp2 using Finset.mem_product.mpr ⟨hp1, hp2⟩
  have hγ_eq : γ = ∑ i : ι, ∑ j : κ, γ {(x i, y j)} • Measure.dirac (x i, y j) := by
    conv_lhs => rw [Measure.ae_mem_finset_iff.mp hprod]
    rw [Finset.sum_product]; simp only [sx, sy]; rw [Finset.sum_image fun _ _ _ _ h ↦ hx h]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_image fun _ _ _ _ h ↦ hy h
  have hc_fin : ∀ i j, γ {(x i, y j)} ≠ ∞ := fun i j ↦ measure_ne_top γ _
  have hμ_ffm := hasFiniteFirstMoment_iff.mpr ⟨hμ_prob, hμ ▸ integrable_fintype_smul_dirac ha x id⟩
  have hν_ffm := hasFiniteFirstMoment_iff.mpr ⟨hν_prob, hν ▸ integrable_fintype_smul_dirac hb y id⟩
  have htest := (isMartingaleCouplingMeasure_iff_forall_bounded_inner hμ_ffm hν_ffm).mp hγ
  refine ⟨hγ_eq, fun i ↦ ?_, fun j ↦ ?_, fun i d ↦ ?_⟩
  · have hfst : γ.fst {x i} = μ {x i} := congrArg (fun m ↦ m {x i}) hγ.fst_eq
    rw [hγ_eq, fst_prod_smul_dirac, hμ] at hfst
    simp only [sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_apply, Pi.one_apply, hx.eq_iff, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hfst
    exact (ENNReal.toReal_sum fun j _ ↦ hc_fin i j).symm.trans (congrArg ENNReal.toReal hfst)
  · have hsnd : γ.snd {y j} = ν {y j} := congrArg (fun m ↦ m {y j}) hγ.snd_eq
    rw [hγ_eq, snd_prod_smul_dirac, hν] at hsnd
    simp only [sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_apply, Pi.one_apply, hy.eq_iff, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsnd
    exact (ENNReal.toReal_sum fun i _ ↦ hc_fin i j).symm.trans (congrArg ENNReal.toReal hsnd)
  · let ed : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single d 1
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Set.indicator {x i} fun _ ↦ ed
    have hed : ‖ed‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 d
    have hz := htest.2 Φ (measurable_const.indicator (measurableSet_singleton (x i)))
      ⟨1, fun z ↦ by by_cases h : z = x i <;> simp [Φ, h, hed]⟩
    rw [hγ_eq, integral_prod_smul_dirac hc_fin x y] at hz
    have hsum_eq : (∑ i' : ι, ∑ j : κ, (γ {(x i', y j)}).toReal • ⟪Φ (x i'), y j - x i'⟫) =
        ∑ j : κ, γ.real {(x i, y j)} * (y j d - x i d) := by
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [Φ]
        rw [Set.indicator_of_mem (Set.mem_singleton (x i)), EuclideanSpace.inner_single_left]
        simp [measureReal_def]
      · intro i' _ hi'; refine Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp only [Φ]
        rw [Set.indicator_of_notMem (by simp [hx.ne hi']), inner_zero_left, smul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rwa [hsum_eq] at hz

private lemma norm_sub_eq_abs_of_snd_eq {x y : EuclideanSpace ℝ (Fin 2)} (h : x 1 = y 1) :
    ‖x - y‖ = |x 0 - y 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [h, Real.sqrt_sq_eq_abs]

private lemma hasFiniteMoment_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] (hμ : MemLp (id : E → E) 2 μ) : TauCeti.HasFiniteMoment 2 μ :=
  (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E))
    measurable_edist_right.aestronglyMeasurable).mpr <|
    (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
      (ae_of_all μ fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hμ

private lemma continuous_sum_fin {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : Fin n, f i x := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih => simp_rw [Fin.sum_univ_castSucc]; exact (ih fun i ↦ hf _).add (hf _)

end DiscreteHelpers

/-! ### Part 1: Limit marginals, plans, and strict uniqueness in $(\mathrm{MOT})$ -/

section LimitMOT

/-- Euclidean distance cost $c(x, y) = \|x - y\|$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def stabDistCost
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ := ‖p.1 - p.2‖

@[simp] lemma stabDistCost_apply (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    stabDistCost p = ‖p.1 - p.2‖ := rfl

/-- Source atoms `stabX 0 = (-1/2, 0)` and `stabX 1 = (1/2, 0)` ($x_1, x_2$). -/
@[expose] noncomputable def stabX : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[-(1 / 2 : ℝ), 0] | 1 => !₂[(1 / 2 : ℝ), 0]

/-- Limit target atoms `stabY 0 = (-3/2, 0)`, `stabY 1 = (-1/2, 0)`, `stabY 2 = (1/2, 0)`,
`stabY 3 = (3/2, 0)` ($y_1, y_2, y_3, y_4$). -/
@[expose] noncomputable def stabY : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[-(3 / 2 : ℝ), 0] | 1 => !₂[-(1 / 2 : ℝ), 0]
  | 2 => !₂[(1 / 2 : ℝ), 0] | 3 => !₂[(3 / 2 : ℝ), 0]

@[simp] lemma stabX_zero_zero : stabX 0 0 = -(1 / 2 : ℝ) := rfl
@[simp] lemma stabX_zero_one : stabX 0 1 = 0 := rfl
@[simp] lemma stabX_one_zero : stabX 1 0 = (1 / 2 : ℝ) := rfl
@[simp] lemma stabX_one_one : stabX 1 1 = 0 := rfl
@[simp] lemma stabY_zero_zero : stabY 0 0 = -(3 / 2 : ℝ) := rfl
@[simp] lemma stabY_zero_one : stabY 0 1 = 0 := rfl
@[simp] lemma stabY_one_zero : stabY 1 0 = -(1 / 2 : ℝ) := rfl
@[simp] lemma stabY_one_one : stabY 1 1 = 0 := rfl
@[simp] lemma stabY_two_zero : stabY 2 0 = (1 / 2 : ℝ) := rfl
@[simp] lemma stabY_two_one : stabY 2 1 = 0 := rfl
@[simp] lemma stabY_three_zero : stabY 3 0 = (3 / 2 : ℝ) := rfl
@[simp] lemma stabY_three_one : stabY 3 1 = 0 := rfl

lemma injective_stabX : Function.Injective stabX := fun i j hij ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢ <;> norm_num at h0

lemma injective_stabY : Function.Injective stabY := fun i j hij ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢ <;> norm_num at h0

/-- First marginal $\mu = \frac{1}{2}(\delta_{x_1} + \delta_{x_2})$. -/
@[expose] noncomputable def stabMu : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (stabX 0) + Measure.dirac (stabX 1))

/-- Limit second marginal $\nu = \frac{1}{4}(\delta_{y_1} + \delta_{y_2} + \delta_{y_3} +
\delta_{y_4})$. -/
@[expose] noncomputable def stabNu : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac (stabY 0) + Measure.dirac (stabY 1) +
    Measure.dirac (stabY 2) + Measure.dirac (stabY 3))

private lemma stabMu_eq_sum :
    stabMu = ∑ i : Fin 2, ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (stabX i) := by
  rw [stabMu, Fin.sum_univ_two, smul_add, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]

private lemma stabNu_eq_sum :
    stabNu = ∑ j : Fin 4, ((4⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (stabY j) := by
  rw [stabNu, Fin.sum_univ_four, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  simp only [smul_add, add_assoc]

/-- `stabMu` is a probability measure. -/
instance instIsProbabilityMeasureStabMu : IsProbabilityMeasure stabMu := by
  rw [stabMu_eq_sum]
  exact TauCeti.isProbabilityMeasure_sum_smul_dirac
    (by rw [Fin.sum_univ_two]; ext; push_cast; norm_num) stabX

/-- `stabNu` is a probability measure. -/
instance instIsProbabilityMeasureStabNu : IsProbabilityMeasure stabNu := by
  rw [stabNu_eq_sum]
  exact TauCeti.isProbabilityMeasure_sum_smul_dirac
    (by rw [Fin.sum_univ_four]; ext; push_cast; norm_num) stabY

/-- Finite second moment `MemLp id 2` for `stabMu`. -/
theorem memLp_two_stabMu :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 stabMu :=
  stabMu_eq_sum ▸ memLp_two_fintype_smul_dirac (fun _ ↦ ENNReal.coe_ne_top) stabX

/-- Finite second moment `MemLp id 2` for `stabNu`. -/
theorem memLp_two_stabNu :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 stabNu :=
  stabNu_eq_sum ▸ memLp_two_fintype_smul_dirac (fun _ ↦ ENNReal.coe_ne_top) stabY

/-- Finite first moment for `stabMu`. -/
theorem hasFiniteFirstMoment_stabMu : HasFiniteFirstMoment stabMu :=
  hasFiniteFirstMoment_iff.mpr ⟨inferInstance, memLp_two_stabMu.integrable one_le_two⟩

/-- Finite first moment for `stabNu`. -/
theorem hasFiniteFirstMoment_stabNu : HasFiniteFirstMoment stabNu :=
  hasFiniteFirstMoment_iff.mpr ⟨inferInstance, memLp_two_stabNu.integrable one_le_two⟩

/-- `stabMu` has mean zero. -/
@[simp] theorem measureMean_stabMu : measureMean stabMu = 0 := by
  rw [measureMean_def, stabMu_eq_sum,
    integral_fintype_smul_dirac (fun _ ↦ ENNReal.coe_ne_top) stabX]
  ext d; rw [Fin.sum_univ_two]; fin_cases d <;> simp

/-- `stabNu` has mean zero. -/
@[simp] theorem measureMean_stabNu : measureMean stabNu = 0 := by
  rw [measureMean_def, stabNu_eq_sum,
    integral_fintype_smul_dirac (fun _ ↦ ENNReal.coe_ne_top) stabY]
  ext d; rw [Fin.sum_univ_four]; fin_cases d <;> simp

/-- Unique optimal martingale transport plan
$\gamma = \frac{1}{6}\delta_{(x_1,y_1)} + \frac{1}{4}\delta_{(x_1,y_2)} +
\frac{1}{12}\delta_{(x_1,y_4)} + \frac{1}{12}\delta_{(x_2,y_1)} +
\frac{1}{4}\delta_{(x_2,y_3)} + \frac{1}{6}\delta_{(x_2,y_4)}$. -/
@[expose] noncomputable def stabOptPlan :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (6 : ℝ≥0∞)⁻¹ • Measure.dirac (stabX 0, stabY 0) +
    (4 : ℝ≥0∞)⁻¹ • Measure.dirac (stabX 0, stabY 1) +
    (12 : ℝ≥0∞)⁻¹ • Measure.dirac (stabX 0, stabY 3) +
    (12 : ℝ≥0∞)⁻¹ • Measure.dirac (stabX 1, stabY 0) +
    (4 : ℝ≥0∞)⁻¹ • Measure.dirac (stabX 1, stabY 2) +
    (6 : ℝ≥0∞)⁻¹ • Measure.dirac (stabX 1, stabY 3)

/-- Suboptimal martingale transport plan
$\tilde\gamma = \frac{1}{4}(\delta_{(x_1,y_1)} + \delta_{(x_1,y_3)} +
\delta_{(x_2,y_2)} + \delta_{(x_2,y_4)})$. -/
@[expose] noncomputable def stabSuboptPlan :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac (stabX 0, stabY 0) + Measure.dirac (stabX 0, stabY 2) +
    Measure.dirac (stabX 1, stabY 1) + Measure.dirac (stabX 1, stabY 3))

private noncomputable def stabOptWeight : Fin 2 → Fin 4 → ℝ≥0
  | 0, 0 => 6⁻¹ | 0, 1 => 4⁻¹ | 0, 2 => 0 | 0, 3 => 12⁻¹
  | 1, 0 => 12⁻¹ | 1, 1 => 0 | 1, 2 => 4⁻¹ | 1, 3 => 6⁻¹

private noncomputable def stabTildeWeight : Fin 2 → Fin 4 → ℝ≥0
  | 0, 0 => 4⁻¹ | 0, 1 => 0 | 0, 2 => 4⁻¹ | 0, 3 => 0
  | 1, 0 => 0 | 1, 1 => 4⁻¹ | 1, 2 => 0 | 1, 3 => 4⁻¹

private lemma stabOptPlan_eq_sum : stabOptPlan =
    ∑ i : Fin 2, ∑ j : Fin 4, (stabOptWeight i j : ℝ≥0∞) • Measure.dirac (stabX i, stabY j) := by
  rw [stabOptPlan, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [stabOptWeight, ENNReal.coe_zero, zero_smul, add_zero,
    ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (12 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  abel

private lemma stabSuboptPlan_eq_sum : stabSuboptPlan =
    ∑ i : Fin 2, ∑ j : Fin 4, (stabTildeWeight i j : ℝ≥0∞) • Measure.dirac (stabX i, stabY j) := by
  rw [stabSuboptPlan, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [stabTildeWeight, smul_add, ENNReal.coe_zero, zero_smul, add_zero, zero_add,
    ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  abel

private lemma sum_row_stabOptWeight (i : Fin 2) :
    ∑ j : Fin 4, (stabOptWeight i j : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have h : ∑ j : Fin 4, stabOptWeight i j = 2⁻¹ := by
    ext; rw [Fin.sum_univ_four]; fin_cases i <;> simp [stabOptWeight] <;> norm_num
  rw [← h]; push_cast; rfl

private lemma sum_col_stabOptWeight (j : Fin 4) :
    ∑ i : Fin 2, (stabOptWeight i j : ℝ≥0∞) = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have h : ∑ i : Fin 2, stabOptWeight i j = 4⁻¹ := by
    ext; rw [Fin.sum_univ_two]; fin_cases j <;> simp [stabOptWeight] <;> norm_num
  rw [← h]; push_cast; rfl

private lemma sum_row_stabTildeWeight (i : Fin 2) :
    ∑ j : Fin 4, (stabTildeWeight i j : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have h : ∑ j : Fin 4, stabTildeWeight i j = 2⁻¹ := by
    ext; rw [Fin.sum_univ_four]; fin_cases i <;> simp [stabTildeWeight] <;> norm_num
  rw [← h]; push_cast; rfl

private lemma sum_col_stabTildeWeight (j : Fin 4) :
    ∑ i : Fin 2, (stabTildeWeight i j : ℝ≥0∞) = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have h : ∑ i : Fin 2, stabTildeWeight i j = 4⁻¹ := by
    ext; rw [Fin.sum_univ_two]; fin_cases j <;> simp [stabTildeWeight]
  rw [← h]; push_cast; rfl

/-- `stabOptPlan` is a martingale coupling between `stabMu` and `stabNu`. -/
theorem isMartingaleCouplingMeasure_stabOptPlan :
    IsMartingaleCouplingMeasure stabOptPlan stabMu stabNu := by
  refine isMartingaleCouplingMeasure_of_prod_smul_dirac hasFiniteFirstMoment_stabMu
    hasFiniteFirstMoment_stabNu stabOptPlan_eq_sum ?_ ?_ fun i ↦ ?_
  · rw [stabOptPlan_eq_sum, fst_prod_smul_dirac, stabMu_eq_sum]; simp_rw [sum_row_stabOptWeight]
  · rw [stabOptPlan_eq_sum, snd_prod_smul_dirac, stabNu_eq_sum]; simp_rw [sum_col_stabOptWeight]
  · ext d; rw [Fin.sum_univ_four]; fin_cases i <;> fin_cases d <;> simp [stabOptWeight] <;> norm_num

/-- `stabSuboptPlan` is a martingale coupling between `stabMu` and `stabNu`. -/
theorem isMartingaleCouplingMeasure_stabSuboptPlan :
    IsMartingaleCouplingMeasure stabSuboptPlan stabMu stabNu := by
  refine isMartingaleCouplingMeasure_of_prod_smul_dirac hasFiniteFirstMoment_stabMu
    hasFiniteFirstMoment_stabNu stabSuboptPlan_eq_sum ?_ ?_ fun i ↦ ?_
  · rw [stabSuboptPlan_eq_sum, fst_prod_smul_dirac, stabMu_eq_sum]
    simp_rw [sum_row_stabTildeWeight]
  · rw [stabSuboptPlan_eq_sum, snd_prod_smul_dirac, stabNu_eq_sum]
    simp_rw [sum_col_stabTildeWeight]
  · ext d; rw [Fin.sum_univ_four]
    fin_cases i <;> fin_cases d <;> simp [stabTildeWeight] <;> norm_num

/-- `stabOptPlan` is a probability measure. -/
instance instIsProbabilityMeasureStabOptPlan : IsProbabilityMeasure stabOptPlan :=
  isMartingaleCouplingMeasure_stabOptPlan.isCoupling.isProbabilityMeasure

/-- `stabSuboptPlan` is a probability measure. -/
instance instIsProbabilityMeasureStabSuboptPlan : IsProbabilityMeasure stabSuboptPlan :=
  isMartingaleCouplingMeasure_stabSuboptPlan.isCoupling.isProbabilityMeasure

/-- Convex dominance `ConvexOrder stabMu stabNu`. -/
theorem convexOrder_stabMu_stabNu : ConvexOrder stabMu stabNu :=
  isMartingaleCouplingMeasure_stabOptPlan.convexOrder

/-- `stabOptPlan` and `stabSuboptPlan` are distinct measures. -/
theorem stabOptPlan_ne_stabSuboptPlan : stabOptPlan ≠ stabSuboptPlan := fun heq ↦ by
  have hval := congrArg (fun m ↦ m {(stabX 0, stabY 1)}) heq
  rw [stabOptPlan_eq_sum, stabSuboptPlan_eq_sum] at hval
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff, Prod.mk.injEq,
    injective_stabX.eq_iff, injective_stabY.eq_iff, Set.indicator_apply, Pi.one_apply, mul_ite,
    mul_one, mul_zero] at hval
  rw [Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four] at hval
  simp [stabOptWeight, stabTildeWeight] at hval

/-- The set of martingale couplings between `stabMu` and `stabNu` is `Nontrivial`. -/
theorem nontrivial_martingaleCouplings_stabMu_stabNu :
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) |
      IsMartingaleCouplingMeasure γ stabMu stabNu}.Nontrivial :=
  ⟨stabOptPlan, isMartingaleCouplingMeasure_stabOptPlan,
    stabSuboptPlan, isMartingaleCouplingMeasure_stabSuboptPlan, stabOptPlan_ne_stabSuboptPlan⟩

private lemma stabDistCost_stabX_stabY (i : Fin 2) (j : Fin 4) :
    stabDistCost (stabX i, stabY j) = |stabX i 0 - stabY j 0| :=
  norm_sub_eq_abs_of_snd_eq (by fin_cases i <;> fin_cases j <;> rfl)

/-- Exact transport cost of `stabOptPlan`: $\iint \|x - y\|\,\mathrm{d}\gamma = \frac{2}{3}$. -/
theorem integral_stabDistCost_stabOptPlan : ∫ z, stabDistCost z ∂stabOptPlan = 2 / 3 := by
  rw [stabOptPlan_eq_sum, integral_prod_smul_dirac (fun _ _ ↦ ENNReal.coe_ne_top) stabX stabY]
  simp_rw [stabDistCost_stabX_stabY]; rw [Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [stabOptWeight, ENNReal.coe_toReal, smul_eq_mul]; push_cast; norm_num

/-- Exact transport cost of `stabSuboptPlan`: $\iint \|x - y\|\,\mathrm{d}\tilde\gamma = 1$. -/
theorem integral_stabDistCost_stabSuboptPlan : ∫ z, stabDistCost z ∂stabSuboptPlan = 1 := by
  rw [stabSuboptPlan_eq_sum, integral_prod_smul_dirac (fun _ _ ↦ ENNReal.coe_ne_top) stabX stabY]
  simp_rw [stabDistCost_stabX_stabY]; rw [Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [stabTildeWeight, ENNReal.coe_toReal, smul_eq_mul]; push_cast; norm_num

/-- Exact slack formula for the distance cost of any martingale coupling $\gamma$ between `stabMu`
and `stabNu`:
$\iint \|x - y\|\,\mathrm{d}\gamma = \frac{2}{3} + \frac{2}{3}\bigl(\gamma\{(x_2, y_2)\} +
\gamma\{(x_1, y_3)\}\bigr)$. -/
theorem integral_stabDistCost_eq_two_thirds_add_slack
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hγ : IsMartingaleCouplingMeasure γ stabMu stabNu) :
    ∫ z, stabDistCost z ∂γ =
      2 / 3 + (2 / 3) * (γ.real {(stabX 1, stabY 1)} + γ.real {(stabX 0, stabY 2)}) := by
  have := hγ.isFiniteMeasure
  obtain ⟨hγ_eq, hrow, hcol, hmart⟩ := martingale_weights_of_isMartingaleCouplingMeasure
    (fun _ ↦ ENNReal.coe_ne_top) (fun _ ↦ ENNReal.coe_ne_top) injective_stabX injective_stabY
    inferInstance inferInstance stabMu_eq_sum stabNu_eq_sum hγ
  let w : Fin 2 → Fin 4 → ℝ := fun i j ↦ γ.real {(stabX i, stabY j)}
  have hcost : ∫ z, stabDistCost z ∂γ = w 0 0 + w 0 2 + 2 * w 0 3 + 2 * w 1 0 + w 1 1 + w 1 3 := by
    rw [hγ_eq, integral_prod_smul_dirac (fun i j ↦ measure_ne_top γ _) stabX stabY]
    simp_rw [stabDistCost_stabX_stabY]; rw [Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [← measureReal_def, smul_eq_mul, stabX_zero_zero, stabX_one_zero,
      stabY_zero_zero, stabY_one_zero, stabY_two_zero, stabY_three_zero]
    change w 0 0 * |-(1 / 2) - -(3 / 2)| + w 0 1 * |-(1 / 2) - -(1 / 2)| +
        w 0 2 * |-(1 / 2) - 1 / 2| + w 0 3 * |-(1 / 2) - 3 / 2| +
        (w 1 0 * |1 / 2 - -(3 / 2)| + w 1 1 * |1 / 2 - -(1 / 2)| +
          w 1 2 * |1 / 2 - 1 / 2| + w 1 3 * |1 / 2 - 3 / 2|) = _
    norm_num; ring
  have hr0 : w 0 0 + w 0 1 + w 0 2 + w 0 3 = 1 / 2 := by simpa [Fin.sum_univ_four, w] using hrow 0
  have hr1 : w 1 0 + w 1 1 + w 1 2 + w 1 3 = 1 / 2 := by simpa [Fin.sum_univ_four, w] using hrow 1
  have hc0 : w 0 0 + w 1 0 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 0
  have hc1 : w 0 1 + w 1 1 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 1
  have hc2 : w 0 2 + w 1 2 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 2
  have hc3 : w 0 3 + w 1 3 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 3
  have hm0 := hmart 0 0; have hm1 := hmart 1 0; rw [Fin.sum_univ_four] at hm0 hm1
  change w 0 0 * (stabY 0 0 - stabX 0 0) + w 0 1 * (stabY 1 0 - stabX 0 0) +
      w 0 2 * (stabY 2 0 - stabX 0 0) + w 0 3 * (stabY 3 0 - stabX 0 0) = 0 at hm0
  change w 1 0 * (stabY 0 0 - stabX 1 0) + w 1 1 * (stabY 1 0 - stabX 1 0) +
      w 1 2 * (stabY 2 0 - stabX 1 0) + w 1 3 * (stabY 3 0 - stabX 1 0) = 0 at hm1
  simp only [stabX_zero_zero, stabX_one_zero, stabY_zero_zero, stabY_one_zero,
    stabY_two_zero, stabY_three_zero] at hm0 hm1
  change ∫ z, stabDistCost z ∂γ = 2 / 3 + (2 / 3) * (w 1 1 + w 0 2)
  linarith

/-- Lower bound $\frac{2}{3} \le \iint \|x - y\|\,\mathrm{d}\gamma$ over all martingale couplings
between `stabMu` and `stabNu`. -/
theorem two_thirds_le_integral_stabDistCost_of_martingale
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hγ : IsMartingaleCouplingMeasure γ stabMu stabNu) :
    (2 / 3 : ℝ) ≤ ∫ z, stabDistCost z ∂γ := by
  rw [integral_stabDistCost_eq_two_thirds_add_slack hγ]
  linarith [measureReal_nonneg (μ := γ) (s := {(stabX 1, stabY 1)}),
    measureReal_nonneg (μ := γ) (s := {(stabX 0, stabY 2)})]

/-- **Strict uniqueness of `stabOptPlan` in $(\mathrm{MOT})$**: among martingale couplings between
`stabMu` and `stabNu`, $\iint \|x - y\|\,\mathrm{d}\gamma = \frac{2}{3} \iff \gamma =
\mathrm{stabOptPlan}$. -/
theorem integral_stabDistCost_eq_two_thirds_iff
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hγ : IsMartingaleCouplingMeasure γ stabMu stabNu) :
    ∫ z, stabDistCost z ∂γ = 2 / 3 ↔ γ = stabOptPlan := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ integral_stabDistCost_stabOptPlan⟩
  have := hγ.isFiniteMeasure
  obtain ⟨hγ_eq, hrow, hcol, hmart⟩ := martingale_weights_of_isMartingaleCouplingMeasure
    (fun _ ↦ ENNReal.coe_ne_top) (fun _ ↦ ENNReal.coe_ne_top) injective_stabX injective_stabY
    inferInstance inferInstance stabMu_eq_sum stabNu_eq_sum hγ
  let w : Fin 2 → Fin 4 → ℝ := fun i j ↦ γ.real {(stabX i, stabY j)}
  have hslack : ∫ z, stabDistCost z ∂γ = 2 / 3 + (2 / 3) * (w 1 1 + w 0 2) :=
    integral_stabDistCost_eq_two_thirds_add_slack hγ
  have hw11_nn : 0 ≤ w 1 1 := measureReal_nonneg
  have hw02_nn : 0 ≤ w 0 2 := measureReal_nonneg
  have hw11 : w 1 1 = 0 := by linarith
  have hw02 : w 0 2 = 0 := by linarith
  have hr0 : w 0 0 + w 0 1 + w 0 2 + w 0 3 = 1 / 2 := by simpa [Fin.sum_univ_four, w] using hrow 0
  have hc0 : w 0 0 + w 1 0 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 0
  have hc1 : w 0 1 + w 1 1 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 1
  have hc2 : w 0 2 + w 1 2 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 2
  have hc3 : w 0 3 + w 1 3 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 3
  have hm0 := hmart 0 0; rw [Fin.sum_univ_four] at hm0
  change w 0 0 * (stabY 0 0 - stabX 0 0) + w 0 1 * (stabY 1 0 - stabX 0 0) +
      w 0 2 * (stabY 2 0 - stabX 0 0) + w 0 3 * (stabY 3 0 - stabX 0 0) = 0 at hm0
  simp only [stabX_zero_zero, stabY_zero_zero, stabY_one_zero,
    stabY_two_zero, stabY_three_zero] at hm0
  have hw01 : w 0 1 = 1 / 4 := by linarith
  have hw12 : w 1 2 = 1 / 4 := by linarith
  have hw03 : w 0 3 = 1 / 12 := by linarith
  have hw00 : w 0 0 = 1 / 6 := by linarith
  have hw10 : w 1 0 = 1 / 12 := by linarith
  have hw13 : w 1 3 = 1 / 6 := by linarith
  rw [hγ_eq, stabOptPlan_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← ENNReal.ofReal_toReal (measure_ne_top γ _), ← measureReal_def,
    ← ENNReal.ofReal_toReal (ENNReal.coe_ne_top (r := stabOptWeight i j)), ENNReal.coe_toReal]
  change ENNReal.ofReal (w i j) = ENNReal.ofReal (stabOptWeight i j : ℝ)
  congr 1; fin_cases i <;> fin_cases j <;>
    simp [stabOptWeight, hw00, hw01, hw02, hw03, hw10, hw11, hw12, hw13]

/-- Characterization of global minimizers of `stabDistCost` among martingale couplings between
`stabMu` and `stabNu`. -/
theorem isMinOn_stabDistCost_martingale_iff
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hγ : IsMartingaleCouplingMeasure γ stabMu stabNu) :
    IsMinOn (fun η ↦ ∫ z, stabDistCost z ∂η)
      {η | IsMartingaleCouplingMeasure η stabMu stabNu} γ ↔ γ = stabOptPlan := by
  rw [isMinOn_iff]
  refine ⟨fun hmin ↦ ?_, fun h η hη ↦ ?_⟩
  · have hle := hmin stabOptPlan isMartingaleCouplingMeasure_stabOptPlan
    rw [integral_stabDistCost_stabOptPlan] at hle
    exact (integral_stabDistCost_eq_two_thirds_iff hγ).mp
      (le_antisymm hle (two_thirds_le_integral_stabDistCost_of_martingale hγ))
  · rw [h, integral_stabDistCost_stabOptPlan]
    exact two_thirds_le_integral_stabDistCost_of_martingale hη

end LimitMOT

/-! ### Part 2: Brückerhoff--Juillet rotated sequence and $(\mathrm{MOT})$ instability -/

section RotatedSequence

/-- Unit vector $R_\theta e_1 = (\cos \theta, \sin \theta)$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def stabRotVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

@[simp] lemma stabRotVec_zero_coord (θ : ℝ) : stabRotVec θ 0 = Real.cos θ := rfl
@[simp] lemma stabRotVec_one_coord (θ : ℝ) : stabRotVec θ 1 = Real.sin θ := rfl

/-- `stabRotVec θ` has unit Euclidean norm. -/
@[simp] theorem norm_stabRotVec (θ : ℝ) : ‖stabRotVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [stabRotVec_zero_coord, stabRotVec_one_coord, Real.norm_eq_abs, sq_abs,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Rotated target atoms $y_1^\theta = x_1 - R_\theta e_1$, $y_2^\theta = x_2 - R_\theta e_1$,
$y_3^\theta = x_1 + R_\theta e_1$, $y_4^\theta = x_2 + R_\theta e_1$. -/
@[expose] noncomputable def stabYRot (θ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => stabX 0 - stabRotVec θ | 1 => stabX 1 - stabRotVec θ
  | 2 => stabX 0 + stabRotVec θ | 3 => stabX 1 + stabRotVec θ

/-- At `θ = 0`, `stabYRot 0 = stabY`. -/
@[simp] theorem stabYRot_zero : stabYRot 0 = stabY := by
  funext j; ext d; fin_cases j <;> fin_cases d <;> simp [stabYRot] <;> norm_num

lemma continuous_stabYRot (j : Fin 4) : Continuous fun θ : ℝ ↦ stabYRot θ j := by
  have hrot : Continuous stabRotVec := by
    have heq : stabRotVec = fun θ : ℝ ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ] := funext fun _ ↦ rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun d ↦ ?_)
    fin_cases d
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  fin_cases j <;> simp only [stabYRot] <;> fun_prop

lemma injective_stabYRot {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Function.Injective (stabYRot θ) := fun j k hjk ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hjk
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hjk
  fin_cases j <;> fin_cases k <;>
    first
    | rfl
    | (simp [stabYRot] at h0; linarith)
    | (simp [stabYRot] at h1; exact absurd (by linarith : Real.sin θ = 0) hsin)

/-- Rotated marginal $\nu^\theta = \frac{1}{4}\sum_{j=1}^4 \delta_{y_j^\theta}$. -/
@[expose] noncomputable def stabNuRot (θ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac (stabYRot θ 0) + Measure.dirac (stabYRot θ 1) +
    Measure.dirac (stabYRot θ 2) + Measure.dirac (stabYRot θ 3))

/-- Rotated martingale coupling
$\tilde\gamma^\theta = \frac{1}{4}(\delta_{(x_1, y_1^\theta)} + \delta_{(x_1, y_3^\theta)} +
\delta_{(x_2, y_2^\theta)} + \delta_{(x_2, y_4^\theta)})$. -/
@[expose] noncomputable def stabTildePlan (θ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac (stabX 0, stabYRot θ 0) + Measure.dirac (stabX 0, stabYRot θ 2) +
    Measure.dirac (stabX 1, stabYRot θ 1) + Measure.dirac (stabX 1, stabYRot θ 3))

/-- At `θ = 0`, `stabNuRot 0 = stabNu`. -/
@[simp] theorem stabNuRot_zero : stabNuRot 0 = stabNu := by simp [stabNuRot, stabNu]

/-- At `θ = 0`, `stabTildePlan 0 = stabSuboptPlan`. -/
@[simp] theorem stabTildePlan_zero : stabTildePlan 0 = stabSuboptPlan := by
  simp [stabTildePlan, stabSuboptPlan]

private lemma stabNuRot_eq_sum (θ : ℝ) :
    stabNuRot θ = ∑ j : Fin 4, ((4⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (stabYRot θ j) := by
  rw [stabNuRot, Fin.sum_univ_four, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  simp only [smul_add, add_assoc]

private lemma stabTildePlan_eq_sum (θ : ℝ) : stabTildePlan θ = ∑ i : Fin 2, ∑ j : Fin 4,
    (stabTildeWeight i j : ℝ≥0∞) • Measure.dirac (stabX i, stabYRot θ j) := by
  rw [stabTildePlan, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [stabTildeWeight, smul_add, ENNReal.coe_zero, zero_smul, add_zero, zero_add,
    ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  abel

/-- `stabNuRot θ` is a probability measure for every `θ : ℝ`. -/
instance instIsProbabilityMeasureStabNuRot (θ : ℝ) : IsProbabilityMeasure (stabNuRot θ) := by
  rw [stabNuRot_eq_sum]
  exact TauCeti.isProbabilityMeasure_sum_smul_dirac
    (by rw [Fin.sum_univ_four]; ext; push_cast; norm_num) (stabYRot θ)

/-- Finite second moment `MemLp id 2` for `stabNuRot θ`. -/
theorem memLp_two_stabNuRot (θ : ℝ) :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 (stabNuRot θ) :=
  stabNuRot_eq_sum θ ▸ memLp_two_fintype_smul_dirac (fun _ ↦ ENNReal.coe_ne_top) (stabYRot θ)

/-- Finite first moment for `stabNuRot θ`. -/
theorem hasFiniteFirstMoment_stabNuRot (θ : ℝ) : HasFiniteFirstMoment (stabNuRot θ) :=
  hasFiniteFirstMoment_iff.mpr ⟨inferInstance, (memLp_two_stabNuRot θ).integrable one_le_two⟩

/-- `stabNuRot θ` has mean zero for all `θ : ℝ`. -/
@[simp] theorem measureMean_stabNuRot (θ : ℝ) : measureMean (stabNuRot θ) = 0 := by
  rw [measureMean_def, stabNuRot_eq_sum,
    integral_fintype_smul_dirac (fun _ ↦ ENNReal.coe_ne_top) (stabYRot θ)]
  ext d; rw [Fin.sum_univ_four]; fin_cases d
  · simp [stabYRot]; ring
  · simp [stabYRot]

/-- `stabTildePlan θ` is a martingale coupling between `stabMu` and `stabNuRot θ`. -/
theorem isMartingaleCouplingMeasure_stabTildePlan (θ : ℝ) :
    IsMartingaleCouplingMeasure (stabTildePlan θ) stabMu (stabNuRot θ) := by
  refine isMartingaleCouplingMeasure_of_prod_smul_dirac hasFiniteFirstMoment_stabMu
    (hasFiniteFirstMoment_stabNuRot θ) (stabTildePlan_eq_sum θ) ?_ ?_ fun i ↦ ?_
  · rw [stabTildePlan_eq_sum, fst_prod_smul_dirac, stabMu_eq_sum]; simp_rw [sum_row_stabTildeWeight]
  · rw [stabTildePlan_eq_sum, snd_prod_smul_dirac, stabNuRot_eq_sum]
    simp_rw [sum_col_stabTildeWeight]
  · ext d; rw [Fin.sum_univ_four]; fin_cases i <;> fin_cases d <;> simp [stabTildeWeight, stabYRot]

/-- `stabTildePlan θ` is a probability measure for all `θ : ℝ`. -/
instance instIsProbabilityMeasureStabTildePlan (θ : ℝ) :
    IsProbabilityMeasure (stabTildePlan θ) :=
  (isMartingaleCouplingMeasure_stabTildePlan θ).isCoupling.isProbabilityMeasure

/-- Convex dominance `ConvexOrder stabMu (stabNuRot θ)` for all `θ : ℝ`. -/
theorem convexOrder_stabMu_stabNuRot (θ : ℝ) : ConvexOrder stabMu (stabNuRot θ) :=
  (isMartingaleCouplingMeasure_stabTildePlan θ).convexOrder

/-- **Brückerhoff--Juillet singleton theorem**: for every `θ : ℝ` with `Real.sin θ ≠ 0`,
`stabTildePlan θ` is the unique martingale coupling between `stabMu` and `stabNuRot θ`. -/
theorem martingaleCouplings_stabMu_stabNuRot_eq_singleton {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) |
      IsMartingaleCouplingMeasure γ stabMu (stabNuRot θ)} = {stabTildePlan θ} := by
  ext γ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hγ ↦ ?_, fun h ↦ h ▸ isMartingaleCouplingMeasure_stabTildePlan θ⟩
  have := hγ.isFiniteMeasure
  obtain ⟨hγ_eq, hrow, hcol, hmart⟩ := martingale_weights_of_isMartingaleCouplingMeasure
    (fun _ ↦ ENNReal.coe_ne_top) (fun _ ↦ ENNReal.coe_ne_top)
    injective_stabX (injective_stabYRot hsin) inferInstance inferInstance
    stabMu_eq_sum (stabNuRot_eq_sum θ) hγ
  let w : Fin 2 → Fin 4 → ℝ := fun i j ↦ γ.real {(stabX i, stabYRot θ j)}
  have hr0 : w 0 0 + w 0 1 + w 0 2 + w 0 3 = 1 / 2 := by simpa [Fin.sum_univ_four, w] using hrow 0
  have hc0 : w 0 0 + w 1 0 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 0
  have hc1 : w 0 1 + w 1 1 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 1
  have hc2 : w 0 2 + w 1 2 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 2
  have hc3 : w 0 3 + w 1 3 = 1 / 4 := by simpa [Fin.sum_univ_two, w] using hcol 3
  have hm00 : w 0 0 * ((stabYRot θ 0) 0 - stabX 0 0) + w 0 1 * ((stabYRot θ 1) 0 - stabX 0 0) +
      w 0 2 * ((stabYRot θ 2) 0 - stabX 0 0) + w 0 3 * ((stabYRot θ 3) 0 - stabX 0 0) = 0 := by
    simpa [Fin.sum_univ_four, w] using hmart 0 0
  have hm01 : w 0 0 * ((stabYRot θ 0) 1 - stabX 0 1) + w 0 1 * ((stabYRot θ 1) 1 - stabX 0 1) +
      w 0 2 * ((stabYRot θ 2) 1 - stabX 0 1) + w 0 3 * ((stabYRot θ 3) 1 - stabX 0 1) = 0 := by
    simpa [Fin.sum_univ_four, w] using hmart 0 1
  simp only [stabYRot, PiLp.sub_apply, PiLp.add_apply, stabX_zero_zero, stabX_zero_one,
    stabX_one_zero, stabX_one_one, stabRotVec_zero_coord, stabRotVec_one_coord] at hm00 hm01
  have hsin_prod : Real.sin θ * (-w 0 0 - w 0 1 + w 0 2 + w 0 3) = 0 := by linear_combination hm01
  have hm_y : -w 0 0 - w 0 1 + w 0 2 + w 0 3 = 0 := (mul_eq_zero.mp hsin_prod).resolve_left hsin
  have hsum13 : w 0 1 + w 0 3 = 0 := by linear_combination hm00 - Real.cos θ * hm_y
  have hw01_nn : 0 ≤ w 0 1 := measureReal_nonneg
  have hw03_nn : 0 ≤ w 0 3 := measureReal_nonneg
  have hw01 : w 0 1 = 0 := by linarith
  have hw03 : w 0 3 = 0 := by linarith
  have hw00 : w 0 0 = 1 / 4 := by linarith
  have hw02 : w 0 2 = 1 / 4 := by linarith
  have hw10 : w 1 0 = 0 := by linarith
  have hw11 : w 1 1 = 1 / 4 := by linarith
  have hw12 : w 1 2 = 0 := by linarith
  have hw13 : w 1 3 = 1 / 4 := by linarith
  rw [hγ_eq, stabTildePlan_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← ENNReal.ofReal_toReal (measure_ne_top γ _), ← measureReal_def,
    ← ENNReal.ofReal_toReal (ENNReal.coe_ne_top (r := stabTildeWeight i j)), ENNReal.coe_toReal]
  change ENNReal.ofReal (w i j) = ENNReal.ofReal (stabTildeWeight i j : ℝ)
  congr 1; fin_cases i <;> fin_cases j <;>
    simp [stabTildeWeight, hw00, hw01, hw02, hw03, hw10, hw11, hw12, hw13]

/-- 0-indexed angle sequence $\theta_n = \frac{\pi}{2(n + 1)}$ (`n : ℕ`, $m = n + 1 \ge 1$). -/
@[expose] noncomputable def stabTheta (n : ℕ) : ℝ := Real.pi / (2 * ((n : ℝ) + 1))

lemma stabTheta_pos (n : ℕ) : 0 < stabTheta n := by unfold stabTheta; positivity

lemma stabTheta_le_pi_div_two (n : ℕ) : stabTheta n ≤ Real.pi / 2 :=
  div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])

lemma stabTheta_lt_pi (n : ℕ) : stabTheta n < Real.pi :=
  (stabTheta_le_pi_div_two n).trans_lt (half_lt_self Real.pi_pos)

lemma sin_stabTheta_pos (n : ℕ) : 0 < Real.sin (stabTheta n) :=
  Real.sin_pos_of_pos_of_lt_pi (stabTheta_pos n) (stabTheta_lt_pi n)

/-- Convergence `stabTheta n → 0` as `n → ∞`. -/
theorem tendsto_stabTheta : Tendsto stabTheta atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heq : stabTheta = fun n : ℕ ↦ (Real.pi / 2) * ((n : ℝ) + 1)⁻¹ := by
    ext n; unfold stabTheta; field_simp
  rw [heq]; simpa using h1.const_mul (Real.pi / 2)

/-- Singleton martingale coupling set for `stabTheta n`. -/
theorem martingaleCouplings_stabTheta_eq_singleton (n : ℕ) :
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) |
      IsMartingaleCouplingMeasure γ stabMu (stabNuRot (stabTheta n))} =
      {stabTildePlan (stabTheta n)} :=
  martingaleCouplings_stabMu_stabNuRot_eq_singleton (sin_stabTheta_pos n).ne'

/-- Singleton martingale coupling set in 1-indexed form `π / (2 * m)` for all `1 ≤ m`. -/
theorem martingaleCouplings_pi_div_two_mul_eq_singleton {m : ℕ} (hm : 1 ≤ m) :
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) |
      IsMartingaleCouplingMeasure γ stabMu (stabNuRot (Real.pi / (2 * (m : ℝ))))} =
      {stabTildePlan (Real.pi / (2 * (m : ℝ)))} := by
  have heq : Real.pi / (2 * (m : ℝ)) = stabTheta (m - 1) := by
    rw [stabTheta, Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
  rw [heq]; exact martingaleCouplings_stabTheta_eq_singleton (m - 1)

/-- For all `θ : ℝ`, $\iint \|x - y\|\,\mathrm{d}\tilde\gamma^\theta = 1$. -/
theorem integral_stabDistCost_stabTildePlan (θ : ℝ) :
    ∫ z, stabDistCost z ∂(stabTildePlan θ) = 1 := by
  rw [stabTildePlan_eq_sum,
    integral_prod_smul_dirac (fun _ _ ↦ ENNReal.coe_ne_top) stabX (stabYRot θ)]
  have hd00 : stabDistCost (stabX 0, stabYRot θ 0) = 1 := by simp [stabDistCost, stabYRot]
  have hd02 : stabDistCost (stabX 0, stabYRot θ 2) = 1 := by simp [stabDistCost, stabYRot]
  have hd11 : stabDistCost (stabX 1, stabYRot θ 1) = 1 := by simp [stabDistCost, stabYRot]
  have hd13 : stabDistCost (stabX 1, stabYRot θ 3) = 1 := by simp [stabDistCost, stabYRot]
  rw [Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [stabTildeWeight, ENNReal.coe_toReal, hd00, hd02, hd11, hd13, smul_eq_mul]
  push_cast; norm_num

/-- Continuity of `θ ↦ (stabNuRot θ).toProbabilityMeasure` in weak topology. -/
theorem continuous_stabNuRot_probabilityMeasure :
    Continuous fun θ : ℝ ↦ (stabNuRot θ).toProbabilityMeasure := by
  rw [continuous_iff_continuousAt]; intro θ₀
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro φ
  have heq (θ : ℝ) : ∫ x, φ x ∂((stabNuRot θ).toProbabilityMeasure : Measure _) =
      ∑ j : Fin 4, ((4⁻¹ : ℝ≥0) : ℝ) * φ (stabYRot θ j) := by
    rw [Measure.coe_toProbabilityMeasure, stabNuRot_eq_sum,
      integral_fintype_smul_dirac (fun _ ↦ ENNReal.coe_ne_top) (stabYRot θ)]; rfl
  simp_rw [heq]
  exact (continuous_sum_fin (f := fun j θ ↦ ((4⁻¹ : ℝ≥0) : ℝ) * φ (stabYRot θ j)) fun j ↦
    continuous_const.mul (φ.continuous.comp (continuous_stabYRot j))).tendsto θ₀

/-- Continuity of `θ ↦ (stabTildePlan θ).toProbabilityMeasure` in weak topology. -/
theorem continuous_stabTildePlan_probabilityMeasure :
    Continuous fun θ : ℝ ↦ (stabTildePlan θ).toProbabilityMeasure := by
  rw [continuous_iff_continuousAt]; intro θ₀
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro φ
  have heq (θ : ℝ) : ∫ z, φ z ∂((stabTildePlan θ).toProbabilityMeasure : Measure _) =
      ∑ i : Fin 2, ∑ j : Fin 4, (stabTildeWeight i j : ℝ) * φ (stabX i, stabYRot θ j) := by
    rw [Measure.coe_toProbabilityMeasure, stabTildePlan_eq_sum,
      integral_prod_smul_dirac (fun _ _ ↦ ENNReal.coe_ne_top) stabX (stabYRot θ)]; rfl
  simp_rw [heq]
  exact (continuous_sum_fin
    (f := fun i θ ↦ ∑ j : Fin 4, (stabTildeWeight i j : ℝ) * φ (stabX i, stabYRot θ j)) fun i ↦
    continuous_sum_fin
      (f := fun j θ ↦ (stabTildeWeight i j : ℝ) * φ (stabX i, stabYRot θ j)) fun j ↦
      continuous_const.mul
        (φ.continuous.comp (continuous_const.prodMk (continuous_stabYRot j)))).tendsto θ₀

/-- Weak convergence `(stabNuRot (stabTheta n)).toProbabilityMeasure → stabNu.toProbabilityMeasure`.
-/
theorem tendsto_stabNuRot_probabilityMeasure :
    Tendsto (fun n : ℕ ↦ (stabNuRot (stabTheta n)).toProbabilityMeasure)
      atTop (𝓝 stabNu.toProbabilityMeasure) := by
  have h := (continuous_stabNuRot_probabilityMeasure.tendsto 0).comp tendsto_stabTheta
  have h0 : (stabNuRot 0).toProbabilityMeasure = stabNu.toProbabilityMeasure :=
    Subtype.ext stabNuRot_zero
  rwa [h0] at h

/-- Weak convergence `(stabTildePlan (stabTheta n)).toProbabilityMeasure →
stabSuboptPlan.toProbabilityMeasure`. -/
theorem tendsto_stabTildePlan_probabilityMeasure :
    Tendsto (fun n : ℕ ↦ (stabTildePlan (stabTheta n)).toProbabilityMeasure)
      atTop (𝓝 stabSuboptPlan.toProbabilityMeasure) := by
  have h := (continuous_stabTildePlan_probabilityMeasure.tendsto 0).comp tendsto_stabTheta
  have h0 : (stabTildePlan 0).toProbabilityMeasure = stabSuboptPlan.toProbabilityMeasure :=
    Subtype.ext stabTildePlan_zero
  rwa [h0] at h

/-- Weak convergence of `stabTildePlan (stabTheta n)` to `stabSuboptPlan` in `FiniteMeasure`. -/
theorem tendsto_stabTildePlan_finiteMeasure :
    Tendsto (fun n : ℕ ↦ (stabTildePlan (stabTheta n)).toProbabilityMeasure.toFiniteMeasure)
      atTop (𝓝 stabSuboptPlan.toProbabilityMeasure.toFiniteMeasure) :=
  (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp
    tendsto_stabTildePlan_probabilityMeasure

/-- **Instability of $(\mathrm{MOT})$**: `stabSuboptPlan` has strictly larger cost than
`stabOptPlan` ($\frac{2}{3} < 1$). -/
theorem integral_stabDistCost_stabOptPlan_lt_stabSuboptPlan :
    ∫ z, stabDistCost z ∂stabOptPlan < ∫ z, stabDistCost z ∂stabSuboptPlan := by
  rw [integral_stabDistCost_stabOptPlan, integral_stabDistCost_stabSuboptPlan]; norm_num

end RotatedSequence

/-! ### Part 3: Explicit $W_2$, $Z_2$, and $\varepsilon_n$ rate estimates -/

section RateEstimates

/-- Continuity of `stabDistCost`. -/
theorem continuous_stabDistCost : Continuous stabDistCost :=
  (continuous_fst.sub continuous_snd).norm

/-- Sub-quadratic growth `HasGammaCostGrowth stabDistCost 1 1 1`. -/
theorem hasGammaCostGrowth_stabDistCost : HasGammaCostGrowth stabDistCost 1 1 1 :=
  ⟨zero_le_one, one_lt_two, zero_lt_one, zero_lt_one, fun x y ↦
    ⟨(neg_nonpos.mpr zero_le_one).trans (norm_nonneg (x - y)), by
      simp only [stabDistCost_apply, Real.rpow_one, one_mul]; linarith [norm_sub_le x y]⟩⟩

/-- Second moment $m_2(\mu) = \frac{1}{4}$. -/
theorem probMoment_two_stabMu : probMoment stabMu 2 = 1 / 4 := by
  rw [probMoment_two_eq, stabMu_eq_sum,
    integral_fintype_smul_dirac (fun _ ↦ ENNReal.coe_ne_top) stabX]
  simp_rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [ENNReal.coe_toReal, smul_eq_mul, stabX_zero_zero, stabX_zero_one,
    stabX_one_zero, stabX_one_one]
  push_cast; norm_num

/-- Second moment $m_2(\nu^\theta) = \frac{5}{4}$ for all `θ : ℝ`. -/
theorem probMoment_two_stabNuRot (θ : ℝ) : probMoment (stabNuRot θ) 2 = 5 / 4 := by
  rw [probMoment_two_eq, stabNuRot_eq_sum,
    integral_fintype_smul_dirac (fun _ ↦ ENNReal.coe_ne_top) (stabYRot θ)]
  simp_rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rw [Fin.sum_univ_four]
  simp only [ENNReal.coe_toReal, smul_eq_mul, stabYRot, PiLp.sub_apply, PiLp.add_apply,
    stabX_zero_zero, stabX_zero_one, stabX_one_zero, stabX_one_one,
    stabRotVec_zero_coord, stabRotVec_one_coord]
  push_cast; linear_combination Real.cos_sq_add_sin_sq θ

/-- Second moment $m_2(\nu) = \frac{5}{4}$. -/
theorem probMoment_two_stabNu : probMoment stabNu 2 = 5 / 4 := by
  rw [← stabNuRot_zero]; exact probMoment_two_stabNuRot 0

/-- Variance $V(\nu^\theta) = \frac{5}{4}$ for all `θ : ℝ`. -/
theorem measureVariance_stabNuRot (θ : ℝ) : measureVariance (stabNuRot θ) = 5 / 4 := by
  rw [measureVariance_eq_probMoment_sub (memLp_two_stabNuRot θ),
    probMoment_two_stabNuRot, measureMean_stabNuRot, norm_zero]; norm_num

/-- Standard deviation $\sigma_{\nu^\theta} = \frac{\sqrt{5}}{2}$ for all `θ : ℝ`. -/
theorem measureStdDev_stabNuRot (θ : ℝ) : measureStdDev (stabNuRot θ) = Real.sqrt 5 / 2 := by
  rw [measureStdDev_def, measureVariance_stabNuRot, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]

/-- Standard deviation $\sigma_\nu = \frac{\sqrt{5}}{2}$. -/
theorem measureStdDev_stabNu : measureStdDev stabNu = Real.sqrt 5 / 2 := by
  rw [← stabNuRot_zero]; exact measureStdDev_stabNuRot 0

/-- Diagonal 4-atom transport coupling $\frac{1}{4}\sum_{j=0}^3 \delta_{(y_j, y_j^\theta)}$. -/
@[expose] noncomputable def stabTransportCoupling (θ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  ∑ j : Fin 4, ((4⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (stabY j, stabYRot θ j)

lemma isCoupling_stabTransportCoupling (θ : ℝ) :
    TauCeti.IsCoupling (stabTransportCoupling θ) stabNu (stabNuRot θ) :=
  ⟨by rw [Measure.fst, stabTransportCoupling, map_fintype_smul_dirac measurable_fst, stabNu_eq_sum],
   by rw [Measure.snd, stabTransportCoupling, map_fintype_smul_dirac measurable_snd,
     stabNuRot_eq_sum]⟩

private lemma norm_stabY_sub_stabYRot_sq (θ : ℝ) (j : Fin 4) :
    ‖stabY j - stabYRot θ j‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
  have hcoord : ‖stabY j - stabYRot θ j‖ ^ 2 = (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; fin_cases j <;> (simp [stabYRot]; ring)
  rw [hcoord]
  have h1 := Real.cos_sq_add_sin_sq θ
  have h2 := Real.cos_sq_add_sin_sq (θ / 2)
  have h3 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (θ / 2)
  linear_combination h1 - 2 * h3 - 4 * h2

/-- Explicit $W_2$ upper bound $W_2(\nu, \nu^\theta) \le 2 |\sin(\theta / 2)|$. -/
theorem wassersteinEDist_stabNu_stabNuRot_le (θ : ℝ) :
    (TauCeti.wassersteinEDist 2 stabNu (stabNuRot θ)).toReal ≤ 2 * |Real.sin (θ / 2)| := by
  let W₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
    TauCeti.WassersteinSpace.mk stabNu.toProbabilityMeasure
      (hasFiniteMoment_of_memLp_two memLp_two_stabNu)
  let Wθ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
    TauCeti.WassersteinSpace.mk (stabNuRot θ).toProbabilityMeasure
      (hasFiniteMoment_of_memLp_two (memLp_two_stabNuRot θ))
  have hW₀ : ((W₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure _) = stabNu :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hWθ : ((Wθ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure _) = stabNuRot θ :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hc : TauCeti.IsCoupling (stabTransportCoupling θ)
      ((W₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure _)
      ((Wθ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure _) := by
    rw [hW₀, hWθ]; exact isCoupling_stabTransportCoupling θ
  have hsq : (TauCeti.wassersteinEDist 2 stabNu (stabNuRot θ)).toReal ^ 2 ≤
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(stabTransportCoupling θ) := by
    simpa only [TauCeti.WassersteinSpace.dist_def, hW₀, hWθ] using
      TauCeti.WassersteinSpace.dist_sq_le_integral hc
  have hint : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(stabTransportCoupling θ) =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [stabTransportCoupling, integral_fintype_smul_dirac (fun _ ↦ ENNReal.coe_ne_top)]
    simp_rw [norm_stabY_sub_stabYRot_sq θ]; rw [Fin.sum_univ_four]
    simp only [ENNReal.coe_toReal, smul_eq_mul]; push_cast
    rw [mul_pow (2 : ℝ) |Real.sin (θ / 2)|, sq_abs]; ring
  rw [hint] at hsq; have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_sq (by positivity)] at hsqrt

/-- Convergence of the quadratic Wasserstein distance $W_2(\nu, \nu_n) \to 0$ as $n \to \infty$. -/
theorem tendsto_wassersteinEDist_stabTheta :
    Tendsto (fun n : ℕ ↦ (TauCeti.wassersteinEDist 2 stabNu (stabNuRot (stabTheta n))).toReal)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_stabTheta) (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ by
      have hnn : 0 ≤ Real.sin (stabTheta n / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [stabTheta_pos n]) (by linarith [stabTheta_lt_pi n, Real.pi_pos])
      refine (wassersteinEDist_stabNu_stabNuRot_le (stabTheta n)).trans ?_
      rw [abs_of_nonneg hnn]
      linarith [Real.sin_le (by linarith [stabTheta_pos n] : 0 ≤ stabTheta n / 2)]

/-- Rio--Bołbotowski trigonometric $Z_2$ bound for `0 ≤ θ ≤ Real.pi`:
$Z_2(\nu, \nu^\theta) \le \frac{\sqrt{5}}{2}\bigl(2 \sin(\theta / 2)\bigr)$. -/
theorem zolotarev2Dist_stabNu_stabNuRot_le_sin {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    zolotarev2Dist stabNu (stabNuRot θ) ≤ (Real.sqrt 5 / 2) * (2 * Real.sin (θ / 2)) := by
  have hrio := zolotarev2Dist_le_half_stdDev_add_mul_wassersteinEDist memLp_two_stabNu
    (memLp_two_stabNuRot θ) (by rw [measureMean_stabNu, measureMean_stabNuRot])
  rw [measureStdDev_stabNu, measureStdDev_stabNuRot, add_halves] at hrio
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hW : (TauCeti.wassersteinEDist 2 stabNu (stabNuRot θ)).toReal ≤ 2 * Real.sin (θ / 2) := by
    simpa only [abs_of_nonneg hsin_nn] using wassersteinEDist_stabNu_stabNuRot_le θ
  exact hrio.trans (mul_le_mul_of_nonneg_left hW (by positivity))

/-- Linearized Rio--Bołbotowski $Z_2$ bound for `0 ≤ θ ≤ Real.pi`:
$Z_2(\nu, \nu^\theta) \le \frac{\sqrt{5}}{2}\,\theta$. -/
theorem zolotarev2Dist_stabNu_stabNuRot_le_mul {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    zolotarev2Dist stabNu (stabNuRot θ) ≤ (Real.sqrt 5 / 2) * θ :=
  (zolotarev2Dist_stabNu_stabNuRot_le_sin hθ0 hθpi).trans <|
    mul_le_mul_of_nonneg_left (by linarith [Real.sin_le (by linarith : 0 ≤ θ / 2)]) (by positivity)

/-- Penalty sequence $\varepsilon_n = \sqrt{\frac{\sqrt{5}\,\pi}{4(n + 1)}}$. -/
@[expose] noncomputable def stabEps (n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt 5 * Real.pi / (4 * ((n : ℝ) + 1)))

/-- Strict positivity `0 < stabEps n`. -/
theorem stabEps_pos (n : ℕ) : 0 < stabEps n := by
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos_of_pos (by norm_num)
  exact Real.sqrt_pos_of_pos (by positivity)

/-- Exact square $(\varepsilon_n)^2 = \frac{\sqrt{5}\,\pi}{4(n + 1)}$. -/
theorem stabEps_sq (n : ℕ) :
    stabEps n ^ 2 = Real.sqrt 5 * Real.pi / (4 * ((n : ℝ) + 1)) :=
  Real.sq_sqrt (by positivity)

/-- Convergence `stabEps n → 0` as `n → ∞`. -/
theorem tendsto_stabEps : Tendsto stabEps atTop (𝓝 0) := by
  have hinner : Tendsto (fun n : ℕ ↦ Real.sqrt 5 * Real.pi / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ Real.sqrt 5 * Real.pi / (4 * ((n : ℝ) + 1))) =
        fun (n : ℕ) ↦ (Real.sqrt 5 * Real.pi / 4) * ((n : ℝ) + 1)⁻¹ := by ext n; field_simp
    rw [heq]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hinv.const_mul (Real.sqrt 5 * Real.pi / 4)
  change Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt 5 * Real.pi / (4 * ((n : ℝ) + 1)))) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hinner

/-- Explicit quadratic domination `zolotarev2Dist stabNu (stabNuRot (stabTheta n)) ≤ stabEps n ^ 2`.
-/
theorem zolotarev2Dist_stabTheta_le_stabEps_sq (n : ℕ) :
    zolotarev2Dist stabNu (stabNuRot (stabTheta n)) ≤ stabEps n ^ 2 := by
  refine (zolotarev2Dist_stabNu_stabNuRot_le_mul (stabTheta_pos n).le
    (stabTheta_lt_pi n).le).trans_eq ?_
  rw [stabEps_sq, stabTheta]; field_simp; ring

/-- Convergence `zolotarev2Dist stabNu (stabNuRot (stabTheta n)) → 0` as `n → ∞`. -/
theorem tendsto_zolotarev2Dist_stabTheta :
    Tendsto (fun n : ℕ ↦ zolotarev2Dist stabNu (stabNuRot (stabTheta n))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_stabEps.pow 2)
    (fun n ↦ zolotarev2Dist_nonneg stabNu (stabNuRot (stabTheta n)))
    zolotarev2Dist_stabTheta_le_stabEps_sq

/-- Slow-vanishing penalty rate
`(zolotarev2Dist stabMu stabMu + zolotarev2Dist stabNu (stabNuRot (stabTheta n))) / stabEps n → 0`.
-/
theorem tendsto_zolotarev2Dist_div_stabEps :
    Tendsto (fun n : ℕ ↦
      (zolotarev2Dist stabMu stabMu + zolotarev2Dist stabNu (stabNuRot (stabTheta n))) / stabEps n)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_stabEps
    (fun n ↦ div_nonneg
      (add_nonneg (zolotarev2Dist_nonneg _ _) (zolotarev2Dist_nonneg _ _)) (stabEps_pos n).le)
    fun n ↦ ?_
  rw [zolotarev2Dist_self, zero_add]; have hε := stabEps_pos n
  exact (div_le_div_of_nonneg_right (zolotarev2Dist_stabTheta_le_stabEps_sq n) hε.le).trans_eq
    (by rw [sq, mul_div_cancel_right₀ _ hε.ne'])

end RateEstimates

/-! ### Part 4: Limit $(\mathrm{M^2OT})$ uniqueness and full-sequence convergence upgrades -/

section StabilizationUpgrade

/-- Canonical limit bi-martingale pair `(\gamma, y\,\gamma)` for `stabOptPlan`. -/
@[expose] noncomputable def stabOptPair : BimartingaleMeasurePair (EuclideanSpace ℝ (Fin 2)) :=
  ⟨stabOptPlan.toSignedMeasure, stabOptPlan.withDensityᵥ Prod.snd⟩

/-- `(stabOptPlan, stabOptPair.q)` belongs to `optBimartingalePairs stabMu stabNu`. -/
theorem stabOptPair_mem_optBimartingalePairs :
    (stabOptPlan, stabOptPair.q) ∈ optBimartingalePairs stabMu stabNu := by
  rw [(convexOrder_iff_optBimartingalePairs_eq memLp_two_stabMu memLp_two_stabNu
    (by rw [measureMean_stabMu, measureMean_stabNu])).mp convexOrder_stabMu_stabNu]
  exact ⟨isMartingaleCouplingMeasure_stabOptPlan, rfl⟩

/-- Evaluation of `m2otLimitFunctional` at `stabOptPair` gives $\frac{2}{3}$. -/
theorem m2otLimitFunctional_stabOptPair :
    m2otLimitFunctional stabDistCost stabMu stabNu stabOptPair = ((2 / 3 : ℝ) : EReal) := by
  rw [m2otLimitFunctional_eq_integral continuous_stabDistCost hasGammaCostGrowth_stabDistCost
    memLp_two_stabMu memLp_two_stabNu (p := stabOptPair)
    (γ := stabOptPlan.toProbabilityMeasure.toFiniteMeasure) rfl
    stabOptPair_mem_optBimartingalePairs]
  change ((∫ z, stabDistCost z ∂stabOptPlan : ℝ) : EReal) = _
  rw [integral_stabDistCost_stabOptPlan]

/-- **Unique minimization of `m2otLimitFunctional` on the stability data**: `p` minimizes
`m2otLimitFunctional stabDistCost stabMu stabNu` on `Set.univ` if and only if `p = stabOptPair`. -/
theorem isMinOn_m2otLimitFunctional_stab_iff
    (p : BimartingaleMeasurePair (EuclideanSpace ℝ (Fin 2))) :
    IsMinOn (m2otLimitFunctional stabDistCost stabMu stabNu) Set.univ p ↔ p = stabOptPair := by
  have hopt_set := (convexOrder_iff_optBimartingalePairs_eq memLp_two_stabMu memLp_two_stabNu
    (by rw [measureMean_stabMu, measureMean_stabNu])).mp convexOrder_stabMu_stabNu
  rw [isMinOn_iff]; refine ⟨fun hmin ↦ ?_, fun hp p' _ ↦ ?_⟩
  · have hle : m2otLimitFunctional stabDistCost stabMu stabNu p ≤ ((2 / 3 : ℝ) : EReal) := by
      simpa only [m2otLimitFunctional_stabOptPair] using hmin stabOptPair (Set.mem_univ _)
    have hex : ∃ γ : FiniteMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        p.gamma = (γ : Measure _).toSignedMeasure ∧
          ((γ : Measure _), p.q) ∈ optBimartingalePairs stabMu stabNu := by
      by_contra hnot; rw [m2otLimitFunctional_eq_top_of_not_opt stabDistCost hnot] at hle
      exact (EReal.coe_lt_top (2 / 3 : ℝ)).not_ge hle
    rcases hex with ⟨γ, hγ_pos, hγ_opt⟩
    rw [m2otLimitFunctional_eq_integral continuous_stabDistCost hasGammaCostGrowth_stabDistCost
      memLp_two_stabMu memLp_two_stabNu hγ_pos hγ_opt, EReal.coe_le_coe_iff] at hle
    rw [hopt_set] at hγ_opt; rcases hγ_opt with ⟨hmart, hq_eq⟩
    have hγ_eq : (γ : Measure _) = stabOptPlan :=
      (integral_stabDistCost_eq_two_thirds_iff hmart).mp
        (le_antisymm hle (two_thirds_le_integral_stabDistCost_of_martingale hmart))
    have hγ_fin : γ = stabOptPlan.toProbabilityMeasure.toFiniteMeasure := Subtype.ext hγ_eq
    refine BimartingaleMeasurePair.ext ?_ (hq_eq.trans (by rw [hγ_eq]; rfl))
    rw [hγ_pos, hγ_fin]; rfl
  · rw [hp, m2otLimitFunctional_stabOptPair]
    by_cases hex : ∃ γ : FiniteMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        p'.gamma = (γ : Measure _).toSignedMeasure ∧
          ((γ : Measure _), p'.q) ∈ optBimartingalePairs stabMu stabNu
    · rcases hex with ⟨γ, hγ_pos, hγ_opt⟩
      rw [m2otLimitFunctional_eq_integral continuous_stabDistCost hasGammaCostGrowth_stabDistCost
        memLp_two_stabMu memLp_two_stabNu hγ_pos hγ_opt, EReal.coe_le_coe_iff]
      rw [hopt_set] at hγ_opt; exact two_thirds_le_integral_stabDistCost_of_martingale hγ_opt.1
    · rw [m2otLimitFunctional_eq_top_of_not_opt stabDistCost hex]; exact le_top

/-- **Well-posedness of each approximating bi-martingale problem $(\mathrm{M^2OT}_n)$** for
`stabMu`, `stabNuRot (stabTheta n)`, and `stabEps n`. -/
theorem exists_isMinOn_m2otApproxFunctional_stab (n : ℕ) :
    ∃ (pₙ : BimartingaleMeasurePair (EuclideanSpace ℝ (Fin 2)))
      (γₙ : FiniteMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      pₙ.gamma = (γₙ : Measure _).toSignedMeasure ∧
        ((γₙ : Measure _), pₙ.q) ∈ bimartingalePairs stabMu (stabNuRot (stabTheta n)) ∧
        IsMinOn (m2otApproxFunctional stabDistCost stabMu (stabNuRot (stabTheta n)) (stabEps n))
          Set.univ pₙ := by
  obtain ⟨pₙ, γₙ, hγₙ, hmemₙ, _, _, hminₙ, _, _⟩ :=
    exists_isMinOn_m2otApproxFunctional continuous_stabDistCost hasGammaCostGrowth_stabDistCost
      memLp_two_stabMu (memLp_two_stabNuRot (stabTheta n))
      (by rw [measureMean_stabMu, measureMean_stabNuRot]) (stabEps_pos n)
  exact ⟨pₙ, γₙ, hγₙ, hmemₙ, hminₙ⟩

/-- **Subsequential compactness of $(\mathrm{M^2OT}_n)$ minimizers on the stability data**. -/
theorem exists_subseq_tendsto_martingale_of_minimizers_stab
    {ps : ℕ → BimartingaleMeasurePair (EuclideanSpace ℝ (Fin 2))}
    (hps : ∀ n, IsMinOn
      (m2otApproxFunctional stabDistCost stabMu (stabNuRot (stabTheta n)) (stabEps n))
      Set.univ (ps n)) :
    ∃ (p₀ : BimartingaleMeasurePair (EuclideanSpace ℝ (Fin 2)))
      (γ₀ : FiniteMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) (φ : ℕ → ℕ),
      StrictMono φ ∧ p₀.gamma = (γ₀ : Measure _).toSignedMeasure ∧
        IsMartingaleCouplingMeasure (γ₀ : Measure _) stabMu stabNu ∧
        p₀.q = (γ₀ : Measure _).withDensityᵥ Prod.snd ∧ Tendsto (ps ∘ φ) atTop (𝓝 p₀) := by
  obtain ⟨p₀, γ₀, φ, hφ, hγ₀, hopt₀, htend⟩ :=
    exists_subseq_tendsto_of_minimizers continuous_stabDistCost hasGammaCostGrowth_stabDistCost
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) memLp_two_stabMu memLp_two_stabNu
      (fun _ ↦ memLp_two_stabMu) (fun n ↦ memLp_two_stabNuRot (stabTheta n))
      (fun _ ↦ rfl) (fun n ↦ by rw [measureMean_stabNuRot, measureMean_stabNu])
      (by rw [measureMean_stabMu, measureMean_stabNu])
      (by simp [zolotarev2Dist_self]) tendsto_zolotarev2Dist_stabTheta
      stabEps_pos tendsto_stabEps hps
  rw [(convexOrder_iff_optBimartingalePairs_eq memLp_two_stabMu memLp_two_stabNu
    (by rw [measureMean_stabMu, measureMean_stabNu])).mp convexOrder_stabMu_stabNu] at hopt₀
  exact ⟨p₀, γ₀, φ, hφ, hγ₀, hopt₀.1, hopt₀.2, htend⟩

private lemma tendsto_atTop_of_forall_strictMono_subseq {α : Type*} {x : ℕ → α} {f : Filter α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k ↦ x (φ (ψ k))) atTop f) :
    Tendsto x atTop f := by
  by_contra hnot
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨φ, hφ_mono, hφ_notMem⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, _, hψ_tend⟩ := h φ hφ_mono
  obtain ⟨k, hk⟩ := (hψ_tend.eventually_mem hs).exists
  exact hφ_notMem (ψ k) hk

/-- **Urysohn uniqueness upgrade on `BimartingaleMeasurePair`**: if every subsequence of `ps` has a
further subsequence converging to a minimizer of `m2otLimitFunctional stabDistCost stabMu stabNu`,
then `ps` converges weakly to `stabOptPair`. -/
theorem tendsto_of_forall_subseq_tendsto_stabOptPair
    {ps : ℕ → BimartingaleMeasurePair (EuclideanSpace ℝ (Fin 2))}
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (p₀ : BimartingaleMeasurePair (EuclideanSpace ℝ (Fin 2))) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ IsMinOn (m2otLimitFunctional stabDistCost stabMu stabNu) Set.univ p₀ ∧
          Tendsto (fun k ↦ ps (φ (ψ k))) atTop (𝓝 p₀)) :
    Tendsto ps atTop (𝓝 stabOptPair) :=
  tendsto_atTop_of_forall_strictMono_subseq fun φ hφ ↦ by
    obtain ⟨p₀, ψ, hψ, hmin, htend⟩ := hsub φ hφ
    rw [(isMinOn_m2otLimitFunctional_stab_iff p₀).mp hmin] at htend; exact ⟨ψ, hψ, htend⟩

/-- **Urysohn uniqueness upgrade on `FiniteMeasure`**: if every subsequence of `γs` has a further
subsequence converging weakly to a martingale coupling between `stabMu` and `stabNu` minimizing
`stabDistCost`, then `γs` converges weakly to `stabOptPlan`. -/
theorem tendsto_of_forall_subseq_tendsto_stabOptPlan
    {γs : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (γ₀ : FiniteMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ IsMartingaleCouplingMeasure (γ₀ : Measure _) stabMu stabNu ∧
          IsMinOn (fun η ↦ ∫ z, stabDistCost z ∂η)
            {η | IsMartingaleCouplingMeasure η stabMu stabNu} (γ₀ : Measure _) ∧
          Tendsto (fun k ↦ γs (φ (ψ k))) atTop (𝓝 γ₀)) :
    Tendsto γs atTop (𝓝 stabOptPlan.toProbabilityMeasure.toFiniteMeasure) :=
  tendsto_atTop_of_forall_strictMono_subseq fun φ hφ ↦ by
    obtain ⟨γ₀, ψ, hψ, hmart, hmin, htend⟩ := hsub φ hφ
    have hγ₀_eq : γ₀ = stabOptPlan.toProbabilityMeasure.toFiniteMeasure :=
      Subtype.ext ((isMinOn_stabDistCost_martingale_iff hmart).mp hmin)
    rw [hγ₀_eq] at htend; exact ⟨ψ, hψ, htend⟩

/-- Projection of weak convergence `ps n → stabOptPair` in `BimartingaleMeasurePair` to weak
convergence `γs n ⇀ stabOptPlan` in `FiniteMeasure`. -/
theorem tendsto_finiteMeasure_of_tendsto_stabOptPair
    {ps : ℕ → BimartingaleMeasurePair (EuclideanSpace ℝ (Fin 2))}
    {γs : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hγs : ∀ n, (ps n).gamma = (γs n : Measure _).toSignedMeasure)
    (htend : Tendsto ps atTop (𝓝 stabOptPair)) :
    Tendsto γs atTop (𝓝 stabOptPlan.toProbabilityMeasure.toFiniteMeasure) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro φ
  have hsc := (tendsto_bimartingaleMeasurePair_iff.mp htend).1 φ
  have heq_n : ∀ n, ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; (ps n).gamma] =
      ∫ z, φ z ∂(γs n : Measure _) := fun n ↦ by
    rw [hγs n, VectorMeasure.integral_mul_toSignedMeasure]
  have heq_0 : ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; stabOptPair.gamma] =
      ∫ z, φ z ∂(stabOptPlan.toProbabilityMeasure.toFiniteMeasure : Measure _) := by
    change ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; stabOptPlan.toSignedMeasure] =
      ∫ z, φ z ∂stabOptPlan
    rw [VectorMeasure.integral_mul_toSignedMeasure]
  rw [heq_0] at hsc; exact hsc.congr heq_n

private lemma norm_stabX_le (i : Fin 2) : ‖stabX i‖ ≤ 1 / 2 := by
  have hsq : ‖stabX i‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; fin_cases i <;> simp
  have h := Real.sqrt_le_sqrt hsq.le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h

private lemma norm_stabYRot_le (θ : ℝ) (j : Fin 4) : ‖stabYRot θ j‖ ≤ 3 / 2 := by
  fin_cases j <;> simp only [stabYRot]
  · exact (norm_sub_le _ _).trans (by linarith [norm_stabX_le 0, norm_stabRotVec θ])
  · exact (norm_sub_le _ _).trans (by linarith [norm_stabX_le 1, norm_stabRotVec θ])
  · exact (norm_add_le _ _).trans (by linarith [norm_stabX_le 0, norm_stabRotVec θ])
  · exact (norm_add_le _ _).trans (by linarith [norm_stabX_le 1, norm_stabRotVec θ])

private lemma ae_stabDistCost_le_two_of_isCoupling (θ : ℝ)
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hcoup : TauCeti.IsCoupling γ stabMu (stabNuRot θ)) :
    ∀ᵐ z ∂γ, stabDistCost z ≤ 2 := by
  classical
  let sx : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image stabX
  let sy : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image (stabYRot θ)
  have h1 : ∀ᵐ z ∂γ, z.1 ∈ sx := (ae_map_iff measurable_fst.aemeasurable sx.measurableSet).mp
    (by rw [← Measure.fst, hcoup.fst_eq]; exact ae_mem_image_of_eq_sum_dirac stabMu_eq_sum)
  have h2 : ∀ᵐ z ∂γ, z.2 ∈ sy := (ae_map_iff measurable_snd.aemeasurable sy.measurableSet).mp
    (by rw [← Measure.snd, hcoup.snd_eq]; exact ae_mem_image_of_eq_sum_dirac (stabNuRot_eq_sum θ))
  filter_upwards [h1, h2] with z hz1 hz2
  rcases Finset.mem_image.mp hz1 with ⟨i, _, hi⟩
  rcases Finset.mem_image.mp hz2 with ⟨j, _, hj⟩
  rw [stabDistCost_apply, ← hi, ← hj]
  exact (norm_sub_le _ _).trans (by linarith [norm_stabX_le i, norm_stabYRot_le θ j])

/-- **Convergence of the bare transport cost along stabilizing couplings**: for any sequence `γs n`
of couplings between `stabMu` and `stabNuRot (stabTheta n)` converging weakly to `stabOptPlan`,
$\iint \|x - y\|\,\mathrm{d}\gamma_n \to \iint \|x - y\|\,\mathrm{d}\gamma = \frac{2}{3}$. -/
theorem tendsto_integral_stabDistCost_of_tendsto_stabOptPlan
    {γs : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hcoup : ∀ n, TauCeti.IsCoupling (γs n : Measure _) stabMu (stabNuRot (stabTheta n)))
    (htend : Tendsto γs atTop (𝓝 stabOptPlan.toProbabilityMeasure.toFiniteMeasure)) :
    Tendsto (fun n ↦ ∫ z, stabDistCost z ∂(γs n : Measure _)) atTop (𝓝 (2 / 3)) := by
  have hnn (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
      0 ≤ min (stabDistCost z) 2 := le_min (norm_nonneg _) (by norm_num)
  have hle (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
      min (stabDistCost z) 2 ≤ 2 := min_le_right _ _
  let φ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ᵇ ℝ :=
    { toFun := fun z ↦ min (stabDistCost z) 2
      continuous_toFun := continuous_stabDistCost.min continuous_const
      map_bounded' := ⟨4, fun z₁ z₂ ↦ by
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [hnn z₁, hle z₂], by linarith [hnn z₂, hle z₁]⟩⟩ }
  have hφ_tend := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp htend) φ
  have heq_n : ∀ n, ∫ z, φ z ∂(γs n : Measure _) = ∫ z, stabDistCost z ∂(γs n : Measure _) :=
    fun n ↦ integral_congr_ae <|
      (ae_stabDistCost_le_two_of_isCoupling (stabTheta n) (hcoup n)).mono fun _ hz ↦ min_eq_left hz
  have hcoup_0 : TauCeti.IsCoupling stabOptPlan stabMu (stabNuRot 0) := by
    simpa only [stabNuRot_zero] using isMartingaleCouplingMeasure_stabOptPlan.isCoupling
  let γ₀ : FiniteMeasure _ := stabOptPlan.toProbabilityMeasure.toFiniteMeasure
  have heq_0 : ∫ z, φ z ∂(γ₀ : Measure _) = 2 / 3 := by
    change ∫ z, φ z ∂stabOptPlan = 2 / 3
    refine (integral_congr_ae ?_).trans integral_stabDistCost_stabOptPlan
    exact (ae_stabDistCost_le_two_of_isCoupling 0 hcoup_0).mono fun _ hz ↦ min_eq_left hz
  rw [heq_0] at hφ_tend; exact hφ_tend.congr heq_n

/-- **Full-sequence stabilization theorem (`L2135–2140`)**: for the rotated Brückerhoff--Juillet
sequence $\nu_n = \nu_{\theta_n}$ with $\theta_n = \frac{\pi}{2(n+1)}$ and
$\varepsilon_n = \sqrt{\frac{\sqrt{5}\pi}{4(n+1)}}$, every sequence of global minimizers
$(\gamma_n, q_n)$ of $(\mathrm{M^2OT}_n)$ (whose existence is guaranteed) satisfies full-sequence
weak convergence $(\gamma_n, q_n) \rightharpoonup (\gamma, y\gamma)$ to the unique optimal limit
martingale plan `stabOptPlan`, bare transport cost convergence
$\iint \|x - y\|\,\mathrm{d}\gamma_n \to \frac{2}{3} = \iint \|x - y\|\,\mathrm{d}\gamma$, and
minimal penalized cost convergence to $\frac{2}{3}$. -/
theorem stabilization_full_convergence_of_minimizers :
    (∃ (γs : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (qs : ℕ → VectorMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))),
      ∀ n, ((γs n : Measure _), qs n) ∈ bimartingalePairs stabMu (stabNuRot (stabTheta n)) ∧
        IsMinOn (m2otApproxFunctional stabDistCost stabMu (stabNuRot (stabTheta n)) (stabEps n))
          Set.univ ⟨(γs n : Measure _).toSignedMeasure, qs n⟩) ∧
    (∀ (γs : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (qs : ℕ → VectorMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))),
      (∀ n, IsMinOn
        (m2otApproxFunctional stabDistCost stabMu (stabNuRot (stabTheta n)) (stabEps n))
        Set.univ ⟨(γs n : Measure _).toSignedMeasure, qs n⟩) →
        Tendsto (fun n ↦ (⟨(γs n : Measure _).toSignedMeasure, qs n⟩ :
          BimartingaleMeasurePair (EuclideanSpace ℝ (Fin 2)))) atTop (𝓝 stabOptPair) ∧
        Tendsto γs atTop (𝓝 stabOptPlan.toProbabilityMeasure.toFiniteMeasure) ∧
        Tendsto (fun n ↦ ∫ z, stabDistCost z ∂(γs n : Measure _)) atTop (𝓝 (2 / 3)) ∧
        Tendsto (fun n ↦ ⨅ p,
          m2otApproxFunctional stabDistCost stabMu (stabNuRot (stabTheta n)) (stabEps n) p)
          atTop (𝓝 ((2 / 3 : ℝ) : EReal))) := by
  obtain ⟨hex, _, hsub, htiInf⟩ := exists_subseq_tendsto_isMinOn_martingale_of_convexOrder
    continuous_stabDistCost hasGammaCostGrowth_stabDistCost convexOrder_stabMu_stabNu
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) memLp_two_stabMu memLp_two_stabNu
    (fun _ ↦ memLp_two_stabMu) (fun n ↦ memLp_two_stabNuRot (stabTheta n))
    (fun _ ↦ rfl) (fun n ↦ by rw [measureMean_stabNuRot, measureMean_stabNu])
    (by simp [zolotarev2Dist_self]) tendsto_zolotarev2Dist_stabTheta
    stabEps_pos tendsto_stabEps tendsto_zolotarev2Dist_div_stabEps
  refine ⟨?_, fun γs qs hmin ↦ ?_⟩
  · rcases hex with ⟨γs, qs, hspec⟩
    exact ⟨γs, qs, fun n ↦ ⟨(hspec n).1, (hspec n).2.2⟩⟩
  · have hcoup : ∀ n, TauCeti.IsCoupling (γs n : Measure _) stabMu (stabNuRot (stabTheta n)) :=
      fun n ↦ by
        obtain ⟨p₀, _, _, _, _, hp₀_lt, _, _, _⟩ := exists_isMinOn_m2otApproxFunctional
          continuous_stabDistCost hasGammaCostGrowth_stabDistCost
          memLp_two_stabMu (memLp_two_stabNuRot (stabTheta n))
          (by rw [measureMean_stabMu, measureMean_stabNuRot]) (stabEps_pos n)
        have hlt : m2otApproxFunctional stabDistCost stabMu (stabNuRot (stabTheta n)) (stabEps n)
            ⟨(γs n : Measure _).toSignedMeasure, qs n⟩ < ⊤ :=
          (hmin n (Set.mem_univ p₀)).trans_lt hp₀_lt
        have hfeas : isFeasiblePair stabMu (stabNuRot (stabTheta n))
            ⟨(γs n : Measure _).toSignedMeasure, qs n⟩ := by
          by_contra hnot
          rw [m2otApproxFunctional_eq_top_of_not_isFeasiblePair stabDistCost (stabEps n) hnot]
            at hlt
          exact lt_irrefl ⊤ hlt
        obtain ⟨γ', hγ', hmem'⟩ := hfeas
        have hpos1 := toSignedMeasure_toJordanDecomposition_posPart
          (γs n : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
        have hpos2 := toSignedMeasure_toJordanDecomposition_posPart
          (γ' : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
        have hpos_eq := congrArg
          (fun s : SignedMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
            s.toJordanDecomposition.posPart) hγ'
        have hγ_eq :
            (γs n : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) =
              (γ' : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
          hpos1.symm.trans (hpos_eq.trans hpos2)
        rw [hγ_eq]
        exact (mem_bimartingalePairs_iff.mp hmem').1
    have hps : Tendsto (fun n ↦ (⟨(γs n : Measure _).toSignedMeasure, qs n⟩ :
        BimartingaleMeasurePair (EuclideanSpace ℝ (Fin 2)))) atTop (𝓝 stabOptPair) := by
      refine tendsto_of_forall_subseq_tendsto_stabOptPair fun φ hφ ↦ ?_
      have hres := exists_subseq_tendsto_isMinOn_m2otLimitFunctional
        continuous_stabDistCost hasGammaCostGrowth_stabDistCost
        (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) memLp_two_stabMu memLp_two_stabNu
        (fun _ ↦ memLp_two_stabMu) (fun k ↦ memLp_two_stabNuRot (stabTheta (φ k)))
        (fun _ ↦ rfl) (fun k ↦ by rw [measureMean_stabNuRot, measureMean_stabNu])
        (by rw [measureMean_stabMu, measureMean_stabNu])
        (by simp [zolotarev2Dist_self]) (tendsto_zolotarev2Dist_stabTheta.comp hφ.tendsto_atTop)
        (fun k ↦ stabEps_pos (φ k)) (tendsto_stabEps.comp hφ.tendsto_atTop)
        (tendsto_zolotarev2Dist_div_stabEps.comp hφ.tendsto_atTop)
      have hpack := hres.2.1 (fun k ↦ ⟨(γs (φ k) : Measure _).toSignedMeasure, qs (φ k)⟩)
        (fun k ↦ hmin (φ k))
      rcases hpack with ⟨p₀, _, ψ, hψ, _, _, hps_tend, hmin₀, _, _⟩
      exact ⟨p₀, ψ, hψ, hmin₀, hps_tend⟩
    have hγs : Tendsto γs atTop (𝓝 stabOptPlan.toProbabilityMeasure.toFiniteMeasure) :=
      tendsto_finiteMeasure_of_tendsto_stabOptPair (fun _ ↦ rfl) hps
    have hcost : Tendsto (fun n ↦ ∫ z, stabDistCost z ∂(γs n : Measure _)) atTop (𝓝 (2 / 3)) :=
      tendsto_integral_stabDistCost_of_tendsto_stabOptPlan hcoup hγs
    have hval : Tendsto (fun n ↦ ⨅ p,
        m2otApproxFunctional stabDistCost stabMu (stabNuRot (stabTheta n)) (stabEps n) p)
        atTop (𝓝 ((2 / 3 : ℝ) : EReal)) := by
      have hinf_eq :
          (⨅ γ ∈ {γ | IsMartingaleCouplingMeasure γ stabMu stabNu},
            ((∫ z, stabDistCost z ∂γ : ℝ) : EReal)) = ((2 / 3 : ℝ) : EReal) := by
        refine le_antisymm ?_ ?_
        · exact (iInf₂_le stabOptPlan isMartingaleCouplingMeasure_stabOptPlan).trans_eq
            (by rw [integral_stabDistCost_stabOptPlan])
        · exact le_iInf fun γ ↦ le_iInf fun hγ ↦ EReal.coe_le_coe_iff.mpr
            (two_thirds_le_integral_stabDistCost_of_martingale hγ)
      simpa only [hinf_eq] using htiInf
    exact ⟨hps, hγs, hcost, hval⟩

end StabilizationUpgrade

end Papers.arxiv_2510_27451
