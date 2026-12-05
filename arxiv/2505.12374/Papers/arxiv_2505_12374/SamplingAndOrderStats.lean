module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut H. Pitters, "Levy's second arcsine
   law via the ballot theorem", arXiv:2505.12374, https://arxiv.org/abs/2505.12374. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2505_12374.Defs
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Sampling the Occupation Time and Uniform Order Statistics (`arXiv:2505.12374`)

This module formalizes the Brownian scaling reduction (`main2.tex:93`), Proposition 3
(`\label{prop:sampling}`, `main2.tex:95-107`), and the First Step (`main2.tex:117-122`) of
Helmut H. Pitters, *Lévy's second arcsine law via the ballot theorem* (`arXiv:2505.12374`):

1. **Brownian Scaling of the Occupation Time** (`main2.tex:93`):
   rescaling time by $t > 0$ and space by $t^{-1/2}$ preserves Brownian motion and identifies
   `occupationTime B t` with `unitOccupationTime (rescaledProcess B ⟨t, ht.le⟩)`.
2. **Proposition 3: Sampling the Occupation Time** (`\label{prop:sampling}`, `main2.tex:95-107`):
   the $m$-th moment $\mathbb{E}[(\int_0^1 \mathbf{1}_{(0, \infty)}(B_s)\,ds)^m]$ of the unit
   occupation time equals the persistence probability
   $\mathbb{P}\{B_{U_1} > 0, \dots, B_{U_m} > 0\}$
   at $m$ independent $\mathrm{Uniform}(0, 1)$ sampling times independent of $B$.
3. **First Step: Uniform Order Statistics and Poisson Arrival Times** (`main2.tex:117-122`):
   permutation invariance of persistence under `TauCeti.orderStatistic`, Pyke's representation of
   uniform order statistics as normalized exponential arrival times $(T'_1/T'_{m+1}, \dots,
   T'_m/T'_{m+1})$ independent of $T'_{m+1} \sim \mathrm{Gamma}(m + 1, 1)$, and Brownian scaling at
   the independent random horizon $T'_{m+1}$, yielding
   $\mathbb{P}\{B_{U_1} > 0, \dots, B_{U_m} > 0\} =
   \mathbb{P}\{B_{T'_1} > 0, \dots, B_{T'_m} > 0\}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12374

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*}

/-! ### Section 1: Brownian Scaling of the Occupation Time (`main2.tex:93`) -/

/-- The time-space rescaled process $\tilde{B}^{(t)}_u(\omega) \coloneqq t^{-1/2} B_{t u}(\omega)$
for $t \ge 0$ (`main2.tex:93, 118`). -/
def rescaledProcess (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (u : ℝ≥0) (ω : Ω) : ℝ :=
  (√(t : ℝ))⁻¹ * B (t * u) ω

theorem rescaledProcess_def (B : ℝ≥0 → Ω → ℝ) (t u : ℝ≥0) (ω : Ω) :
    rescaledProcess B t u ω = (√(t : ℝ))⁻¹ * B (t * u) ω := by rfl

@[simp]
theorem rescaledProcess_apply (B : ℝ≥0 → Ω → ℝ) (t u : ℝ≥0) (ω : Ω) :
    rescaledProcess B t u ω = (√(t : ℝ))⁻¹ * B (t * u) ω := by rfl

/-- If $B$ is a pre-Brownian motion and $t \ne 0$, then `rescaledProcess B t` is a pre-Brownian
motion (`main2.tex:93, 118`). -/
theorem isPreBrownianReal_rescaledProcess [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {t : ℝ≥0} (ht : t ≠ 0) :
    IsPreBrownianReal (rescaledProcess B t) P :=
  hB.smul ht

/-- If $B$ is a Brownian motion and $t \ne 0$, then `rescaledProcess B t` is a Brownian motion
(`main2.tex:93, 118`). -/
theorem isBrownianReal_rescaledProcess [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : t ≠ 0) :
    IsBrownianReal (rescaledProcess B t) P :=
  hB.smul ht

/-- Pathwise scaling identity: for $t > 0$, the proportion of time `occupationTime B t ω` that $B$
spends above zero during $[0, t]$ equals the unit occupation time of the Brownian-rescaled process
`rescaledProcess B ⟨t, ht.le⟩` (`main2.tex:93`). -/
theorem occupationTime_eq_unitOccupationTime_rescaledProcess (B : ℝ≥0 → Ω → ℝ)
    {t : ℝ} (ht : 0 < t) (ω : Ω) :
    occupationTime B t ω = unitOccupationTime (rescaledProcess B ⟨t, ht.le⟩) ω :=
  occupationTime_eq_unitOccupationTime_rescaled B ht (inv_pos.mpr (Real.sqrt_pos.mpr ht)) ω

/-- Distributional reduction of `occupationTime B t` ($t > 0$) to `unitOccupationTime` of the
rescaled process `rescaledProcess B ⟨t, ht.le⟩` (`main2.tex:93`). -/
theorem hasLaw_occupationTime_of_unitOccupationTime [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {t : ℝ} (ht : 0 < t) {μ : Measure ℝ}
    (hlaw : HasLaw (unitOccupationTime (rescaledProcess B ⟨t, ht.le⟩)) μ P) :
    HasLaw (occupationTime B t) μ P := by
  have heq : occupationTime B t = unitOccupationTime (rescaledProcess B ⟨t, ht.le⟩) :=
    funext (occupationTime_eq_unitOccupationTime_rescaledProcess B ht)
  rwa [heq]

/-! ### Section 2: Proposition 3 — Sampling the Occupation Time (`main2.tex:95-107`) -/

/-- Integrating `u ↦ f (γ u.toNNReal)` against `TauCeti.Probability.uniformMeasure 0 1` equals the
interval integral $\int_0^1 f(\gamma(s))\,ds$ (`main2.tex:104-106`). -/
theorem integral_comp_uniformMeasure_zero_one (γ : ℝ≥0 → ℝ) (f : ℝ → ℝ) :
    ∫ u : ℝ, f (γ u.toNNReal) ∂TauCeti.Probability.uniformMeasure 0 1 =
      ∫ s in (0 : ℝ)..1, f (γ s.toNNReal) := by
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp

/-- Integrating `u ↦ posIndicator (γ u.toNNReal)` against `TauCeti.Probability.uniformMeasure 0 1`
equals $\int_0^1 \mathbf{1}_{(0, \infty)}(\gamma(s))\,ds$ (`main2.tex:104-106`). -/
theorem integral_posIndicator_uniformMeasure_zero_one (γ : ℝ≥0 → ℝ) :
    ∫ u : ℝ, posIndicator (γ u.toNNReal) ∂TauCeti.Probability.uniformMeasure 0 1 =
      ∫ s in (0 : ℝ)..1, posIndicator (γ s.toNNReal) :=
  integral_comp_uniformMeasure_zero_one γ posIndicator

/-- Deterministic product-integral identity on $(0, 1)^m$ for a general function $f : \mathbb{R} \to
\mathbb{R}$ (`main2.tex:104-105`):
$$\int_{(0, 1)^m} \prod_{k=1}^m f(\gamma(u_k))\,du_1 \cdots du_m =
  \left(\int_0^1 f(\gamma(s))\,ds\right)^m.$$ -/
theorem integral_prod_comp_pi_uniformMeasure (γ : ℝ≥0 → ℝ) (f : ℝ → ℝ) (m : ℕ) :
    ∫ u : Fin m → ℝ, (∏ k : Fin m, f (γ (u k).toNNReal))
        ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) =
      (∫ s in (0 : ℝ)..1, f (γ s.toNNReal)) ^ m := by
  rw [MeasureTheory.integral_fintype_prod_eq_pow (fun u : ℝ ↦ f (γ u.toNNReal)),
    Fintype.card_fin, integral_comp_uniformMeasure_zero_one]

/-- Deterministic product-integral identity on $(0, 1)^m$ for `posIndicator` (`main2.tex:104-106`):
$$\int_{(0, 1)^m} \prod_{k=1}^m \mathbf{1}_{(0, \infty)}(\gamma(u_k))\,du_1 \cdots du_m =
  \left(\int_0^1 \mathbf{1}_{(0, \infty)}(\gamma(s))\,ds\right)^m.$$ -/
theorem integral_prod_posIndicator_pi_uniformMeasure (γ : ℝ≥0 → ℝ) (m : ℕ) :
    ∫ u : Fin m → ℝ, (∏ k : Fin m, posIndicator (γ (u k).toNNReal))
        ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) =
      (∫ s in (0 : ℝ)..1, posIndicator (γ s.toNNReal)) ^ m :=
  integral_prod_comp_pi_uniformMeasure γ posIndicator m

/-- The product $\prod_{k=1}^m \mathbf{1}_{(0, \infty)}(x_k)$ equals the indicator of the positive
orthant $\{x \in \mathbb{R}^m : \forall k,\, 0 < x_k\}$ (`main2.tex:104-106`). -/
theorem prod_posIndicator_eq_indicator {m : ℕ} (x : Fin m → ℝ) :
    (∏ k : Fin m, posIndicator (x k)) =
      {y : Fin m → ℝ | ∀ k : Fin m, 0 < y k}.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : ∀ k : Fin m, 0 < x k
  · rw [Set.indicator_of_mem hx, Finset.prod_eq_one]
    intro k _
    exact posIndicator_of_pos (hx k)
  · rw [Set.indicator_of_notMem hx]
    push Not at hx
    rcases hx with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (posIndicator_of_nonpos hk)

private lemma measurable_eval_toNNReal [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t))
    {m : ℕ} (k : Fin m) :
    Measurable (fun p : Ω × (Fin m → ℝ) ↦ B (p.2 k).toNNReal p.1) := by
  have hunc : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable hcont hmeas
  exact hunc.comp ((continuous_real_toNNReal.measurable.comp
    ((measurable_pi_apply k).comp measurable_snd)).prodMk measurable_fst)

private lemma measurableSet_forall_pos_prod [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) (m : ℕ) :
    MeasurableSet {p : Ω × (Fin m → ℝ) | ∀ k : Fin m, 0 < B (p.2 k).toNNReal p.1} := by
  have heq : {p : Ω × (Fin m → ℝ) | ∀ k : Fin m, 0 < B (p.2 k).toNNReal p.1} =
      ⋂ k : Fin m, {p : Ω × (Fin m → ℝ) | 0 < B (p.2 k).toNNReal p.1} := by
    ext p; simp
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_lt measurable_const (measurable_eval_toNNReal hcont hmeas k)

private lemma measurableSet_forall_pos_slice [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (B t)) {m : ℕ} (u : Fin m → ℝ) :
    MeasurableSet {ω : Ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω} := by
  have heq : {ω : Ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω} =
      ⋂ k : Fin m, {ω : Ω | 0 < B (u k).toNNReal ω} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const (hmeas (u k).toNNReal)

private lemma measurable_measureReal_forall_pos_slice [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) (m : ℕ) :
    Measurable (fun u : Fin m → ℝ ↦ P.real {ω : Ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω}) := by
  let S : Set (Ω × (Fin m → ℝ)) := {p | ∀ k : Fin m, 0 < B (p.2 k).toNNReal p.1}
  have hS : MeasurableSet S := measurableSet_forall_pos_prod hcont hmeas m
  have hsm : StronglyMeasurable
      (Function.uncurry fun (ω : Ω) (u : Fin m → ℝ) ↦ S.indicator (fun _ ↦ (1 : ℝ)) (ω, u)) :=
    stronglyMeasurable_const.indicator hS
  have heq : (fun u : Fin m → ℝ ↦ P.real {ω : Ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω}) =
      fun u : Fin m → ℝ ↦ ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) (ω, u) ∂P := by
    ext u
    have hslice : (fun ω : Ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (ω, u)) =
        {ω : Ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h : ∀ k : Fin m, 0 < B (u k).toNNReal ω
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    rw [hslice, integral_indicator_const _ (measurableSet_forall_pos_slice hmeas u),
      smul_eq_mul, mul_one]
  rw [heq]
  exact hsm.integral_prod_left.measurable

/-- **Proposition 3 (product-space form)** (`\label{prop:sampling}`, `main2.tex:95-107`):
For any sample-continuous process $B$ with measurable evaluations on a probability space
$(\Omega, P)$, the $m$-th moment of `unitOccupationTime B` equals the joint product-measure
probability of $\{(\omega, u) : \forall k,\, B_{u_k}(\omega) > 0\}$. -/
theorem prop_sampling_occupation_time_prod [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) (m : ℕ) :
    ∫ ω, (unitOccupationTime B ω) ^ m ∂P =
      (P.prod (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1)).real
        {p : Ω × (Fin m → ℝ) | ∀ k : Fin m, 0 < B (p.2 k).toNNReal p.1} := by
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
  let S : Set (Ω × (Fin m → ℝ)) := {p | ∀ k : Fin m, 0 < B (p.2 k).toNNReal p.1}
  have hS : MeasurableSet S := measurableSet_forall_pos_prod hcont hmeas m
  have hF_int : Integrable (S.indicator fun _ ↦ (1 : ℝ)) (P.prod μU) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hF_eq : ∀ p : Ω × (Fin m → ℝ),
      S.indicator (fun _ ↦ (1 : ℝ)) p = ∏ k : Fin m, posIndicator (B (p.2 k).toNNReal p.1) := by
    intro p
    exact (prod_posIndicator_eq_indicator (fun k ↦ B (p.2 k).toNNReal p.1)).symm
  have hprod : ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂(P.prod μU) = (P.prod μU).real S := by
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]
  rw [← hprod, integral_prod _ hF_int]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  change unitOccupationTime B ω ^ m = ∫ u, S.indicator (fun _ ↦ (1 : ℝ)) (ω, u) ∂μU
  simp_rw [hF_eq, unitOccupationTime_apply]
  exact (integral_prod_posIndicator_pi_uniformMeasure (fun t ↦ B t ω) m).symm

/-- **Proposition 3 (Fubini slice-integral form)** (`\label{prop:sampling}`, `main2.tex:95-107`):
For any sample-continuous process $B$ with measurable evaluations on a probability space
$(\Omega, P)$, the $m$-th moment of `unitOccupationTime B` equals the $(0, 1)^m$-average of the
slice persistence probabilities $u \mapsto P\{B_{u_1} > 0, \dots, B_{u_m} > 0\}$. -/
theorem integral_unitOccupationTime_pow_eq_integral_measureReal [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) (m : ℕ) :
    ∫ ω, (unitOccupationTime B ω) ^ m ∂P =
      ∫ u : Fin m → ℝ, P.real {ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω}
        ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
  let S : Set (Ω × (Fin m → ℝ)) := {p | ∀ k : Fin m, 0 < B (p.2 k).toNNReal p.1}
  have hS : MeasurableSet S := measurableSet_forall_pos_prod hcont hmeas m
  have hF_int : Integrable (S.indicator fun _ ↦ (1 : ℝ)) (P.prod μU) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [prop_sampling_occupation_time_prod hcont hmeas m]
  have hprod : (P.prod μU).real S = ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂(P.prod μU) := by
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]
  rw [hprod, integral_prod_symm _ hF_int]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  change (∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) (ω, u) ∂P) =
    P.real {ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω}
  have hslice : (fun ω : Ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (ω, u)) =
      {ω : Ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : ∀ k : Fin m, 0 < B (u k).toNNReal ω
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  rw [hslice, integral_indicator_const _ (measurableSet_forall_pos_slice hmeas u),
    smul_eq_mul, mul_one]

private lemma ae_forall_mem_Icc_pi_uniformMeasure (m : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1),
      ∀ k : Fin m, u k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro k
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) k
  filter_upwards [QuasiMeasurePreserving.ae hmp.quasiMeasurePreserving
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1))] with u hu
  exact Set.Ioc_subset_Icc_self hu

/-- **Proposition 3: Sampling the occupation time** (`\label{prop:sampling}`, `main2.tex:95-100`):
Let $U_1, \dots, U_m$ be i.i.d. $\mathrm{Uniform}(0, 1)$ random variables independent of the
sample-continuous process $B$ on $[0, 1]$. Then
$$\mathbb{E}\left[\left(\int_0^1 \mathbf{1}_{(0, \infty)}(B_s)\,ds\right)^m\right] =
  \mathbb{P}\{B_{U_1} > 0, \dots, B_{U_m} > 0\}.$$ -/
theorem prop_sampling_occupation_time [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t))
    {m : ℕ} {U : Fin m → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hBU : IndepFun (ProbabilityTheory.unitIntervalRestrict B hcont) (fun ω k ↦ U k ω) P) :
    ∫ ω, (unitOccupationTime B ω) ^ m ∂P =
      P.real {ω | ∀ k : Fin m, 0 < B (U k ω).toNNReal ω} := by
  let X : Ω → C(unitInterval, ℝ) := ProbabilityTheory.unitIntervalRestrict B hcont
  let Y : Ω → (Fin m → ℝ) := fun ω k ↦ U k ω
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
  have hX_meas : Measurable X := ProbabilityTheory.measurable_unitIntervalRestrict hcont hmeas
  have hX_law : HasLaw X (P.map X) P := hasLaw_map hX_meas.aemeasurable
  have hY_law : HasLaw Y μU P := hU_indep.hasLaw_pi hU_law
  have hXY_law : HasLaw (fun ω ↦ (X ω, Y ω)) ((P.map X).prod μU) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX_law hY_law).mp hBU
  have hProd_law : HasLaw (fun p : Ω × (Fin m → ℝ) ↦ (X p.1, p.2))
      ((P.map X).prod μU) (P.prod μU) :=
    (MeasurePreserving.prod ⟨hX_meas, rfl⟩ (MeasurePreserving.id μU)).hasLaw
  let clamp (x : ℝ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one x
  have hclamp_cont : Continuous clamp := continuous_projIcc
  let qPred (q : C(unitInterval, ℝ) × (Fin m → ℝ)) : Prop :=
    ∀ k : Fin m, 0 < q.1 (clamp (q.2 k))
  have hqPred_meas : MeasurableSet {q : C(unitInterval, ℝ) × (Fin m → ℝ) | qPred q} := by
    have heq : {q : C(unitInterval, ℝ) × (Fin m → ℝ) | qPred q} =
        ⋂ k : Fin m, {q : C(unitInterval, ℝ) × (Fin m → ℝ) | 0 < q.1 (clamp (q.2 k))} := by
      ext q; simp [qPred]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const ?_
    exact (continuous_eval.comp (continuous_fst.prodMk
      (hclamp_cont.comp ((continuous_apply k).comp continuous_snd)))).measurable
  have hclamp_eq : ∀ (ω : Ω) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      X ω (clamp x) = B x.toNNReal ω := by
    intro ω x hx
    dsimp only [X]
    rw [ProbabilityTheory.unitIntervalRestrict_apply]
    have hcoe : (clamp x : ℝ) = x := by
      simpa [clamp] using congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)
    refine congrArg (fun t : ℝ≥0 ↦ B t ω) (Subtype.ext ?_)
    change (clamp x : ℝ) = (x.toNNReal : ℝ)
    rw [hcoe, Real.coe_toNNReal x hx.1]
  have hae_P : ∀ᵐ ω ∂P, ∀ k : Fin m, U k ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    have hae_u : ∀ᵐ x ∂(P.map (U k)), x ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [(hU_law k).map_eq]
      exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)
    have hae_k : ∀ᵐ ω ∂P, U k ω ∈ Set.Ioc (0 : ℝ) 1 :=
      (ae_map_iff (hU_law k).aemeasurable measurableSet_Ioc).mp hae_u
    filter_upwards [hae_k] with ω hω using Set.Ioc_subset_Icc_self hω
  have hae_prod : ∀ᵐ p : Ω × (Fin m → ℝ) ∂(P.prod μU),
      ∀ k : Fin m, p.2 k ∈ Set.Icc (0 : ℝ) 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_forall_mem_Icc_pi_uniformMeasure m)
  have hcongr_P : {ω : Ω | ∀ k : Fin m, 0 < B (U k ω).toNNReal ω} =ᵐ[P]
      {ω : Ω | qPred (X ω, Y ω)} := by
    filter_upwards [hae_P] with ω hω
    simp only [qPred, Y]
    refine forall_congr' fun k ↦ ?_
    rw [hclamp_eq ω (hω k)]
  have hcongr_prod : {p : Ω × (Fin m → ℝ) | ∀ k : Fin m, 0 < B (p.2 k).toNNReal p.1}
      =ᵐ[P.prod μU] {p : Ω × (Fin m → ℝ) | qPred (X p.1, p.2)} := by
    filter_upwards [hae_prod] with p hp
    simp only [qPred]
    refine forall_congr' fun k ↦ ?_
    rw [hclamp_eq p.1 (hp k)]
  rw [prop_sampling_occupation_time_prod hcont hmeas m,
    measureReal_congr hcongr_prod,
    hProd_law.measureReal_eq hqPred_meas,
    ← hXY_law.measureReal_eq hqPred_meas,
    ← measureReal_congr hcongr_P]

/-! ### Section 3: First Step — Uniform Order Statistics and Poisson Arrival Times
(`main2.tex:117-122`) -/

/-- The cumulative-sum map $T'_k = \sum_{j \le k} w_j$ on `Fin m → ℝ` (`main2.tex:117-118`). -/
def partialSumFin (m : ℕ) (w : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ k), w j

theorem partialSumFin_def (m : ℕ) (w : Fin m → ℝ) (k : Fin m) :
    partialSumFin m w k = ∑ j ∈ Finset.univ.filter (· ≤ k), w j := by rfl

@[simp]
theorem partialSumFin_apply (m : ℕ) (w : Fin m → ℝ) (k : Fin m) :
    partialSumFin m w k = ∑ j ∈ Finset.univ.filter (· ≤ k), w j := by rfl

@[fun_prop]
theorem measurable_partialSumFin (m : ℕ) : Measurable (partialSumFin m) :=
  measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j

/-- Linearity of `partialSumFin` under scalar multiplication (`main2.tex:117-120`). -/
theorem partialSumFin_smul (m : ℕ) (c : ℝ) (w : Fin m → ℝ) :
    partialSumFin m (c • w) = c • partialSumFin m w := by
  ext k
  simp [partialSumFin, Finset.mul_sum]

/-- Restriction of `partialSumFin (m + 1)` to `k.castSucc` agrees with `partialSumFin m` on
`Fin.init w`. -/
theorem partialSumFin_castSucc (m : ℕ) (w : Fin (m + 1) → ℝ) (k : Fin m) :
    partialSumFin (m + 1) w k.castSucc = partialSumFin m (Fin.init w) k := by
  simp only [partialSumFin]
  have hfilt : Finset.univ.filter (· ≤ k.castSucc) =
      (Finset.univ.filter (· ≤ k)).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
    ext j
    refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · simp [(Fin.castSucc_lt_last k).not_ge]
    · simp [Fin.castSucc_le_castSucc_iff]
  rw [hfilt, Finset.sum_map]
  rfl

/-- Evaluating `partialSumFin (m + 1) w` at `Fin.last m` gives the total sum $\sum_{j=0}^m w_j$. -/
theorem partialSumFin_last (m : ℕ) (w : Fin (m + 1) → ℝ) :
    partialSumFin (m + 1) w (Fin.last m) = ∑ j : Fin (m + 1), w j := by
  simp only [partialSumFin]
  rw [Finset.filter_true_of_mem fun j _ ↦ Fin.le_last j]

/-- Permutation invariance of strict positivity across all order statistics (`main2.tex:117`):
since $\{u_{(1)}, \dots, u_{(m)}\} = \{u_1, \dots, u_m\}$, $\forall k,\, f(u_{(k)}) > 0$ holds if
and only if $\forall k,\, f(u_k) > 0$. -/
theorem forall_pos_comp_orderStatistic_iff {m : ℕ} (f : ℝ → ℝ) (u : Fin m → ℝ) :
    (∀ k : Fin m, 0 < f (TauCeti.orderStatistic k u)) ↔ (∀ k : Fin m, 0 < f (u k)) := by
  simp only [TauCeti.orderStatistic_def]
  exact ⟨fun h k ↦ by simpa using h ((Tuple.sort u).symm k), fun h k ↦ h (Tuple.sort u k)⟩

/-- The slice persistence probability at sorted times $(u_{(1)}, \dots, u_{(m)})$ equals the slice
persistence probability at $(u_1, \dots, u_m)$ (`main2.tex:117-121`). -/
theorem measureReal_forall_pos_orderStatistic_eq [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) {m : ℕ} (u : Fin m → ℝ) :
    P.real {ω | ∀ k : Fin m, 0 < B (TauCeti.orderStatistic k u).toNNReal ω} =
      P.real {ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω} := by
  congr 1
  ext ω
  exact forall_pos_comp_orderStatistic_iff (fun x : ℝ ↦ B x.toNNReal ω) u

/-- Any measurable functional $g : (\mathrm{Fin}\, m \to \mathbb{R}) \to \mathbb{R}$ invariant under
sorting has the same integral under the i.i.d. uniform measure and under the joint law of uniform
order statistics (`main2.tex:117-121`). -/
theorem integral_pi_uniformMeasure_eq_integral_map_orderStatistic {m : ℕ}
    {g : (Fin m → ℝ) → ℝ} (hg : Measurable g)
    (hg_order : ∀ u : Fin m → ℝ, g (fun k ↦ TauCeti.orderStatistic k u) = g u) :
    ∫ u : Fin m → ℝ, g u ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) =
      ∫ u : Fin m → ℝ, g u
        ∂((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
          (fun u k ↦ TauCeti.orderStatistic k u)) := by
  have hord_meas : Measurable (fun (u : Fin m → ℝ) (k : Fin m) ↦ TauCeti.orderStatistic k u) :=
    measurable_pi_iff.mpr fun k ↦ TauCeti.measurable_orderStatistic k
  rw [integral_map hord_meas.aemeasurable hg.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun u ↦ (hg_order u).symm)

private lemma measurePreserving_shear {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SigmaFinite ν] {f : α → ℝ} (hf : Measurable f) :
    MeasurePreserving (fun p : ℝ × α ↦ (p.1 + f p.2, p.2))
      ((volume : Measure ℝ).prod ν) ((volume : Measure ℝ).prod ν) := by
  have hm : Measurable (fun p : ℝ × α ↦ (p.1 + f p.2, p.2)) :=
    (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun x ↦ (x, y)) ⁻¹' ((fun p : ℝ × α ↦ (p.1 + f p.2, p.2)) ⁻¹' s) =
      (fun x ↦ x + f y) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' s) := rfl
  rw [hpre, measure_preimage_add_right]

private lemma measurePreserving_partialSumFin (n : ℕ) :
    MeasurePreserving (partialSumFin n) (volume : Measure (Fin n → ℝ)) volume := by
  induction n with
  | zero =>
      have hid : partialSumFin 0 = id := by funext w k; exact Fin.elim0 k
      rw [hid]; exact MeasurePreserving.id _
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have he : MeasurePreserving e volume ((volume : Measure ℝ).prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have hshear : MeasurePreserving (fun p : ℝ × (Fin n → ℝ) ↦ (p.1 + ∑ j : Fin n, p.2 j, p.2))
          ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
        measurePreserving_shear (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
      have hprod : MeasurePreserving (Prod.map id (partialSumFin n))
          ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
        (MeasurePreserving.id volume).prod ih
      have hcomp : partialSumFin (n + 1) =
          e.symm ∘ Prod.map id (partialSumFin n) ∘
            (fun p : ℝ × (Fin n → ℝ) ↦ (p.1 + ∑ j : Fin n, p.2 j, p.2)) ∘ e := by
        funext w k
        simp only [Function.comp_apply, Prod.map_apply, id_eq, e,
          MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            Fin.insertNth_apply_same, Fin.removeNth_apply, Fin.succAbove_last]
          rw [partialSumFin_last, Fin.sum_univ_castSucc, add_comm]
        · simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          have hsucc : (Fin.last n).succAbove i = i.castSucc := by simp
          have hinit : Fin.init w = (Fin.last n).removeNth w := by
            ext j
            simp [Fin.init]
          rw [← hsucc, Fin.insertNth_apply_succAbove, hsucc, partialSumFin_castSucc, hinit]
      rw [hcomp]
      exact he.symm.comp (hprod.comp (hshear.comp he))

private lemma partialSumFin_preimage_openSimplex (n : ℕ) :
    partialSumFin n ⁻¹' {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1} =
      {w : Fin n → ℝ | (∀ j, 0 < w j) ∧ ∑ j : Fin n, w j < 1} := by
  ext w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo]
  cases n with
  | zero => simp [StrictMono]
  | succ m =>
      have hstep : ∀ k : Fin m,
          partialSumFin (m + 1) w k.succ - partialSumFin (m + 1) w k.castSucc = w k.succ := by
        intro k
        simp only [partialSumFin]
        have hsplit : Finset.univ.filter (· ≤ k.succ) =
            insert k.succ (Finset.univ.filter (· ≤ k.castSucc)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            rcases eq_or_lt_of_le hj with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr (Fin.le_castSucc_iff.mpr hlt)
          · rintro (rfl | hle)
            · exact le_rfl
            · exact hle.trans (Fin.castSucc_lt_succ (i := k)).le
        have hnot : k.succ ∉ Finset.univ.filter (· ≤ k.castSucc) := by
          simp [(Fin.castSucc_lt_succ (i := k)).not_ge]
        rw [hsplit, Finset.sum_insert hnot, add_sub_cancel_right]
      have h0 : partialSumFin (m + 1) w 0 = w 0 := by
        simp only [partialSumFin]
        rw [show Finset.univ.filter (· ≤ (0 : Fin (m + 1))) = {0} by ext j; simp,
          Finset.sum_singleton]
      have hlast := partialSumFin_last m w
      refine ⟨fun ⟨hsm, hIoo⟩ ↦ ⟨fun j ↦ ?_, hlast ▸ (hIoo (Fin.last m)).2⟩,
        fun ⟨hpos, hsum⟩ ↦ ?_⟩
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · exact h0 ▸ (hIoo 0).1
        · linarith [hstep k, hsm (Fin.castSucc_lt_succ (i := k))]
      · have hsm : StrictMono (partialSumFin (m + 1) w) :=
          Fin.strictMono_iff_lt_succ.mpr fun k ↦ by linarith [hstep k, hpos k.succ]
        refine ⟨hsm, fun i ↦ ⟨?_, ?_⟩⟩
        · exact (h0 ▸ hpos 0).trans_le (hsm.monotone (Fin.zero_le i))
        · exact (hsm.monotone (Fin.le_last i)).trans_lt (hlast ▸ hsum)

private lemma expMeasure_one_eq_gammaMeasure_one_one :
    ProbabilityTheory.expMeasure 1 = ProbabilityTheory.gammaMeasure 1 1 := by
  rw [ProbabilityTheory.expMeasure]

private def finToNeLastEquiv (m : ℕ) : Fin m ≃ {i : Fin (m + 1) // i ≠ Fin.last m} where
  toFun j := ⟨j.castSucc, (Fin.castSucc_lt_last j).ne⟩
  invFun i := ⟨i.1.val, Nat.lt_of_le_of_ne (Fin.is_le i.1) (fun h ↦ i.2 (Fin.ext h))⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

private lemma map_partialSumFin_dirichletChartPDF_ones (m : ℕ) :
    (((volume : Measure ({i : Fin (m + 1) // i ≠ Fin.last m} → ℝ)).withDensity
        (TauCeti.Probability.dirichletChartPDF (fun _ ↦ (1 : ℝ)) (Fin.last m))).map
      (MeasurableEquiv.piCongrLeft
        (fun _ : {i : Fin (m + 1) // i ≠ Fin.last m} ↦ ℝ) (finToNeLastEquiv m)).symm).map
        (partialSumFin m) =
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun u k ↦ TauCeti.orderStatistic k u) := by
  let ek := (MeasurableEquiv.piCongrLeft
    (fun _ : {i : Fin (m + 1) // i ≠ Fin.last m} ↦ ℝ) (finToNeLastEquiv m)).symm
  let R : Set (Fin m → ℝ) := {w : Fin m → ℝ | (∀ j, 0 < w j) ∧ ∑ j : Fin m, w j < 1}
  let Δ : Set (Fin m → ℝ) := {y : Fin m → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1}
  have hsm_meas : MeasurableSet {y : Fin m → ℝ | StrictMono y} := by
    rw [show {y : Fin m → ℝ | StrictMono y} =
        ⋂ i : Fin m, ⋂ j : {j : Fin m // i < j}, {y : Fin m → ℝ | y i < y j.1} by
      ext y; simp [StrictMono]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j.1)
  have hΔ_meas : MeasurableSet Δ := by
    rw [show Δ = {y : Fin m → ℝ | StrictMono y} ∩
        ⋂ i : Fin m, (fun y : Fin m → ℝ ↦ y i) ⁻¹' Set.Ioo (0 : ℝ) 1 by ext y; simp [Δ]]
    exact hsm_meas.inter
      (MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i))
  have hR_eq : R = partialSumFin m ⁻¹' Δ := (partialSumFin_preimage_openSimplex m).symm
  have hR_meas : MeasurableSet R := hR_eq ▸ hΔ_meas.preimage (measurable_partialSumFin m)
  have hpdf_eq : TauCeti.Probability.dirichletChartPDF (fun _ : Fin (m + 1) ↦ (1 : ℝ))
      (Fin.last m) =
      (TauCeti.Probability.dirichletChartRegion (Fin.last m)).indicator
        (fun _ ↦ (m.factorial : ℝ≥0∞)) := by
    ext z
    by_cases hz : z ∈ TauCeti.Probability.dirichletChartRegion (Fin.last m)
    · rw [Set.indicator_of_mem hz, TauCeti.Probability.dirichletChartPDF_of_mem _ hz]
      simp [Real.Gamma_nat_eq_factorial, ENNReal.ofReal_natCast]
    · rw [Set.indicator_of_notMem hz, TauCeti.Probability.dirichletChartPDF_of_notMem _ hz]
  have hek_apply : ∀ (z : {i : Fin (m + 1) // i ≠ Fin.last m} → ℝ) (j : Fin m),
      ek z j = z (finToNeLastEquiv m j) := fun _ _ ↦ rfl
  have hreg_pre : ek ⁻¹' R = TauCeti.Probability.dirichletChartRegion (Fin.last m) := by
    ext z
    simp only [Set.mem_preimage, R, Set.mem_ofPred_eq,
      TauCeti.Probability.mem_dirichletChartRegion_iff, hek_apply]
    rw [Equiv.sum_comp (finToNeLastEquiv m) z]
    exact and_congr_left'
      ⟨fun h i ↦ by simpa using h ((finToNeLastEquiv m).symm i), fun h j ↦ h (finToNeLastEquiv m j)⟩
  have hek_vol : MeasurePreserving ek
      (volume : Measure ({i : Fin (m + 1) // i ≠ Fin.last m} → ℝ))
      (volume : Measure (Fin m → ℝ)) :=
    (measurePreserving_piCongrLeft
      (fun _ : {i : Fin (m + 1) // i ≠ Fin.last m} ↦ (volume : Measure ℝ))
      (finToNeLastEquiv m)).symm
  have hmap1 : ((volume : Measure ({i : Fin (m + 1) // i ≠ Fin.last m} → ℝ)).restrict
      (ek ⁻¹' R)).map ek = (volume : Measure (Fin m → ℝ)).restrict R := by
    rw [← Measure.restrict_map ek.measurable hR_meas, hek_vol.map_eq]
  have hmap2 : ((volume : Measure (Fin m → ℝ)).restrict (partialSumFin m ⁻¹' Δ)).map
      (partialSumFin m) = (volume : Measure (Fin m → ℝ)).restrict Δ := by
    rw [← Measure.restrict_map (measurable_partialSumFin m) hΔ_meas,
      (measurePreserving_partialSumFin m).map_eq]
  rw [hpdf_eq,
    withDensity_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion (Fin.last m)),
    withDensity_const, Measure.map_smul (m.factorial : ℝ≥0∞) ek.measurable.aemeasurable,
    ← hreg_pre, hmap1,
    Measure.map_smul (m.factorial : ℝ≥0∞) (measurable_partialSumFin m).aemeasurable,
    hR_eq, hmap2, TauCeti.Probability.map_orderStatistics_pi_uniformMeasure m,
    withDensity_indicator hΔ_meas, withDensity_const]

/-- **Pyke's representation of uniform order statistics (joint law with $T'_{m+1}$)**
(`main2.tex:117-118`, Pyke 1965 §4.1–4.3):
Under the i.i.d. $\mathrm{Exp}(1)$ law on `Fin (m + 1) → ℝ`, the total arrival time
$T'_{m+1} = \sum_{j=0}^m E'_j$ and the normalized arrival times
$(T'_1 / T'_{m+1}, \dots, T'_m / T'_{m+1})$ are independent, with $T'_{m+1} \sim
\mathrm{Gamma}(m + 1, 1)$ and $(T'_1 / T'_{m+1}, \dots, T'_m / T'_{m+1})$ distributed as the order
statistics $(U_{(1)}, \dots, U_{(m)})$ of $m$ i.i.d. $\mathrm{Uniform}(0, 1)$ random variables. -/
theorem map_last_prod_normalizedPartialSum_pi_expMeasure (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) ↦ ProbabilityTheory.expMeasure 1).map
        (fun e : Fin (m + 1) → ℝ ↦
          (partialSumFin (m + 1) e (Fin.last m),
            fun k : Fin m ↦
              partialSumFin (m + 1) e k.castSucc / partialSumFin (m + 1) e (Fin.last m))) =
      (ProbabilityTheory.gammaMeasure ((m : ℝ) + 1) 1).prod
        ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
          (fun u k ↦ TauCeti.orderStatistic k u)) := by
  let ek := (MeasurableEquiv.piCongrLeft
    (fun _ : {i : Fin (m + 1) // i ≠ Fin.last m} ↦ ℝ) (finToNeLastEquiv m)).symm
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have hmp1 : MeasurePreserving eSplit
      (Measure.pi fun _ : Fin (m + 1) ↦ ProbabilityTheory.gammaMeasure 1 1)
      ((ProbabilityTheory.gammaMeasure 1 1).prod
        (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gammaMeasure 1 1)) :=
    measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ ProbabilityTheory.gammaMeasure 1 1) (Fin.last m)
  have hmp2 : MeasurePreserving (Prod.map id ek.symm)
      ((ProbabilityTheory.gammaMeasure 1 1).prod
        (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gammaMeasure 1 1))
      ((ProbabilityTheory.gammaMeasure 1 1).prod
        (Measure.pi fun _ : {i : Fin (m + 1) // i ≠ Fin.last m} ↦
          ProbabilityTheory.gammaMeasure 1 1)) :=
    (MeasurePreserving.id _).prod
      (measurePreserving_piCongrLeft
        (fun _ : {i : Fin (m + 1) // i ≠ Fin.last m} ↦ ProbabilityTheory.gammaMeasure 1 1)
        (finToNeLastEquiv m))
  have hdir := TauCeti.Probability.map_dirichletChartCoords_prod_gammaMeasure
    (a := fun _ : Fin (m + 1) ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (Fin.last m)
  have hsum_ones : (∑ _ : Fin (m + 1), (1 : ℝ)) = (m : ℝ) + 1 := by simp
  rw [hsum_ones] at hdir
  let f1 : ℝ × ({i : Fin (m + 1) // i ≠ Fin.last m} → ℝ) → ℝ × (Fin m → ℝ) :=
    Prod.map id (partialSumFin m ∘ ek)
  let f2 := TauCeti.Probability.dirichletChartCoords (Fin.last m)
  let f3 : (Fin (m + 1) → ℝ) → ℝ × ({i : Fin (m + 1) // i ≠ Fin.last m} → ℝ) :=
    Prod.map id ek.symm ∘ eSplit
  have hΦ_eq : (fun e : Fin (m + 1) → ℝ ↦
      (partialSumFin (m + 1) e (Fin.last m),
        fun k : Fin m ↦
          partialSumFin (m + 1) e k.castSucc / partialSumFin (m + 1) e (Fin.last m))) =
      (f1 ∘ f2) ∘ f3 := by
    ext e : 1
    have hek_apply : ∀ (z : {i : Fin (m + 1) // i ≠ Fin.last m} → ℝ) (j : Fin m),
        ek z j = z (finToNeLastEquiv m j) := fun _ _ ↦ rfl
    have hek_symm_to : ∀ j : Fin m,
        ek.symm (Fin.removeNth (Fin.last m) e) (finToNeLastEquiv m j) = e j.castSucc := by
      intro j
      have h := congrFun (ek.apply_symm_apply (Fin.removeNth (Fin.last m) e)) j
      simpa [hek_apply, Fin.removeNth_apply, Fin.succAbove_last] using h
    have hek_symm : ∀ i : {i : Fin (m + 1) // i ≠ Fin.last m},
        ek.symm (Fin.removeNth (Fin.last m) e) i = e i.1 := by
      intro i
      have hi : finToNeLastEquiv m ((finToNeLastEquiv m).symm i) = i :=
        (finToNeLastEquiv m).apply_symm_apply i
      conv_lhs => rw [← hi, hek_symm_to]
      rfl
    have htot : e (Fin.last m) +
        (∑ i : {i : Fin (m + 1) // i ≠ Fin.last m}, ek.symm (Fin.removeNth (Fin.last m) e) i) =
        partialSumFin (m + 1) e (Fin.last m) := by
      simp_rw [hek_symm]
      rw [← Fintype.sum_eq_add_sum_subtype_ne e (Fin.last m), partialSumFin_last]
    refine Prod.ext ?_ ?_
    · change partialSumFin (m + 1) e (Fin.last m) =
        (TauCeti.Probability.dirichletChartCoords (Fin.last m)
          (e (Fin.last m), ek.symm (Fin.removeNth (Fin.last m) e))).1
      rw [TauCeti.Probability.dirichletChartCoords_fst, htot]
    · ext k
      change partialSumFin (m + 1) e k.castSucc / partialSumFin (m + 1) e (Fin.last m) =
        partialSumFin m (ek (TauCeti.Probability.dirichletChartCoords (Fin.last m)
          (e (Fin.last m), ek.symm (Fin.removeNth (Fin.last m) e))).2) k
      have hcoord : ek (TauCeti.Probability.dirichletChartCoords (Fin.last m)
          (e (Fin.last m), ek.symm (Fin.removeNth (Fin.last m) e))).2 =
          (partialSumFin (m + 1) e (Fin.last m))⁻¹ • Fin.init e := by
        ext j
        rw [hek_apply, TauCeti.Probability.dirichletChartCoords_snd_apply, htot]
        dsimp only
        rw [hek_symm_to, Pi.smul_apply, smul_eq_mul, Fin.init, div_eq_inv_mul]
      rw [hcoord, partialSumFin_smul, Pi.smul_apply, smul_eq_mul,
        ← partialSumFin_castSucc, div_eq_inv_mul]
  simp_rw [expMeasure_one_eq_gammaMeasure_one_one, hΦ_eq]
  have hm1 : Measurable f1 :=
    measurable_id.prodMap ((measurable_partialSumFin m).comp ek.measurable)
  have hm2 : Measurable f2 :=
    TauCeti.Probability.measurable_dirichletChartCoords (Fin.last m)
  have hm3 : Measurable f3 :=
    (measurable_id.prodMap ek.symm.measurable).comp eSplit.measurable
  rw [← Measure.map_map (hm1.comp hm2) hm3, (hmp2.comp hmp1).map_eq,
    ← Measure.map_map hm1 hm2, hdir]
  change ((ProbabilityTheory.gammaMeasure ((m : ℝ) + 1) 1).prod
      ((volume : Measure ({i : Fin (m + 1) // i ≠ Fin.last m} → ℝ)).withDensity
        (TauCeti.Probability.dirichletChartPDF (fun _ ↦ 1) (Fin.last m)))).map
      (Prod.map id (partialSumFin m ∘ ek)) = _
  rw [← Measure.map_prod_map _ _ measurable_id ((measurable_partialSumFin m).comp ek.measurable),
    Measure.map_id, ← Measure.map_map (measurable_partialSumFin m) ek.measurable,
    map_partialSumFin_dirichletChartPDF_ones m]

/-- **Pyke's representation of uniform order statistics (order statistics first)**
(`main2.tex:117-118`, Pyke 1965 §4.1–4.3):
Under the i.i.d. $\mathrm{Exp}(1)$ law on `Fin (m + 1) → ℝ`, the joint law of
$((T'_1 / T'_{m+1}, \dots, T'_m / T'_{m+1}), T'_{m+1})$ is the product of the joint law of uniform
order statistics $(U_{(1)}, \dots, U_{(m)})$ and $\mathrm{Gamma}(m + 1, 1)$. -/
theorem map_normalizedPartialSum_prod_last_pi_expMeasure (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) ↦ ProbabilityTheory.expMeasure 1).map
        (fun e : Fin (m + 1) → ℝ ↦
          (fun k : Fin m ↦
              partialSumFin (m + 1) e k.castSucc / partialSumFin (m + 1) e (Fin.last m),
            partialSumFin (m + 1) e (Fin.last m))) =
      ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
          (fun u k ↦ TauCeti.orderStatistic k u)).prod
        (ProbabilityTheory.gammaMeasure ((m : ℝ) + 1) 1) := by
  have hmeas : Measurable (fun e : Fin (m + 1) → ℝ ↦
      (partialSumFin (m + 1) e (Fin.last m),
        fun k : Fin m ↦
          partialSumFin (m + 1) e k.castSucc / partialSumFin (m + 1) e (Fin.last m))) :=
    ((measurable_pi_apply (Fin.last m)).comp (measurable_partialSumFin (m + 1))).prodMk
      (measurable_pi_iff.mpr fun k ↦
        ((measurable_pi_apply k.castSucc).comp (measurable_partialSumFin (m + 1))).div
          ((measurable_pi_apply (Fin.last m)).comp (measurable_partialSumFin (m + 1))))
  have hcomp : (fun e : Fin (m + 1) → ℝ ↦
      (fun k : Fin m ↦
          partialSumFin (m + 1) e k.castSucc / partialSumFin (m + 1) e (Fin.last m),
        partialSumFin (m + 1) e (Fin.last m))) =
      Prod.swap ∘ (fun e : Fin (m + 1) → ℝ ↦
        (partialSumFin (m + 1) e (Fin.last m),
          fun k : Fin m ↦
            partialSumFin (m + 1) e k.castSucc / partialSumFin (m + 1) e (Fin.last m))) := rfl
  rw [hcomp, ← Measure.map_map measurable_swap hmeas,
    map_last_prod_normalizedPartialSum_pi_expMeasure m, Measure.prod_swap]

/-- **Pyke's scaling reconstruction of Poisson arrival times** (`main2.tex:117-120`):
Multiplying the independent pair $(T'_{m+1}, (U_{(1)}, \dots, U_{(m)})) \sim
\mathrm{Gamma}(m + 1, 1) \otimes \mathcal{L}(U_{(1)}, \dots, U_{(m)})$ via
$(s, u) \mapsto s \cdot u$ recovers the joint law of the first $m$ unit-rate Poisson arrival times
$(T'_1, \dots, T'_m) = \mathrm{partialSumFin}\, m\, (E'_1, \dots, E'_m)$. -/
theorem map_smul_gammaMeasure_prod_orderStatistics (m : ℕ) :
    ((ProbabilityTheory.gammaMeasure ((m : ℝ) + 1) 1).prod
        ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
          (fun u k ↦ TauCeti.orderStatistic k u))).map
      (fun p : ℝ × (Fin m → ℝ) ↦ p.1 • p.2) =
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1).map (partialSumFin m) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hmeas_Ψ : Measurable (fun e : Fin (m + 1) → ℝ ↦
      (partialSumFin (m + 1) e (Fin.last m),
        fun k : Fin m ↦
          partialSumFin (m + 1) e k.castSucc / partialSumFin (m + 1) e (Fin.last m))) :=
    ((measurable_pi_apply (Fin.last m)).comp (measurable_partialSumFin (m + 1))).prodMk
      (measurable_pi_iff.mpr fun k ↦
        ((measurable_pi_apply k.castSucc).comp (measurable_partialSumFin (m + 1))).div
          ((measurable_pi_apply (Fin.last m)).comp (measurable_partialSumFin (m + 1))))
  have hmeas_smul : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ p.1 • p.2) :=
    measurable_pi_iff.mpr fun k ↦
      measurable_fst.mul ((measurable_pi_apply k).comp measurable_snd)
  rw [← map_last_prod_normalizedPartialSum_pi_expMeasure m,
    Measure.map_map hmeas_smul hmeas_Ψ]
  have hae_pos : ∀ᵐ e ∂(Measure.pi fun _ : Fin (m + 1) ↦ ProbabilityTheory.expMeasure 1),
      ∀ i : Fin (m + 1), 0 < e i := by
    rw [ae_all_iff]
    intro i
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin (m + 1) ↦ ProbabilityTheory.expMeasure 1) i
    exact QuasiMeasurePreserving.ae hmp.quasiMeasurePreserving
      (TauCeti.Probability.ae_pos_expMeasure 1)
  have hae_eq : (fun p : ℝ × (Fin m → ℝ) ↦ p.1 • p.2) ∘
      (fun e : Fin (m + 1) → ℝ ↦
        (partialSumFin (m + 1) e (Fin.last m),
          fun k : Fin m ↦
            partialSumFin (m + 1) e k.castSucc / partialSumFin (m + 1) e (Fin.last m)))
      =ᵐ[Measure.pi fun _ : Fin (m + 1) ↦ ProbabilityTheory.expMeasure 1]
      (partialSumFin m ∘ Fin.init) := by
    filter_upwards [hae_pos] with e he
    ext k
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    have htot_pos : 0 < partialSumFin (m + 1) e (Fin.last m) := by
      rw [partialSumFin_last]
      exact Finset.sum_pos (fun i _ ↦ he i) Finset.univ_nonempty
    rw [mul_div_cancel₀ _ htot_pos.ne', partialSumFin_castSucc]
  have hinit_meas : Measurable (Fin.init : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.castSucc
  have hinit_map : (Measure.pi fun _ : Fin (m + 1) ↦ ProbabilityTheory.expMeasure 1).map Fin.init =
      Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1 := by
    let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ ProbabilityTheory.expMeasure 1) (Fin.last m)
    have hcomp : (Fin.init : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) = Prod.snd ∘ eSplit := by
      ext e k
      simp [eSplit, Fin.init]
    rw [hcomp, ← Measure.map_map measurable_snd eSplit.measurable, hmp.map_eq, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [Measure.map_congr hae_eq, ← Measure.map_map (measurable_partialSumFin m) hinit_meas,
    hinit_map]

/-- **Brownian scaling persistence identity** (`main2.tex:118-121`):
For any pre-Brownian motion $B$, any scaling factor $s > 0$, and any tuple of times
$u : \mathrm{Fin}\, m \to \mathbb{R}$,
$$P\{B_{u_1} > 0, \dots, B_{u_m} > 0\} = P\{B_{s u_1} > 0, \dots, B_{s u_m} > 0\}.$$ -/
theorem measureReal_forall_pos_eq_rescaled [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {s : ℝ} (hs : 0 < s)
    {m : ℕ} (u : Fin m → ℝ) :
    P.real {ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω} =
      P.real {ω | ∀ k : Fin m, 0 < B (s * u k).toNNReal ω} := by
  let sNN : ℝ≥0 := ⟨s, hs.le⟩
  have hsNN : sNN ≠ 0 := by
    intro h
    exact hs.ne' (congrArg NNReal.toReal h)
  have hB_res : IsPreBrownianReal (rescaledProcess B sNN) P :=
    isPreBrownianReal_rescaledProcess hB hsNN
  let I : Finset ℝ≥0 := Finset.univ.image (fun k : Fin m ↦ (u k).toNNReal)
  let proj : (I → ℝ) → (Fin m → ℝ) :=
    fun f k ↦ f ⟨(u k).toNNReal, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  have hproj : Measurable proj :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
  have hlaw1 := (hasLaw_map hproj.aemeasurable).fun_comp (hB.hasLaw I)
  have hlaw2 := (hasLaw_map hproj.aemeasurable).fun_comp (hB_res.hasLaw I)
  have hpos_meas : MeasurableSet {x : Fin m → ℝ | ∀ k : Fin m, 0 < x k} := by
    have heq : {x : Fin m → ℝ | ∀ k : Fin m, 0 < x k} =
        ⋂ k : Fin m, {x : Fin m → ℝ | 0 < x k} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const (measurable_pi_apply k)
  have h1 := hlaw1.measureReal_eq hpos_meas
  have h2 := hlaw2.measureReal_eq hpos_meas
  simp only [proj, Finset.restrict] at h1 h2
  have hset_eq : {ω : Ω | ∀ k : Fin m, 0 < rescaledProcess B sNN (u k).toNNReal ω} =
      {ω : Ω | ∀ k : Fin m, 0 < B (s * u k).toNNReal ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, rescaledProcess_apply]
    refine forall_congr' fun k ↦ ?_
    have hc : 0 < (√(sNN : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hs)
    have hmul : sNN * (u k).toNNReal = (s * u k).toNNReal := by
      rw [Real.toNNReal_mul hs.le, Real.toNNReal_of_nonneg hs.le]
      rfl
    rw [mul_pos_iff_of_pos_left hc, hmul]
  rw [h1, ← h2, hset_eq]

/-- **First Step persistence equality (integral form)** (`main2.tex:117-121`):
For any pre-Brownian motion $B$ with continuous sample paths and measurable evaluations, the
$(0, 1)^m$-averaged persistence probability at uniform sampling times equals the
$\mathrm{Exp}(1)^m$-averaged persistence probability at unit-rate Poisson arrival times
$T'_k = \mathrm{partialSumFin}\, m\, e\, k$. -/
theorem integral_persistence_uniform_eq_poisson_arrivals [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) (m : ℕ) :
    ∫ u : Fin m → ℝ, P.real {ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω}
        ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) =
      ∫ e : Fin m → ℝ, P.real {ω | ∀ k : Fin m, 0 < B (partialSumFin m e k).toNNReal ω}
        ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1) := by
  let g : (Fin m → ℝ) → ℝ := fun u ↦ P.real {ω | ∀ k : Fin m, 0 < B (u k).toNNReal ω}
  let μOrd : Measure (Fin m → ℝ) :=
    (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
      (fun u k ↦ TauCeti.orderStatistic k u)
  let μΓ : Measure ℝ := ProbabilityTheory.gammaMeasure ((m : ℝ) + 1) 1
  have hord_meas : Measurable (fun (u : Fin m → ℝ) (k : Fin m) ↦ TauCeti.orderStatistic k u) :=
    measurable_pi_iff.mpr fun k ↦ TauCeti.measurable_orderStatistic k
  have _ : IsProbabilityMeasure μOrd :=
    (Measure.isProbabilityMeasure_map_iff hord_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μΓ :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  have hg_meas : Measurable g := measurable_measureReal_forall_pos_slice hcont hmeas m
  have hsmul_meas : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ p.1 • p.2) :=
    measurable_pi_iff.mpr fun k ↦
      measurable_fst.mul ((measurable_pi_apply k).comp measurable_snd)
  have hg_smul_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ g (p.1 • p.2)) (μΓ.prod μOrd) := by
    refine Integrable.of_bound (hg_meas.comp hsmul_meas).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  calc
    ∫ u : Fin m → ℝ, g u ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1)
      = ∫ u : Fin m → ℝ, g u ∂μOrd :=
        integral_pi_uniformMeasure_eq_integral_map_orderStatistic hg_meas
          (fun u ↦ measureReal_forall_pos_orderStatistic_eq P B u)
    _ = ∫ _ : ℝ, (∫ u : Fin m → ℝ, g u ∂μOrd) ∂μΓ := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    _ = ∫ s : ℝ, (∫ u : Fin m → ℝ, g (s • u) ∂μOrd) ∂μΓ := by
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ((m : ℝ) + 1) 1] with s hs
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        exact measureReal_forall_pos_eq_rescaled hB hs u
    _ = ∫ p : ℝ × (Fin m → ℝ), g (p.1 • p.2) ∂(μΓ.prod μOrd) :=
        (integral_prod _ hg_smul_int).symm
    _ = ∫ y : Fin m → ℝ, g y ∂((μΓ.prod μOrd).map (fun p : ℝ × (Fin m → ℝ) ↦ p.1 • p.2)) :=
        (integral_map hsmul_meas.aemeasurable hg_meas.aestronglyMeasurable).symm
    _ = ∫ y : Fin m → ℝ, g y
          ∂((Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1).map (partialSumFin m)) := by
        rw [map_smul_gammaMeasure_prod_orderStatistics m]
    _ = ∫ e : Fin m → ℝ, g (partialSumFin m e)
          ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1) :=
        integral_map (measurable_partialSumFin m).aemeasurable hg_meas.aestronglyMeasurable

/-- **First Step main identity** (`main2.tex:98, 121`):
For any pre-Brownian motion $B$ with continuous sample paths and measurable evaluations on a
probability space $(\Omega, P)$, the $m$-th moment of `unitOccupationTime B` equals the
persistence probability of $B$ at the first $m$ arrival times $T'_k = \sum_{j \le k} E'_j$ of an
independent unit-rate Poisson process:
$$\mathbb{E}\left[\left(\int_0^1 \mathbf{1}_{(0, \infty)}(B_s)\,ds\right)^m\right] =
  \int_{(0, \infty)^m} P\{B_{T'_1(e)} > 0, \dots, B_{T'_m(e)} > 0\}\,
  d\mathrm{Exp}(1)^{\otimes m}(e).$$ -/
theorem first_step_persistence_eq_poisson_arrivals [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) (m : ℕ) :
    ∫ ω, (unitOccupationTime B ω) ^ m ∂P =
      ∫ e : Fin m → ℝ, P.real {ω | ∀ k : Fin m, 0 < B (partialSumFin m e k).toNNReal ω}
        ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1) := by
  rw [integral_unitOccupationTime_pow_eq_integral_measureReal hcont hmeas m,
    integral_persistence_uniform_eq_poisson_arrivals hB hcont hmeas m]

private def pathToUnitSegments (B : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (ω : Ω) (n : ℕ) : C(unitInterval, ℝ) :=
  ProbabilityTheory.unitIntervalRestrict (fun t ω' ↦ B ((n : ℝ≥0) + t) ω')
    (fun ω' ↦ (hcont ω').comp (continuous_const.add continuous_id)) ω

private lemma measurable_pathToUnitSegments [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) :
    Measurable (pathToUnitSegments B hcont) :=
  measurable_pi_iff.mpr fun n ↦
    ProbabilityTheory.measurable_unitIntervalRestrict _ (fun t ↦ hmeas ((n : ℝ≥0) + t))

private lemma measurable_eval_comap_process {B : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) :
    @Measurable Ω ℝ (MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ B s ω) inferInstance)
      inferInstance (B t) :=
  @Measurable.comp Ω (ℝ≥0 → ℝ) ℝ
    (MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ B s ω) inferInstance)
    inferInstance inferInstance
    (fun f : ℝ≥0 → ℝ ↦ f t) (fun ω (s : ℝ≥0) ↦ B s ω)
    (measurable_pi_apply t) (Measurable.of_comap_le le_rfl)

private lemma comap_pathToUnitSegments_le {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) :
    MeasurableSpace.comap (pathToUnitSegments B hcont) inferInstance ≤
      MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B t ω) inferInstance :=
  (@measurable_pathToUnitSegments Ω
    (MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ B s ω) inferInstance) B hcont
    measurable_eval_comap_process).comap_le

private def evalUnitSegments (q : (ℕ → C(unitInterval, ℝ)) × ℝ) : ℝ :=
  q.1 ⌊max q.2 0⌋₊ (Set.projIcc (0 : ℝ) 1 zero_le_one (max q.2 0 - (⌊max q.2 0⌋₊ : ℝ)))

private lemma measurable_evalUnitSegments : Measurable evalUnitSegments := by
  let φ : ((ℕ → C(unitInterval, ℝ)) × unitInterval) × ℕ → ℝ :=
    fun r ↦ r.1.1 r.2 r.1.2
  have hφ : Measurable φ :=
    measurable_from_prod_countable_left fun n : ℕ ↦
      (continuous_eval.comp
        (((continuous_apply n).comp continuous_fst).prodMk continuous_snd)).measurable
  have hψ : Measurable (fun q : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
      ((q.1, Set.projIcc (0 : ℝ) 1 zero_le_one (max q.2 0 - (⌊max q.2 0⌋₊ : ℝ))),
        ⌊max q.2 0⌋₊)) := by
    have hmax : Measurable (fun q : (ℕ → C(unitInterval, ℝ)) × ℝ ↦ max q.2 0) :=
      measurable_snd.max measurable_const
    have hfl : Measurable (fun q : (ℕ → C(unitInterval, ℝ)) × ℝ ↦ ⌊max q.2 0⌋₊) :=
      Measurable.nat_floor hmax
    have hfrac : Measurable (fun q : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
        Set.projIcc (0 : ℝ) 1 zero_le_one (max q.2 0 - (⌊max q.2 0⌋₊ : ℝ))) :=
      continuous_projIcc.measurable.comp (hmax.sub (measurable_from_nat.comp hfl))
    exact (measurable_fst.prodMk hfrac).prodMk hfl
  exact hφ.comp hψ

private lemma evalUnitSegments_pathToUnitSegments {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (ω : Ω) (x : ℝ) :
    evalUnitSegments (pathToUnitSegments B hcont ω, x) = B x.toNNReal ω := by
  dsimp only [evalUnitSegments, pathToUnitSegments]
  rw [ProbabilityTheory.unitIntervalRestrict_apply]
  have hmx : 0 ≤ max x 0 := le_max_right x 0
  have hsub_mem : max x 0 - (⌊max x 0⌋₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hmx),
      sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (max x 0)).le⟩
  have hcoe : (Set.projIcc (0 : ℝ) 1 zero_le_one (max x 0 - (⌊max x 0⌋₊ : ℝ)) : ℝ) =
      max x 0 - (⌊max x 0⌋₊ : ℝ) :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hsub_mem)
  congr 2
  ext
  change (⌊max x 0⌋₊ : ℝ) +
      (Set.projIcc (0 : ℝ) 1 zero_le_one (max x 0 - (⌊max x 0⌋₊ : ℝ)) : ℝ) =
    (x.toNNReal : ℝ)
  rw [hcoe, add_sub_cancel, Real.coe_toNNReal']

/-- For an i.i.d. $\mathrm{Exp}(1)$ sequence $E'$ independent of a sample-continuous process $B$,
the persistence probability at the random arrival times $T'_k(\omega) = \sum_{j \le k} E'_j(\omega)$
equals the $\mathrm{Exp}(1)^m$-integral of the slice persistence probabilities (`main2.tex:121`). -/
theorem measureReal_forall_pos_poisson_arrivals_eq_integral [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t))
    {m : ℕ} {E' : Fin m → Ω → ℝ} (hE_indep : iIndepFun E' P)
    (hE_law : ∀ k, HasLaw (E' k) (ProbabilityTheory.expMeasure 1) P)
    (hBE : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ E' k ω) P) :
    P.real {ω | ∀ k : Fin m, 0 < B (partialSumFin m (fun j ↦ E' j ω) k).toNNReal ω} =
      ∫ e : Fin m → ℝ, P.real {ω | ∀ k : Fin m, 0 < B (partialSumFin m e k).toNNReal ω}
        ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let X : Ω → (ℕ → C(unitInterval, ℝ)) := pathToUnitSegments B hcont
  let Y : Ω → (Fin m → ℝ) := fun ω k ↦ E' k ω
  let μE : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1
  have hX_meas : Measurable X := measurable_pathToUnitSegments hcont hmeas
  have hX_law : HasLaw X (P.map X) P := hasLaw_map hX_meas.aemeasurable
  have hY_law : HasLaw Y μE P := hE_indep.hasLaw_pi hE_law
  have hXY_indep : IndepFun X Y P :=
    fun t1 t2 ht1 ht2 ↦ hBE t1 t2 (comap_pathToUnitSegments_le hcont t1 ht1) ht2
  have hXY_law : HasLaw (fun ω ↦ (X ω, Y ω)) ((P.map X).prod μE) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX_law hY_law).mp hXY_indep
  have hProd_law : HasLaw (fun p : Ω × (Fin m → ℝ) ↦ (X p.1, p.2))
      ((P.map X).prod μE) (P.prod μE) :=
    (MeasurePreserving.prod ⟨hX_meas, rfl⟩ (MeasurePreserving.id μE)).hasLaw
  let qPred (q : (ℕ → C(unitInterval, ℝ)) × (Fin m → ℝ)) : Prop :=
    ∀ k : Fin m, 0 < evalUnitSegments (q.1, partialSumFin m q.2 k)
  have hqPred_meas : MeasurableSet {q | qPred q} := by
    have heq : {q : (ℕ → C(unitInterval, ℝ)) × (Fin m → ℝ) | qPred q} =
        ⋂ k : Fin m, {q | 0 < evalUnitSegments (q.1, partialSumFin m q.2 k)} := by
      ext q; simp [qPred]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const ?_
    exact measurable_evalUnitSegments.comp
      (measurable_fst.prodMk
        (((measurable_pi_apply k).comp (measurable_partialSumFin m)).comp measurable_snd))
  have hP_eq : P.real {ω | ∀ k : Fin m,
        0 < B (partialSumFin m (fun j ↦ E' j ω) k).toNNReal ω} =
      ((P.map X).prod μE).real {q | qPred q} := by
    have hset : {ω : Ω | ∀ k : Fin m,
        0 < B (partialSumFin m (fun j ↦ E' j ω) k).toNNReal ω} =
        {ω : Ω | qPred (X ω, Y ω)} := by
      ext ω
      simp only [qPred, X, Y, evalUnitSegments_pathToUnitSegments]
    rw [hset, hXY_law.measureReal_eq hqPred_meas]
  have hProd_eq : ((P.map X).prod μE).real {q | qPred q} =
      (P.prod μE).real {p : Ω × (Fin m → ℝ) |
        ∀ k : Fin m, 0 < B (partialSumFin m p.2 k).toNNReal p.1} := by
    rw [← hProd_law.measureReal_eq hqPred_meas]
    congr 1
    ext p
    simp only [qPred, X, evalUnitSegments_pathToUnitSegments]
  let S : Set (Ω × (Fin m → ℝ)) :=
    {p | ∀ k : Fin m, 0 < B (partialSumFin m p.2 k).toNNReal p.1}
  have hS_meas : MeasurableSet S := by
    have hpre : S = (Prod.map id (partialSumFin m)) ⁻¹'
        {p : Ω × (Fin m → ℝ) | ∀ k : Fin m, 0 < B (p.2 k).toNNReal p.1} := rfl
    rw [hpre]
    exact (measurableSet_forall_pos_prod hcont hmeas m).preimage
      (measurable_id.prodMap (measurable_partialSumFin m))
  have hF_int : Integrable (S.indicator fun _ ↦ (1 : ℝ)) (P.prod μE) :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  rw [hP_eq, hProd_eq]
  change (P.prod μE).real S = _
  have hprod : (P.prod μE).real S = ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂(P.prod μE) := by
    rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
  rw [hprod, integral_prod_symm _ hF_int]
  refine integral_congr_ae (ae_of_all _ fun e ↦ ?_)
  change (∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) (ω, e) ∂P) =
    P.real {ω | ∀ k : Fin m, 0 < B (partialSumFin m e k).toNNReal ω}
  have hslice : (fun ω : Ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (ω, e)) =
      {ω : Ω | ∀ k : Fin m, 0 < B (partialSumFin m e k).toNNReal ω}.indicator
        (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : ∀ k : Fin m, 0 < B (partialSumFin m e k).toNNReal ω
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  rw [hslice,
    integral_indicator_const _ (measurableSet_forall_pos_slice hmeas (partialSumFin m e)),
    smul_eq_mul, mul_one]

/-- **First Step persistence equality (random-variable form)** (`main2.tex:121`):
For any pre-Brownian motion $B$ with continuous sample paths and measurable evaluations, any i.i.d.
$\mathrm{Uniform}(0, 1)$ sequence $U$ independent of $B$ on $[0, 1]$, and any i.i.d.
$\mathrm{Exp}(1)$ sequence $E'$ independent of $B$ with arrival times
$T'_k(\omega) = \sum_{j \le k} E'_j(\omega)$,
$$\mathbb{P}\{B_{U_1} > 0, \dots, B_{U_m} > 0\} =
  \mathbb{P}\{B_{T'_1} > 0, \dots, B_{T'_m} > 0\}.$$ -/
theorem first_step_persistence_rv_eq_poisson_arrivals [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t))
    {m : ℕ} {U E' : Fin m → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hBU : IndepFun (ProbabilityTheory.unitIntervalRestrict B hcont) (fun ω k ↦ U k ω) P)
    (hE_indep : iIndepFun E' P)
    (hE_law : ∀ k, HasLaw (E' k) (ProbabilityTheory.expMeasure 1) P)
    (hBE : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ E' k ω) P) :
    P.real {ω | ∀ k : Fin m, 0 < B (U k ω).toNNReal ω} =
      P.real {ω | ∀ k : Fin m, 0 < B (partialSumFin m (fun j ↦ E' j ω) k).toNNReal ω} := by
  rw [← prop_sampling_occupation_time hcont hmeas hU_indep hU_law hBU,
    first_step_persistence_eq_poisson_arrivals hB hcont hmeas m,
    ← measureReal_forall_pos_poisson_arrivals_eq_integral hcont hmeas hE_indep hE_law hBE]

/-! ### Section 4: General Bounded Measurable Sampling, Vector Law, and `IsBrownianReal` API -/

private lemma isProbabilityMeasure_of_isPreBrownianReal_sampling [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsProbabilityMeasure P :=
  (Measure.isProbabilityMeasure_map_iff (hB.aemeasurable 0)).mp
    (by rw [(hB.hasLaw_eval 0).map_eq]; infer_instance)

private lemma comap_unitIntervalRestrict_le {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) :
    MeasurableSpace.comap (ProbabilityTheory.unitIntervalRestrict B hcont) inferInstance ≤
      MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B t ω) inferInstance :=
  (@ProbabilityTheory.measurable_unitIntervalRestrict Ω
    (MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ B s ω) inferInstance) B hcont
    measurable_eval_comap_process).comap_le

/-- **General bounded measurable sampling identity** (`main2.tex:102-105`, proof of Proposition 3):
For any sample-continuous process $B$ with measurable evaluations, any bounded measurable function
$f : \mathbb{R} \to \mathbb{R}$, and i.i.d. $\mathrm{Uniform}(0, 1)$ random variables $U_1, \dots,
U_m$ independent of $B$ on $[0, 1]$,
$$\mathbb{E}\left[\prod_{k=1}^m f(B_{U_k})\right] =
  \mathbb{E}\left[\left(\int_0^1 f(B_s)\,ds\right)^m\right].$$ -/
theorem prop_sampling_bounded_measurable [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t))
    {f : ℝ → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bound : ∀ x, |f x| ≤ C)
    {m : ℕ} {U : Fin m → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hBU : IndepFun (ProbabilityTheory.unitIntervalRestrict B hcont) (fun ω k ↦ U k ω) P) :
    ∫ ω, (∏ k : Fin m, f (B (U k ω).toNNReal ω)) ∂P =
      ∫ ω, (∫ s in (0 : ℝ)..1, f (B s.toNNReal ω)) ^ m ∂P := by
  let X : Ω → C(unitInterval, ℝ) := ProbabilityTheory.unitIntervalRestrict B hcont
  let Y : Ω → (Fin m → ℝ) := fun ω k ↦ U k ω
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
  have hX_meas : Measurable X := ProbabilityTheory.measurable_unitIntervalRestrict hcont hmeas
  have hX_law : HasLaw X (P.map X) P := hasLaw_map hX_meas.aemeasurable
  have hY_law : HasLaw Y μU P := hU_indep.hasLaw_pi hU_law
  have hXY_law : HasLaw (fun ω ↦ (X ω, Y ω)) ((P.map X).prod μU) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX_law hY_law).mp hBU
  have hProd_law : HasLaw (fun p : Ω × (Fin m → ℝ) ↦ (X p.1, p.2))
      ((P.map X).prod μU) (P.prod μU) :=
    (MeasurePreserving.prod ⟨hX_meas, rfl⟩ (MeasurePreserving.id μU)).hasLaw
  let clamp (x : ℝ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one x
  have hclamp_cont : Continuous clamp := continuous_projIcc
  let qF (q : C(unitInterval, ℝ) × (Fin m → ℝ)) : ℝ :=
    ∏ k : Fin m, f (q.1 (clamp (q.2 k)))
  have hqF_meas : Measurable qF :=
    Finset.measurable_prod _ fun k _ ↦ hf_meas.comp
      (continuous_eval.comp (continuous_fst.prodMk
        (hclamp_cont.comp ((continuous_apply k).comp continuous_snd)))).measurable
  have hclamp_eq : ∀ (ω : Ω) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      X ω (clamp x) = B x.toNNReal ω := by
    intro ω x hx
    dsimp only [X]
    rw [ProbabilityTheory.unitIntervalRestrict_apply]
    have hcoe : (clamp x : ℝ) = x := by
      simpa [clamp] using congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)
    refine congrArg (fun t : ℝ≥0 ↦ B t ω) (Subtype.ext ?_)
    change (clamp x : ℝ) = (x.toNNReal : ℝ)
    rw [hcoe, Real.coe_toNNReal x hx.1]
  have hae_P : ∀ᵐ ω ∂P, ∀ k : Fin m, U k ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    have hae_u : ∀ᵐ x ∂(P.map (U k)), x ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [(hU_law k).map_eq]
      exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)
    have hae_k : ∀ᵐ ω ∂P, U k ω ∈ Set.Ioc (0 : ℝ) 1 :=
      (ae_map_iff (hU_law k).aemeasurable measurableSet_Ioc).mp hae_u
    filter_upwards [hae_k] with ω hω using Set.Ioc_subset_Icc_self hω
  have hae_prod : ∀ᵐ p : Ω × (Fin m → ℝ) ∂(P.prod μU),
      ∀ k : Fin m, p.2 k ∈ Set.Icc (0 : ℝ) 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_forall_mem_Icc_pi_uniformMeasure m)
  have hcongr_P : (fun ω ↦ ∏ k : Fin m, f (B (U k ω).toNNReal ω)) =ᵐ[P]
      fun ω ↦ qF (X ω, Y ω) := by
    filter_upwards [hae_P] with ω hω
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hclamp_eq ω (hω k)]
  have hcongr_prod : (fun p : Ω × (Fin m → ℝ) ↦ ∏ k : Fin m, f (B (p.2 k).toNNReal p.1))
      =ᵐ[P.prod μU] fun p ↦ qF (X p.1, p.2) := by
    filter_upwards [hae_prod] with p hp
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hclamp_eq p.1 (hp k)]
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hF_meas : Measurable (fun p : Ω × (Fin m → ℝ) ↦ ∏ k : Fin m, f (B (p.2 k).toNNReal p.1)) :=
    Finset.measurable_prod _ fun k _ ↦ hf_meas.comp (measurable_eval_toNNReal hcont hmeas k)
  have hF_int : Integrable (fun p : Ω × (Fin m → ℝ) ↦ ∏ k : Fin m, f (B (p.2 k).toNNReal p.1))
      (P.prod μU) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable ((max C 0) ^ m) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    have hprod_le : ∀ s : Finset (Fin m),
        ∏ k ∈ s, |f (B (p.2 k).toNNReal p.1)| ≤ ∏ _k ∈ s, max C 0 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul ((hf_bound _).trans (le_max_left C 0)) ih
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hC0
    simpa using hprod_le Finset.univ
  have h1 : ∫ ω, qF (X ω, Y ω) ∂P = ∫ q, qF q ∂((P.map X).prod μU) := by
    rw [← hXY_law.map_eq, integral_map hXY_law.aemeasurable hqF_meas.aestronglyMeasurable]
  have h2 : ∫ p, qF (X p.1, p.2) ∂(P.prod μU) = ∫ q, qF q ∂((P.map X).prod μU) := by
    rw [← hProd_law.map_eq, integral_map hProd_law.aemeasurable hqF_meas.aestronglyMeasurable]
  rw [integral_congr_ae hcongr_P, h1, ← h2, ← integral_congr_ae hcongr_prod,
    integral_prod _ hF_int]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact integral_prod_comp_pi_uniformMeasure (fun t ↦ B t ω) f m

private lemma indepFun_unitIntervalRestrict_of_indist [MeasurableSpace Ω] {P : Measure Ω}
    {B B' : ℝ≥0 → Ω → ℝ} (hcont' : ∀ ω, Continuous (fun t ↦ B' t ω))
    (hindist : ∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω) {m : ℕ} {U : Fin m → Ω → ℝ}
    (hBU : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ U k ω) P) :
    IndepFun (ProbabilityTheory.unitIntervalRestrict B' hcont') (fun ω k ↦ U k ω) P := by
  have hBB' : (fun ω t ↦ B t ω) =ᵐ[P] (fun ω t ↦ B' t ω) := by
    filter_upwards [hindist] with ω hω
    exact funext fun t ↦ (hω t).symm
  exact fun t1 t2 ht1 ht2 ↦ (hBU.congr hBB' Filter.EventuallyEq.rfl) t1 t2
    (comap_unitIntervalRestrict_le hcont' t1 ht1) ht2

/-- **General bounded measurable sampling identity directly on `IsBrownianReal`**
(`main2.tex:102-105`), requiring no extra pointwise path-continuity or measurability hypotheses. -/
theorem prop_sampling_bounded_measurable_of_isBrownianReal [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bound : ∀ x, |f x| ≤ C)
    {m : ℕ} {U : Fin m → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hBU : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ U k ω) P) :
    ∫ ω, (∏ k : Fin m, f (B (U k ω).toNNReal ω)) ∂P =
      ∫ ω, (∫ s in (0 : ℝ)..1, f (B s.toNNReal ω)) ^ m ∂P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isPreBrownianReal_sampling
    hB.toIsPreBrownianReal
  obtain ⟨B', _, hcont', hmeas', hindist⟩ :=
    exists_continuous_measurable_modification_of_isBrownianReal hB
  have hBU' := indepFun_unitIntervalRestrict_of_indist hcont' hindist hBU
  have hlhs : (fun ω ↦ ∏ k : Fin m, f (B (U k ω).toNNReal ω)) =ᵐ[P]
      fun ω ↦ ∏ k : Fin m, f (B' (U k ω).toNNReal ω) := by
    filter_upwards [hindist] with ω hω
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hω]
  have hrhs : (fun ω ↦ (∫ s in (0 : ℝ)..1, f (B s.toNNReal ω)) ^ m) =ᵐ[P]
      fun ω ↦ (∫ s in (0 : ℝ)..1, f (B' s.toNNReal ω)) ^ m := by
    filter_upwards [hindist] with ω hω
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ congrArg f (hω s.toNNReal).symm
  rw [integral_congr_ae hlhs, integral_congr_ae hrhs]
  exact prop_sampling_bounded_measurable hcont' hmeas' hf_meas hf_bound hU_indep hU_law hBU'

/-- **Proposition 3: Sampling the occupation time directly on `IsBrownianReal`**
(`\label{prop:sampling}`, `main2.tex:95-100`):
For any Brownian motion `IsBrownianReal B P` and i.i.d. $\mathrm{Uniform}(0, 1)$ random variables
$U_1, \dots, U_m$ independent of $B$,
$$\mathbb{E}\left[\left(\int_0^1 \mathbf{1}_{(0, \infty)}(B_t)\,dt\right)^m\right] =
  \mathbb{P}\{B_{U_1} > 0, \dots, B_{U_m} > 0\}.$$ -/
theorem prop_sampling_occupation_time_of_isBrownianReal [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {m : ℕ} {U : Fin m → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hBU : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ U k ω) P) :
    ∫ ω, (unitOccupationTime B ω) ^ m ∂P =
      P.real {ω | ∀ k : Fin m, 0 < B (U k ω).toNNReal ω} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isPreBrownianReal_sampling
    hB.toIsPreBrownianReal
  obtain ⟨B', _, hcont', hmeas', hindist⟩ :=
    exists_continuous_measurable_modification_of_isBrownianReal hB
  have hBU' := indepFun_unitIntervalRestrict_of_indist hcont' hindist hBU
  have hlhs : (fun ω ↦ (unitOccupationTime B ω) ^ m) =ᵐ[P]
      fun ω ↦ (unitOccupationTime B' ω) ^ m := by
    filter_upwards [hindist] with ω hω
    congr 1
    simp only [unitOccupationTime_apply]
    exact intervalIntegral.integral_congr fun s _ ↦ congrArg posIndicator (hω s.toNNReal).symm
  have hrhs : {ω | ∀ k : Fin m, 0 < B (U k ω).toNNReal ω} =ᵐ[P]
      {ω | ∀ k : Fin m, 0 < B' (U k ω).toNNReal ω} := by
    filter_upwards [hindist] with ω hω
    exact forall_congr' fun k ↦ by rw [hω]
  rw [integral_congr_ae hlhs, measureReal_congr hrhs]
  exact prop_sampling_occupation_time hcont' hmeas' hU_indep hU_law hBU'

/-- **First Step persistence equality (integral form) directly on `IsBrownianReal`**
(`main2.tex:98, 121`). -/
theorem first_step_persistence_eq_poisson_arrivals_of_isBrownianReal [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (m : ℕ) :
    ∫ ω, (unitOccupationTime B ω) ^ m ∂P =
      ∫ e : Fin m → ℝ, P.real {ω | ∀ k : Fin m, 0 < B (partialSumFin m e k).toNNReal ω}
        ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isPreBrownianReal_sampling
    hB.toIsPreBrownianReal
  obtain ⟨B', hB'_pre, hcont', hmeas', hindist⟩ :=
    exists_continuous_measurable_modification_of_isBrownianReal hB
  have hlhs : (fun ω ↦ (unitOccupationTime B ω) ^ m) =ᵐ[P]
      fun ω ↦ (unitOccupationTime B' ω) ^ m := by
    filter_upwards [hindist] with ω hω
    congr 1
    simp only [unitOccupationTime_apply]
    exact intervalIntegral.integral_congr fun s _ ↦ congrArg posIndicator (hω s.toNNReal).symm
  have hrhs : ∀ e : Fin m → ℝ,
      P.real {ω | ∀ k : Fin m, 0 < B (partialSumFin m e k).toNNReal ω} =
        P.real {ω | ∀ k : Fin m, 0 < B' (partialSumFin m e k).toNNReal ω} := fun e ↦ by
    refine measureReal_congr ?_
    filter_upwards [hindist] with ω hω
    exact forall_congr' fun k ↦ by rw [hω]
  rw [integral_congr_ae hlhs]
  simp_rw [hrhs]
  exact first_step_persistence_eq_poisson_arrivals hB'_pre hcont' hmeas' m

/-- **First Step persistence equality (random-variable form) directly on `IsBrownianReal`**
(`main2.tex:121`):
For any Brownian motion `IsBrownianReal B P`, i.i.d. $\mathrm{Uniform}(0, 1)$ sequence $U$
independent of $B$, and i.i.d. $\mathrm{Exp}(1)$ sequence $E'$ independent of $B$,
$$\mathbb{P}\{B_{U_1} > 0, \dots, B_{U_m} > 0\} =
  \mathbb{P}\{B_{T'_1} > 0, \dots, B_{T'_m} > 0\}.$$ -/
theorem first_step_persistence_rv_eq_poisson_arrivals_of_isBrownianReal [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {m : ℕ} {U E' : Fin m → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hBU : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ U k ω) P)
    (hE_indep : iIndepFun E' P)
    (hE_law : ∀ k, HasLaw (E' k) (ProbabilityTheory.expMeasure 1) P)
    (hBE : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ E' k ω) P) :
    P.real {ω | ∀ k : Fin m, 0 < B (U k ω).toNNReal ω} =
      P.real {ω | ∀ k : Fin m, 0 < B (partialSumFin m (fun j ↦ E' j ω) k).toNNReal ω} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isPreBrownianReal_sampling
    hB.toIsPreBrownianReal
  obtain ⟨B', hB'_pre, hcont', hmeas', hindist⟩ :=
    exists_continuous_measurable_modification_of_isBrownianReal hB
  have hBU' := indepFun_unitIntervalRestrict_of_indist hcont' hindist hBU
  have hBB' : (fun ω t ↦ B t ω) =ᵐ[P] (fun ω t ↦ B' t ω) := by
    filter_upwards [hindist] with ω hω
    exact funext fun t ↦ (hω t).symm
  have hBE' : IndepFun (fun ω t ↦ B' t ω) (fun ω k ↦ E' k ω) P :=
    hBE.congr hBB' Filter.EventuallyEq.rfl
  have hlhs : {ω | ∀ k : Fin m, 0 < B (U k ω).toNNReal ω} =ᵐ[P]
      {ω | ∀ k : Fin m, 0 < B' (U k ω).toNNReal ω} := by
    filter_upwards [hindist] with ω hω
    exact forall_congr' fun k ↦ by rw [hω]
  have hrhs : {ω | ∀ k : Fin m, 0 < B (partialSumFin m (fun j ↦ E' j ω) k).toNNReal ω} =ᵐ[P]
      {ω | ∀ k : Fin m, 0 < B' (partialSumFin m (fun j ↦ E' j ω) k).toNNReal ω} := by
    filter_upwards [hindist] with ω hω
    exact forall_congr' fun k ↦ by rw [hω]
  rw [measureReal_congr hlhs, measureReal_congr hrhs]
  exact first_step_persistence_rv_eq_poisson_arrivals hB'_pre hcont' hmeas'
    hU_indep hU_law hBU' hE_indep hE_law hBE'

/-- **First Step vector distributional identity** (`main2.tex:119`):
Under the product law of a sample-continuous pre-Brownian motion $B$ and independent sampling
times, the vector $(B_{U_{(k)}})_{k=1}^m$ at uniform order statistics has the same distribution on
$\mathbb{R}^m$ as $(T'_{m+1})^{-1/2} (B_{T'_k})_{k=1}^m$ at unit-rate Poisson arrival times
$T'_k = \sum_{j \le k} E'_j$ ($1 \le k \le m + 1$). -/
theorem first_step_vector_law_eq_rescaled_poisson_arrivals [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) (m : ℕ) :
    (P.prod ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun u k ↦ TauCeti.orderStatistic k u))).map
        (fun p : Ω × (Fin m → ℝ) ↦ fun k : Fin m ↦ B (p.2 k).toNNReal p.1) =
      (P.prod (Measure.pi fun _ : Fin (m + 1) ↦ ProbabilityTheory.expMeasure 1)).map
        (fun p : Ω × (Fin (m + 1) → ℝ) ↦ fun k : Fin m ↦
          (√(partialSumFin (m + 1) p.2 (Fin.last m)))⁻¹ *
            B (partialSumFin (m + 1) p.2 k.castSucc).toNNReal p.1) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let μOrd : Measure (Fin m → ℝ) :=
    (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
      (fun u k ↦ TauCeti.orderStatistic k u)
  let μΓ : Measure ℝ := ProbabilityTheory.gammaMeasure ((m : ℝ) + 1) 1
  let μE : Measure (Fin (m + 1) → ℝ) :=
    Measure.pi fun _ : Fin (m + 1) ↦ ProbabilityTheory.expMeasure 1
  have hord_meas : Measurable (fun (u : Fin m → ℝ) (k : Fin m) ↦ TauCeti.orderStatistic k u) :=
    measurable_pi_iff.mpr fun k ↦ TauCeti.measurable_orderStatistic k
  have _ : IsProbabilityMeasure μOrd :=
    (Measure.isProbabilityMeasure_map_iff hord_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μΓ :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  have hunc : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable hcont hmeas
  let f1 : Ω × (Fin m → ℝ) → (Fin m → ℝ) := fun p k ↦ B (p.2 k).toNNReal p.1
  have hf1 : Measurable f1 :=
    measurable_pi_iff.mpr fun k ↦ measurable_eval_toNNReal hcont hmeas k
  let Ψ : (Fin (m + 1) → ℝ) → ℝ × (Fin m → ℝ) := fun e ↦
    (partialSumFin (m + 1) e (Fin.last m),
      fun k : Fin m ↦ partialSumFin (m + 1) e k.castSucc / partialSumFin (m + 1) e (Fin.last m))
  have hΨ_meas : Measurable Ψ :=
    ((measurable_pi_apply (Fin.last m)).comp (measurable_partialSumFin (m + 1))).prodMk
      (measurable_pi_iff.mpr fun k ↦
        ((measurable_pi_apply k.castSucc).comp (measurable_partialSumFin (m + 1))).div
          ((measurable_pi_apply (Fin.last m)).comp (measurable_partialSumFin (m + 1))))
  let G : Ω × (ℝ × (Fin m → ℝ)) → (Fin m → ℝ) := fun p k ↦
    (√p.2.1)⁻¹ * B (p.2.1 * p.2.2 k).toNNReal p.1
  have hG_meas : Measurable G :=
    measurable_pi_iff.mpr fun k ↦
      ((Real.continuous_sqrt.measurable.comp (measurable_fst.comp measurable_snd)).inv).mul
        (hunc.comp ((continuous_real_toNNReal.measurable.comp
          ((measurable_fst.comp measurable_snd).mul
            ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))).prodMk
              measurable_fst))
  have hmap_prod : (P.prod μE).map (Prod.map id Ψ) = P.prod (μΓ.prod μOrd) := by
    rw [← Measure.map_prod_map P μE measurable_id hΨ_meas, Measure.map_id,
      map_last_prod_normalizedPartialSum_pi_expMeasure m]
  have hae_posE : ∀ᵐ e ∂μE, ∀ i : Fin (m + 1), 0 < e i := by
    rw [ae_all_iff]
    intro i
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin (m + 1) ↦ ProbabilityTheory.expMeasure 1) i
    exact QuasiMeasurePreserving.ae hmp.quasiMeasurePreserving
      (TauCeti.Probability.ae_pos_expMeasure 1)
  have hae_pos : ∀ᵐ p : Ω × (Fin (m + 1) → ℝ) ∂(P.prod μE),
      ∀ i : Fin (m + 1), 0 < p.2 i :=
    QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := P) (ν := μE)) hae_posE
  have hG_comp : G ∘ Prod.map id Ψ =ᵐ[P.prod μE] fun p : Ω × (Fin (m + 1) → ℝ) ↦ fun k : Fin m ↦
      (√(partialSumFin (m + 1) p.2 (Fin.last m)))⁻¹ *
        B (partialSumFin (m + 1) p.2 k.castSucc).toNNReal p.1 := by
    filter_upwards [hae_pos] with p hp
    ext k
    change (√(partialSumFin (m + 1) p.2 (Fin.last m)))⁻¹ *
        B (partialSumFin (m + 1) p.2 (Fin.last m) *
          (partialSumFin (m + 1) p.2 k.castSucc /
            partialSumFin (m + 1) p.2 (Fin.last m))).toNNReal p.1 =
      (√(partialSumFin (m + 1) p.2 (Fin.last m)))⁻¹ *
        B (partialSumFin (m + 1) p.2 k.castSucc).toNNReal p.1
    have htot_pos : 0 < partialSumFin (m + 1) p.2 (Fin.last m) := by
      rw [partialSumFin_last]
      exact Finset.sum_pos (fun i _ ↦ hp i) Finset.univ_nonempty
    rw [mul_div_cancel₀ _ htot_pos.ne']
  change (P.prod μOrd).map f1 = _
  rw [← Measure.map_congr hG_comp, ← Measure.map_map hG_meas (measurable_id.prodMap hΨ_meas),
    hmap_prod]
  ext S hS
  rw [Measure.map_apply hf1 hS, Measure.map_apply hG_meas hS,
    Measure.prod_apply_symm (hf1 hS), Measure.prod_apply_symm (hG_meas hS)]
  have hscale_slice : ∀ {s : ℝ}, 0 < s → ∀ u : Fin m → ℝ,
      P {ω | (fun k : Fin m ↦ B (u k).toNNReal ω) ∈ S} =
        P {ω | (fun k : Fin m ↦ (√s)⁻¹ * B (s * u k).toNNReal ω) ∈ S} := by
    intro s hs u
    let sNN : ℝ≥0 := ⟨s, hs.le⟩
    have hsNN : sNN ≠ 0 := fun h ↦ hs.ne' (congrArg NNReal.toReal h)
    have hB_res : IsPreBrownianReal (rescaledProcess B sNN) P :=
      isPreBrownianReal_rescaledProcess hB hsNN
    let I : Finset ℝ≥0 := Finset.univ.image (fun k : Fin m ↦ (u k).toNNReal)
    let proj : (I → ℝ) → (Fin m → ℝ) :=
      fun f k ↦ f ⟨(u k).toNNReal, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    have hproj : Measurable proj := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
    have h1 := ((hasLaw_map hproj.aemeasurable).fun_comp (hB.hasLaw I)).measure_eq hS
    have h2 := ((hasLaw_map hproj.aemeasurable).fun_comp (hB_res.hasLaw I)).measure_eq hS
    simp only [proj, Finset.restrict] at h1 h2
    change P {ω | (fun k : Fin m ↦ B (u k).toNNReal ω) ∈ S} = _ at h1
    change P {ω | (fun k : Fin m ↦ rescaledProcess B sNN (u k).toNNReal ω) ∈ S} = _ at h2
    have hset : {ω | (fun k : Fin m ↦ rescaledProcess B sNN (u k).toNNReal ω) ∈ S} =
        {ω | (fun k : Fin m ↦ (√s)⁻¹ * B (s * u k).toNNReal ω) ∈ S} := by
      ext ω
      have hfun : (fun k : Fin m ↦ rescaledProcess B sNN (u k).toNNReal ω) =
          fun k : Fin m ↦ (√s)⁻¹ * B (s * u k).toNNReal ω := by
        ext k
        rw [rescaledProcess_apply]
        have hmul : sNN * (u k).toNNReal = (s * u k).toNNReal := by
          rw [Real.toNNReal_mul hs.le, Real.toNNReal_of_nonneg hs.le]; rfl
        rw [hmul]; rfl
      simp only [Set.mem_ofPred_eq, hfun]
    rw [h1, ← h2, hset]
  have hlhs_lintegral : (∫⁻ u, P ((fun ω ↦ (ω, u)) ⁻¹' (f1 ⁻¹' S)) ∂μOrd) =
      ∫⁻ s, (∫⁻ u, P ((fun ω ↦ (ω, u)) ⁻¹' (f1 ⁻¹' S)) ∂μOrd) ∂μΓ := by
    rw [lintegral_const, measure_univ, mul_one]
  have hmeas_g : Measurable (fun q : ℝ × (Fin m → ℝ) ↦
      P ((fun ω ↦ (ω, q)) ⁻¹' (G ⁻¹' S))) :=
    measurable_measure_prodMk_right (hG_meas hS)
  rw [hlhs_lintegral, lintegral_prod _ hmeas_g.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ((m : ℝ) + 1) 1] with s hs
  refine lintegral_congr fun u ↦ ?_
  exact hscale_slice hs u

end Papers.arxiv_2505_12374
