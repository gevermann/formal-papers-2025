module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.Cramer
public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2512_24367.Defs
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Data.EReal.Operations

/-!
# Probabilistic Preliminaries: Delta Method, Slutsky Bridges, and Large Deviations

This module establishes the asymptotic distributional and large-deviation tools from Section 2 of
Alonso-Gutiérrez, Martín Goñi, and Prochno (`arXiv:2512.24367v2`) needed for the central limit
theorems (Sections 3–4) and large deviation principles (Section 5) for distances between random
points in $l_p^n$-balls and cubes.

## Main declarations

- **Delta method & Slutsky bridges**:
  - `Papers.arxiv_2512_24367.scalar_delta_method`
  - `Papers.arxiv_2512_24367.multivariate_delta_method`
  - `Papers.arxiv_2512_24367.asympEquivInDist_of_ae_tendsto`
  - `Papers.arxiv_2512_24367.TendstoInDistribution.of_asympEquivInDist`
  - `Papers.arxiv_2512_24367.TendstoInDistribution.mul_of_ae_tendsto`
- **Large deviation principles**:
  - `Papers.arxiv_2512_24367.cramer_ldp_1d`
  - `Papers.arxiv_2512_24367.cramer_ldp_euclidean`
  - `Papers.arxiv_2512_24367.ldp_of_exponentially_equivalent`
  - `Papers.arxiv_2512_24367.ldp_contraction_principle`
  - `Papers.arxiv_2512_24367.hasLDP_subspace_of_eq_top`
  - `Papers.arxiv_2512_24367.hasLDP_prod_of_indepFun_proper`
  - `Papers.arxiv_2512_24367.hasLDP_prod_of_indepFun`

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 2.1: `asympEquivInDist_of_ae_tendsto`, `TendstoInDistribution.of_asympEquivInDist`,
    `TendstoInDistribution.mul_of_ae_tendsto`.
  - Section 2.3, Lemma `DeltaMethod`: `scalar_delta_method`, `multivariate_delta_method`.
  - Section 2.4, Cramér's theorem: `cramer_ldp_1d`, `cramer_ldp_euclidean`.
  - Section 2.4, Lemma `LemExponentialEquivalence`: `ldp_of_exponentially_equivalent`.
  - Section 2.4, Lemma `LemContractionPrinciple`: `ldp_contraction_principle`,
    `hasLDP_subspace_of_eq_top`.
  - Section 5.1 (Proof of Theorem `ThmLDPpgeq2`): `hasLDP_prod_of_indepFun_proper`,
    `hasLDP_prod_of_indepFun`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2512_24367

/-! ### 1. Delta Method and Slutsky Bridges -/

section DeltaAndSlutsky

private lemma tendsto_sqrt_nat_add_one :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma aemeasurable_of_sqrt_smul_sub {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin k)} {μ : EuclideanSpace ℝ (Fin k)} (n : ℕ)
    (hY : AEMeasurable (fun ω ↦ Real.sqrt (n + 1 : ℝ) • (Y ω - μ)) P) :
    AEMeasurable Y P := by
  have hpos : (0 : ℝ) < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have heq : Y = fun ω ↦ (Real.sqrt (n + 1 : ℝ))⁻¹ •
      (Real.sqrt (n + 1 : ℝ) • (Y ω - μ)) + μ := by
    ext ω
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, sub_add_cancel]
  rw [heq]
  exact ((measurable_const_smul _).comp_aemeasurable hY).add_const μ

/-- **Scalar-codomain multivariate Gaussian delta method** (Lemma `DeltaMethod`, Section 2.3):
if $\sqrt{n + 1}(X_n - \mu) \xrightarrow{d} \mathcal{N}(0, S)$ with $S \succeq 0$ and
$g : \mathbb{R}^k \to \mathbb{R}$ is measurable and Fréchet differentiable at $\mu$ with gradient
$\mathrm{grad}$, then $\sqrt{n + 1}(g(X_n) - g(\mu)) \xrightarrow{d}
\mathcal{N}(0, \mathrm{grad}^T S \, \mathrm{grad})$. -/
theorem scalar_delta_method {k : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : ∀ n, Ω n → EuclideanSpace ℝ (Fin k)} {μ grad : EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)} {S : Matrix (Fin k) (Fin k) ℝ}
    {g : EuclideanSpace ℝ (Fin k) → ℝ} {W : Ω'' → ℝ}
    (hS : S.PosSemidef)
    (hXZ : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n + 1 : ℝ) • (X n ω - μ))
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hg_meas : Measurable g)
    (hg : HasFDerivAt g (innerSL ℝ grad) μ)
    (hW : HasLaw W
      (gaussianReal 0 ⟨grad.ofLp ⬝ᵥ S.mulVec grad.ofLp, hS.dotProduct_mulVec_nonneg grad.ofLp⟩)
      P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n + 1 : ℝ) * (g (X n ω) - g μ))
      atTop W P P'' :=
  tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt hS tendsto_sqrt_nat_add_one hXZ hZ
    (fun n ↦ hg_meas.comp_aemeasurable
      (aemeasurable_of_sqrt_smul_sub n (hXZ.forall_aemeasurable n)))
    hg hW

/-- **Vector-codomain multivariate Gaussian delta method** (Lemma `DeltaMethod`, Section 2.3):
if $\sqrt{n + 1}(X_n - \mu) \xrightarrow{d} \mathcal{N}(0, S)$ with $S \succeq 0$ and
$g : \mathbb{R}^k \to \mathbb{R}^d$ is measurable and Fréchet differentiable at $\mu$ with
Jacobian matrix $D$, then $\sqrt{n + 1}(g(X_n) - g(\mu)) \xrightarrow{d}
\mathcal{N}(0, D S D^T)$. -/
theorem multivariate_delta_method {k d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : ∀ n, Ω n → EuclideanSpace ℝ (Fin k)} {μ : EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)} {S : Matrix (Fin k) (Fin k) ℝ}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} {D : Matrix (Fin d) (Fin k) ℝ}
    {W : Ω'' → EuclideanSpace ℝ (Fin d)}
    (hS : S.PosSemidef)
    (hXZ : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n + 1 : ℝ) • (X n ω - μ))
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hg_meas : Measurable g)
    (hg : HasFDerivAt g (LinearMap.toContinuousLinearMap D.toEuclideanLin) μ)
    (hW : HasLaw W (multivariateGaussian 0 (D * S * D.transpose)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n + 1 : ℝ) • (g (X n ω) - g μ))
      atTop W P P'' :=
  tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin hS tendsto_sqrt_nat_add_one
    hXZ hZ
    (fun n ↦ hg_meas.comp_aemeasurable
      (aemeasurable_of_sqrt_smul_sub n (hXZ.forall_aemeasurable n)))
    hg hW

/-- Almost sure convergence $|X_n - Y_n| \xrightarrow{\text{a.s.}} 0$ on a fixed probability
space $(\Omega, P)$ implies asymptotic equivalence in distribution $X_n \overset{d}{\sim} Y_n$
(Section 2.1). -/
theorem asympEquivInDist_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ |X n ω - Y n ω|) atTop (nhds 0)) :
    AsympEquivInDist atTop (fun _ ↦ P) X Y := by
  have hm : TendstoInMeasure P (fun n ω ↦ |X n ω - Y n ω|) atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ ((hX n).sub (hY n)).norm.aestronglyMeasurable) hae
  rw [asympEquivInDist_def]
  intro ε hε
  have ht := (tendstoInMeasure_iff_dist.mp hm) ε hε
  have ht_real : Tendsto (fun n ↦ P.real {ω | ε ≤ dist |X n ω - Y n ω| 0}) atTop (nhds 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    ht_real
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_abs] at hω ⊢
  exact hω.le

/-- **Distributional invariance under asymptotic equivalence**: if $X_i \overset{d}{\sim} Y_i$ and
$X_i \xrightarrow{d} Z$ along a countably generated filter, then $Y_i \xrightarrow{d} Z$. -/
theorem TendstoInDistribution.of_asympEquivInDist {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {X Y : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X l Z P P')
    (heq : AsympEquivInDist l P X Y)
    (hY : ∀ i, AEMeasurable (Y i) (P i)) :
    TendstoInDistribution Y l Z P P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hXZ hY fun ε hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
    ((asympEquivInDist_def _ _ _ _).mp heq (ε / 2) (half_pos hε))
  simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_sub_comm] at hω ⊢
  exact (half_lt_self hε).trans_le hω

/-- **Multiplicative Slutsky bridge**: if $A_n \xrightarrow{\text{a.s.}} 1$ on $(\Omega, P)$ and
$X_n \xrightarrow{d} Z$, then $A_n X_n \xrightarrow{d} Z$. -/
theorem TendstoInDistribution.mul_of_ae_tendsto {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {A X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hA : ∀ n, AEMeasurable (A n) P)
    (hA_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (nhds 1)) :
    TendstoInDistribution (fun n ω ↦ A n ω * X n ω) atTop Z (fun _ ↦ P) P' := by
  have hA1 : ∀ᵐ ω ∂P, Tendsto (fun n ↦ |A n ω - 1|) atTop (nhds 0) :=
    hA_ae.mono fun ω hω ↦ by
      simpa only [Real.norm_eq_abs, sub_self, abs_zero] using (hω.sub_const (1 : ℝ)).norm
  have heq : AsympEquivInDist atTop (fun _ ↦ P) A (fun _ _ ↦ 1) :=
    asympEquivInDist_of_ae_tendsto hA (fun _ ↦ aemeasurable_const) hA1
  have hmul := hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := (1 : ℝ))
    (g := fun q : ℝ × ℝ ↦ q.2 * q.1) (continuous_snd.mul continuous_fst) hA fun ε hε ↦
      squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
        ((asympEquivInDist_def _ _ _ _).mp heq (ε / 2) (half_pos hε))
  · simpa only [one_mul] using hmul
  · simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    exact (half_lt_self hε).trans_le hω

end DeltaAndSlutsky

/-! ### 2. Large Deviation Principles -/

section LargeDeviations

/-- **Univariate Cramér's theorem** (Section 2.4): for i.i.d. real random variables
$(X_k)_{k \ge 0}$ with $0 \in \mathrm{int}(\mathcal{D}_\Lambda)$, the empirical means
$\frac{1}{n + 1} \sum_{k=0}^n X_k$ satisfy an LDP with speed $n + 1$ and good rate function
`cramerRate (X 0) P`. -/
theorem cramer_ldp_1d {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (h0 : 0 ∈ interior (integrableExpSet (X 0) P)) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω))
        (cramerRate (X 0) P) ∧
      IsGoodRateFunction (cramerRate (X 0) P) :=
  ⟨hasLDP_empiricalMean hindep hident h0, isGoodRateFunction_cramerRate h0⟩

/-- **Multivariate Cramér's theorem** (Section 2.4): for i.i.d. random vectors
$(X_k)_{k \ge 0}$ in $\mathbb{R}^d$ with law $\mu$ and
$0 \in \mathrm{int}(\mathcal{D}_\Lambda)$, the empirical means
$\frac{1}{n + 1} \sum_{k=0}^n X_k$ satisfy an LDP with speed $n + 1$ and good rate function
`mvCramerRate μ`. -/
theorem cramer_ldp_euclidean {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hlaw : HasLaw (X 0) μ P) (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ • ∑ k ∈ Finset.range (n + 1), X k ω))
        (mvCramerRate μ) ∧
      IsGoodRateFunction (mvCramerRate μ) := by
  have hprob_μ : IsProbabilityMeasure μ :=
    hlaw.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hlaw.aemeasurable).mpr inferInstance
  have hmap_eq (n : ℕ) :
      P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ • ∑ k ∈ Finset.range (n + 1), X k ω) =
        (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (mvSampleMean n) := by
    let tup : Ω → Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun ω i ↦ X (i : ℕ) ω
    have htup_meas : ∀ i : Fin (n + 1), AEMeasurable (X (i : ℕ)) P :=
      fun i ↦ (hident (i : ℕ)).aemeasurable_fst
    have hpi_eq : P.map tup = Measure.pi (fun _ : Fin (n + 1) ↦ μ) :=
      ((hindep.precomp Fin.val_injective).map_fun_eq_pi_map htup_meas).trans
        (congrArg Measure.pi (funext fun i ↦ (hident (i : ℕ)).map_eq.trans hlaw.map_eq))
    have hcomp :
        (fun ω ↦ ((n + 1 : ℝ))⁻¹ • ∑ k ∈ Finset.range (n + 1), X k ω) = mvSampleMean n ∘ tup := by
      ext ω
      simp only [mvSampleMean_def, tup, Function.comp_apply]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) (n + 1)]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_mvSampleMean n).aemeasurable
      (AEMeasurable.of_eval htup_meas), hpi_eq]
  simp_rw [hmap_eq]
  exact ⟨hasLDP_mvEmpiricalMean h0, isGoodRateFunction_mvCramerRate h0⟩

/-- **Exponential equivalence transfer** (Lemma `LemExponentialEquivalence`, Section 2.4): if
$(Y_i)$ satisfies an LDP with good rate function $I$ and $(Y_i)$ is exponentially equivalent to
$(Z_i)$, then $(Z_i)$ satisfies the same LDP. -/
theorem ldp_of_exponentially_equivalent {ι X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Y Z : ∀ i, Ω i → X} (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (heq : AreExponentiallyEquivalent l ε P Y Z) {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I)
    (h : HasLDP l ε (fun i ↦ (P i).map (Y i)) I) :
    HasLDP l ε (fun i ↦ (P i).map (Z i)) I :=
  h.of_areExponentiallyEquivalent hε hY hZ heq hI

/-- **Contraction principle** (Lemma `LemContractionPrinciple`, Section 2.4): pushing forward an
LDP with good rate function $I$ along a continuous map $f : X \to Y$ into a Hausdorff Borel space
$Y$ yields an LDP with good rate function `contractedRate f I`. -/
theorem ldp_contraction_principle {ι X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} {f : X → Y}
    (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I) (hf : Continuous f) :
    HasLDP l ε (fun i ↦ (μ i).map f) (contractedRate f I) ∧
      IsGoodRateFunction (contractedRate f I) :=
  ⟨h.map hI hf, hI.contractedRate hf⟩

/-- **Subspace LDP on effective domain**: if $\mu_i$ satisfies an LDP on $E$ with good rate
function $I$, $D \subseteq E$ is measurable with $\mu_i(D^c) = 0$ for all $i$, and $I = +\infty$
outside $D$, then the pulled-back measures $\mu_i.\mathrm{comap}\,\mathrm{Subtype.val}$ satisfy an
LDP on $D$ with good rate function $x \mapsto I(x.1)$. -/
theorem hasLDP_subspace_of_eq_top {ι E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure E} {I : E → ℝ≥0∞} {D : Set E}
    (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I) (hD : MeasurableSet D)
    (hμD : ∀ i, μ i Dᶜ = 0) (hID : ∀ x ∉ D, I x = ∞) :
    HasLDP l ε (fun i ↦ (μ i).comap Subtype.val) (fun x : D ↦ I x.1) ∧
      IsGoodRateFunction (fun x : D ↦ I x.1) := by
  have hEmb : MeasurableEmbedding (Subtype.val : D → E) := MeasurableEmbedding.subtype_coe hD
  have hLsc : LowerSemicontinuous (fun x : D ↦ I x.1) :=
    hI.lowerSemicontinuous.comp continuous_subtype_val
  have hGood : IsGoodRateFunction (fun x : D ↦ I x.1) := by
    refine ⟨hLsc, fun α hα ↦ ?_⟩
    let K : Set E := {x : E | I x ≤ α}
    have hK_comp : IsCompact K := hI.isCompact_sublevel α hα
    have hK_sub : K ⊆ D := fun x hx ↦ by
      by_contra hxD
      rw [Set.mem_ofPred_eq, hID x hxD] at hx
      exact hα (top_le_iff.mp hx)
    have himg : Subtype.val '' {y : D | I y.1 ≤ α} = K := by
      ext x
      simp only [mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right, K]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hK_sub hx, hx⟩⟩
    exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (himg ▸ hK_comp)
  have hLDP : HasLDP l ε (fun i ↦ (μ i).comap Subtype.val) (fun x : D ↦ I x.1) := by
    refine ⟨hLsc, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
    · obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hG
      have hrate : (⨅ x ∈ U, I x) ≤ ⨅ x ∈ (Subtype.val ⁻¹' U : Set D), I x.1 :=
        le_iInf₂ fun y hy ↦ biInf_le I (show y.1 ∈ U from hy)
      have hmeas (i : ι) :
          μ i U ≤ ((μ i).comap (Subtype.val : D → E)) ((Subtype.val : D → E) ⁻¹' U) := by
        obtain ⟨T, hsub, _hT_meas, hT_eq⟩ :=
          exists_measurable_superset ((μ i).comap (Subtype.val : D → E))
            ((Subtype.val : D → E) ⁻¹' U)
        rw [← hT_eq, hEmb.comap_apply]
        have hU_sub : U ⊆ (Subtype.val '' T) ∪ Dᶜ := fun x hxU ↦ by
          by_cases hxD : x ∈ D
          · exact Or.inl ⟨⟨x, hxD⟩, hsub hxU, rfl⟩
          · exact Or.inr hxD
        calc
          μ i U ≤ μ i ((Subtype.val '' T) ∪ Dᶜ) := measure_mono hU_sub
          _ ≤ μ i (Subtype.val '' T) + μ i Dᶜ := measure_union_le _ _
          _ = μ i (Subtype.val '' T) := by rw [hμD i, add_zero]
      refine (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrate)).trans
        ((h.lower_bound U hU).trans (liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)))
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas i))
        (EReal.coe_nonneg.mpr (ε i).2)
    · obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.mp hF
      have hrate : (⨅ x ∈ (Subtype.val ⁻¹' C : Set D), I x.1) ≤ ⨅ x ∈ C, I x := by
        refine le_iInf₂ fun x hxC ↦ ?_
        by_cases hxD : x ∈ D
        · exact biInf_le (fun y : D ↦ I y.1) (show (⟨x, hxD⟩ : D) ∈ Subtype.val ⁻¹' C from hxC)
        · rw [hID x hxD]
          exact le_top
      have hmeas (i : ι) :
          ((μ i).comap (Subtype.val : D → E)) ((Subtype.val : D → E) ⁻¹' C) ≤ μ i C := by
        obtain ⟨T, hsub, _hT_meas, hT_eq⟩ := exists_measurable_superset (μ i) C
        calc
          ((μ i).comap (Subtype.val : D → E)) ((Subtype.val : D → E) ⁻¹' C)
              ≤ ((μ i).comap (Subtype.val : D → E)) ((Subtype.val : D → E) ⁻¹' T) :=
            measure_mono (preimage_mono hsub)
          _ = μ i (Subtype.val '' ((Subtype.val : D → E) ⁻¹' T)) :=
            hEmb.comap_apply (μ i) ((Subtype.val : D → E) ⁻¹' T)
          _ ≤ μ i T := measure_mono (image_preimage_subset _ _)
          _ = μ i C := hT_eq
      refine (limsup_le_limsup (Eventually.of_forall fun i ↦ ?_)).trans
        ((h.upper_bound C hC).trans
          (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrate)))
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas i))
        (EReal.coe_nonneg.mpr (ε i).2)
  exact ⟨hLDP, hGood⟩

private lemma isExponentiallyTight_radius_bound {Z : Type*}
    [MetricSpace Z] [MeasurableSpace Z]
    {ε : ℕ → ℝ≥0} (M : ℝ≥0) (z₀ : Z) (μ : ℕ → Measure Z) (I : Z → ℝ≥0∞)
    (h : HasLDP atTop ε μ I) (hI : IsGoodRateFunction I) :
    ∃ R : ℝ, 0 < R ∧
      limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball z₀ R)ᶜ)) atTop <
        -((M : ℝ) : EReal) := by
  have hK_comp : IsCompact {x : Z | I x ≤ (M : ℝ≥0∞) + 1} :=
    hI.isCompact_sublevel _ (by simp)
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_ball z₀
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hsub_ball : {x : Z | I x ≤ (M : ℝ≥0∞) + 1} ⊆ Metric.ball z₀ R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hinf_ge : (M : ℝ≥0∞) + 1 ≤ ⨅ x ∈ (Metric.ball z₀ R)ᶜ, I x := by
    refine le_iInf₂ fun x hx ↦ ?_
    by_cases hle : I x ≤ (M : ℝ≥0∞) + 1
    · exact (hx (hsub_ball hle)).elim
    · exact le_of_not_ge hle
  refine ⟨R, hR_pos, ?_⟩
  refine (h.upper_bound (Metric.ball z₀ R)ᶜ Metric.isOpen_ball.isClosed_compl).trans_lt ?_
  refine (EReal.neg_le_neg_iff.mpr
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_ge)).trans_lt ?_
  have hcoe : ((((M : ℝ≥0∞) + 1 : ℝ≥0∞)) : EReal) = (((M : ℝ) + 1 : ℝ) : EReal) := by
    norm_cast
  rw [hcoe, ← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
  linarith

private lemma isExponentiallyTight_prod_proper {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [Nonempty X]
    [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [Nonempty Y]
    {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    {μ₁ : ℕ → Measure X} {μ₂ : ℕ → Measure Y}
    [∀ n, IsProbabilityMeasure (μ₁ n)] [∀ n, IsProbabilityMeasure (μ₂ n)]
    {I₁ : X → ℝ≥0∞} {I₂ : Y → ℝ≥0∞}
    (h₁ : HasLDP atTop ε μ₁ I₁) (hI₁ : IsGoodRateFunction I₁)
    (h₂ : HasLDP atTop ε μ₂ I₂) (hI₂ : IsGoodRateFunction I₂) :
    IsExponentiallyTight atTop ε (fun n ↦ (μ₁ n).prod (μ₂ n)) := by
  rw [isExponentiallyTight_def]
  intro M
  let x₀ : X := Classical.arbitrary X
  let y₀ : Y := Classical.arbitrary Y
  obtain ⟨R₁, _, hR₁⟩ := isExponentiallyTight_radius_bound M x₀ μ₁ I₁ h₁ hI₁
  obtain ⟨R₂, _, hR₂⟩ := isExponentiallyTight_radius_bound M y₀ μ₂ I₂ h₂ hI₂
  let K : Set (X × Y) := Metric.closedBall x₀ R₁ ×ˢ Metric.closedBall y₀ R₂
  refine ⟨K, (isCompact_closedBall x₀ R₁).prod (isCompact_closedBall y₀ R₂), ?_⟩
  let F₁ : Set X := (Metric.ball x₀ R₁)ᶜ
  let F₂ : Set Y := (Metric.ball y₀ R₂)ᶜ
  have hKc_sub : Kᶜ ⊆ (F₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ F₂) := by
    rintro ⟨x, y⟩ hxy
    simp only [K, mem_compl_iff, mem_prod, not_and_or] at hxy
    rcases hxy with hx | hy
    · exact Or.inl ⟨fun hxb ↦ hx (Metric.ball_subset_closedBall hxb), trivial⟩
    · exact Or.inr ⟨trivial, fun hyb ↦ hy (Metric.ball_subset_closedBall hyb)⟩
  have hmeas_le (n : ℕ) : ((μ₁ n).prod (μ₂ n)) Kᶜ ≤ μ₁ n F₁ + μ₂ n F₂ := by
    calc
      ((μ₁ n).prod (μ₂ n)) Kᶜ
          ≤ ((μ₁ n).prod (μ₂ n)) ((F₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ F₂)) :=
        measure_mono hKc_sub
      _ ≤ ((μ₁ n).prod (μ₂ n)) (F₁ ×ˢ Set.univ) + ((μ₁ n).prod (μ₂ n)) (Set.univ ×ˢ F₂) :=
        measure_union_le _ _
      _ = μ₁ n F₁ * μ₂ n Set.univ + μ₁ n Set.univ * μ₂ n F₂ := by
        rw [Measure.prod_prod, Measure.prod_prod]
      _ = μ₁ n F₁ + μ₂ n F₂ := by simp [measure_univ]
  have hsup_le :
      limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (((μ₁ n).prod (μ₂ n)) Kᶜ)) atTop ≤
        max (limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ₁ n F₁)) atTop)
            (limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ₂ n F₂)) atTop) :=
    (limsup_le_limsup (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_le n))
        (EReal.coe_nonneg.mpr (ε n).2))).trans_eq (limsup_mul_log_add hε _ _)
  exact hsup_le.trans_lt (max_lt hR₁ hR₂)

private lemma exists_closedBall_rate_bound_single {Z : Type*} [MetricSpace Z]
    {I : Z → ℝ≥0∞} (hI : LowerSemicontinuous I) (x : Z) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < I x) :
    ∃ r > 0, (u : ℝ≥0∞) ≤ ⨅ z ∈ Metric.closedBall x r, I z := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hI.isOpen_preimage (u : ℝ≥0∞)) x hu
  refine ⟨δ / 2, half_pos hδ, le_iInf₂ fun z hz ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball x δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ) hz
  exact (hball hz_ball).le

private lemma exists_closedBall_rate_bounds {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {I₁ : X → ℝ≥0∞} {I₂ : Y → ℝ≥0∞}
    (hI₁ : LowerSemicontinuous I₁) (hI₂ : LowerSemicontinuous I₂)
    {α : ℝ} (hα : 0 < α) {q : X × Y} (hq : ENNReal.ofReal α < I₁ q.1 + I₂ q.2) :
    ∃ (r₁ r₂ : ℝ) (u₁ u₂ : ℝ≥0),
      0 < r₁ ∧ 0 < r₂ ∧ α ≤ (u₁ : ℝ) + (u₂ : ℝ) ∧
      ((u₁ : ℝ≥0∞) ≤ ⨅ x ∈ Metric.closedBall q.1 r₁, I₁ x) ∧
      ((u₂ : ℝ≥0∞) ≤ ⨅ y ∈ Metric.closedBall q.2 r₂, I₂ y) := by
  rcases eq_top_or_lt_top (I₁ q.1) with h1_top | h1_lt
  · let u₁ : ℝ≥0 := ⟨α, hα.le⟩
    obtain ⟨r₁, hr₁, hb₁⟩ :=
      exists_closedBall_rate_bound_single hI₁ q.1 (h1_top ▸ ENNReal.coe_lt_top)
    refine ⟨r₁, 1, u₁, 0, hr₁, zero_lt_one, ?_, hb₁, bot_le⟩
    dsimp only [u₁]; change α ≤ α + 0; linarith
  rcases eq_top_or_lt_top (I₂ q.2) with h2_top | h2_lt
  · let u₂ : ℝ≥0 := ⟨α, hα.le⟩
    obtain ⟨r₂, hr₂, hb₂⟩ :=
      exists_closedBall_rate_bound_single hI₂ q.2 (h2_top ▸ ENNReal.coe_lt_top)
    refine ⟨1, r₂, 0, u₂, zero_lt_one, hr₂, ?_, bot_le, hb₂⟩
    dsimp only [u₂]; change α ≤ 0 + α; linarith
  lift I₁ q.1 to ℝ≥0 using h1_lt.ne with a ha
  lift I₂ q.2 to ℝ≥0 using h2_lt.ne with b hb
  have hab : α < (a : ℝ) + (b : ℝ) := by
    have h1 : ENNReal.ofReal α < ((a + b : ℝ≥0) : ℝ≥0∞) := by
      simpa only [ENNReal.coe_add] using hq
    exact (ENNReal.ofReal_lt_coe_iff hα.le).mp h1
  rcases eq_or_lt_of_le a.coe_nonneg with ha0 | ha_pos
  · have hb_gt : α < (b : ℝ) := by linarith
    let u₂ : ℝ≥0 := ⟨α, hα.le⟩
    have hu₂_lt : (u₂ : ℝ≥0∞) < I₂ q.2 :=
      hb.symm ▸ ENNReal.coe_lt_coe.mpr (by exact_mod_cast hb_gt)
    obtain ⟨r₂, hr₂, hb₂⟩ := exists_closedBall_rate_bound_single hI₂ q.2 hu₂_lt
    refine ⟨1, r₂, 0, u₂, zero_lt_one, hr₂, ?_, bot_le, hb₂⟩
    dsimp only [u₂]; change α ≤ 0 + α; linarith
  rcases eq_or_lt_of_le b.coe_nonneg with hb0 | hb_pos
  · have ha_gt : α < (a : ℝ) := by linarith
    let u₁ : ℝ≥0 := ⟨α, hα.le⟩
    have hu₁_lt : (u₁ : ℝ≥0∞) < I₁ q.1 :=
      ha.symm ▸ ENNReal.coe_lt_coe.mpr (by exact_mod_cast ha_gt)
    obtain ⟨r₁, hr₁, hb₁⟩ := exists_closedBall_rate_bound_single hI₁ q.1 hu₁_lt
    refine ⟨r₁, 1, u₁, 0, hr₁, zero_lt_one, ?_, hb₁, bot_le⟩
    dsimp only [u₁]; change α ≤ α + 0; linarith
  let δ : ℝ := ((a : ℝ) + (b : ℝ) - α) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let u₁ : ℝ≥0 := ⟨max 0 ((a : ℝ) - δ), le_max_left _ _⟩
  let u₂ : ℝ≥0 := ⟨max 0 ((b : ℝ) - δ), le_max_left _ _⟩
  have hu₁_lt : (u₁ : ℝ≥0∞) < I₁ q.1 := by
    rw [← ha, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; dsimp only [u₁]
    exact max_lt ha_pos (by linarith)
  have hu₂_lt : (u₂ : ℝ≥0∞) < I₂ q.2 := by
    rw [← hb, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; dsimp only [u₂]
    exact max_lt hb_pos (by linarith)
  obtain ⟨r₁, hr₁, hb₁⟩ := exists_closedBall_rate_bound_single hI₁ q.1 hu₁_lt
  obtain ⟨r₂, hr₂, hb₂⟩ := exists_closedBall_rate_bound_single hI₂ q.2 hu₂_lt
  refine ⟨r₁, r₂, u₁, u₂, hr₁, hr₂, ?_, hb₁, hb₂⟩
  dsimp only [u₁, u₂, δ]
  change α ≤ max 0 ((a : ℝ) - ((a : ℝ) + (b : ℝ) - α) / 2) +
    max 0 ((b : ℝ) - ((a : ℝ) + (b : ℝ) - α) / 2)
  linarith [le_max_right (0 : ℝ) ((a : ℝ) - ((a : ℝ) + (b : ℝ) - α) / 2),
    le_max_right (0 : ℝ) ((b : ℝ) - ((a : ℝ) + (b : ℝ) - α) / 2)]

private lemma limsup_mul_log_nonpos {Z : Type*} [MeasurableSpace Z]
    {ε : ℕ → ℝ≥0} (ν : ℕ → Measure Z) [∀ n, IsProbabilityMeasure (ν n)] (S : Set Z) :
    limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (ν n S)) atTop ≤ 0 :=
  limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
    mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (ε n).2)
      (ENNReal.log_le_zero_iff.mpr prob_le_one))

/-- **Independent product LDP on proper metric spaces** (Section 5.1, Proof of Theorem
`ThmLDPpgeq2`): if sequences $(X_n)$ and $(Y_n)$ in nonempty proper Borel metric spaces $X$ and
$Y$ satisfy LDPs at speed $\varepsilon_n \to 0$ with good rate functions $I_1$ and $I_2$, and
$X_n$ and $Y_n$ are independent for each $n$, then $(X_n, Y_n)$ satisfies an LDP on $X \times Y$
with speed $\varepsilon_n$ and good rate function $(z_1, z_2) \mapsto I_1(z_1) + I_2(z_2)$. -/
theorem hasLDP_prod_of_indepFun_proper {X Y Ω : Type*}
    [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [Nonempty X]
    [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [Nonempty Y]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    {Xrv : ℕ → Ω → X} {Yrv : ℕ → Ω → Y} {I₁ : X → ℝ≥0∞} {I₂ : Y → ℝ≥0∞}
    (hX : ∀ n, AEMeasurable (Xrv n) P) (hY : ∀ n, AEMeasurable (Yrv n) P)
    (hindep : ∀ n, IndepFun (Xrv n) (Yrv n) P)
    (h₁ : HasLDP atTop ε (fun n ↦ P.map (Xrv n)) I₁) (hI₁ : IsGoodRateFunction I₁)
    (h₂ : HasLDP atTop ε (fun n ↦ P.map (Yrv n)) I₂) (hI₂ : IsGoodRateFunction I₂) :
    HasLDP atTop ε (fun n ↦ P.map (fun ω ↦ (Xrv n ω, Yrv n ω)))
        (fun q : X × Y ↦ I₁ q.1 + I₂ q.2) ∧
      IsGoodRateFunction (fun q : X × Y ↦ I₁ q.1 + I₂ q.2) := by
  let μ₁ : ℕ → Measure X := fun n ↦ P.map (Xrv n)
  let μ₂ : ℕ → Measure Y := fun n ↦ P.map (Yrv n)
  let I_prod : X × Y → ℝ≥0∞ := fun q ↦ I₁ q.1 + I₂ q.2
  have hprob₁ (n : ℕ) : IsProbabilityMeasure (μ₁ n) :=
    (Measure.isProbabilityMeasure_map_iff (hX n)).mpr inferInstance
  have hprob₂ (n : ℕ) : IsProbabilityMeasure (μ₂ n) :=
    (Measure.isProbabilityMeasure_map_iff (hY n)).mpr inferInstance
  have hprod_eq (n : ℕ) : P.map (fun ω ↦ (Xrv n ω, Yrv n ω)) = (μ₁ n).prod (μ₂ n) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX n) (hY n)).mp (hindep n)
  have hLsc : LowerSemicontinuous I_prod :=
    (hI₁.lowerSemicontinuous.comp continuous_fst).add
      (hI₂.lowerSemicontinuous.comp continuous_snd)
  have hWeak : HasWeakLDP atTop ε (fun n ↦ (μ₁ n).prod (μ₂ n)) I_prod := by
    refine ⟨hLsc, fun G hG ↦ ?_, fun K hK ↦ ?_⟩
    · rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
      refine le_iInf fun q ↦ ?_
      rw [EReal.coe_ennreal_iInf]
      refine le_iInf fun hqG ↦ EReal.neg_le.mp ?_
      rcases eq_top_or_lt_top (I₁ q.1) with h1_top | _
      · simp [I_prod, h1_top]
      rcases eq_top_or_lt_top (I₂ q.2) with h2_top | _
      · simp [I_prod, h2_top]
      obtain ⟨U, V, hU, hV, hq1, hq2, hUV⟩ := isOpen_prod_iff.mp hG q.1 q.2 hqG
      have hrate1 : -(I₁ q.1 : EReal) ≤
          liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ₁ n U)) atTop :=
        (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (biInf_le I₁ hq1))).trans (h₁.lower_bound U hU)
      have hrate2 : -(I₂ q.2 : EReal) ≤
          liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ₂ n V)) atTop :=
        (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (biInf_le I₂ hq2))).trans (h₂.lower_bound V hV)
      have hsum_eq : -(I_prod q : EReal) = -(I₁ q.1 : EReal) + -(I₂ q.2 : EReal) := by
        dsimp only [I_prod]
        rw [EReal.coe_ennreal_add, EReal.neg_add (.inl (EReal.coe_ennreal_ne_bot _))
          (.inr (EReal.coe_ennreal_ne_bot _)), sub_eq_add_neg]
      rw [hsum_eq]
      refine (add_le_add hrate1 hrate2).trans (EReal.le_liminf_add.trans (liminf_le_liminf ?_))
      refine Eventually.of_forall fun n ↦ ?_
      dsimp only [Pi.add_apply]
      have he : (0 : EReal) ≤ ((ε n : ℝ) : EReal) := EReal.coe_nonneg.mpr (ε n).2
      rw [← EReal.left_distrib_of_nonneg_of_ne_top he (EReal.coe_ne_top _) _ _,
        ← ENNReal.log_mul_add, ← Measure.prod_prod]
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hUV)) he
    · rcases K.eq_empty_or_nonempty with rfl | hKne
      · simpa using h₁.upper_bound ∅ isClosed_empty
      refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
      rcases le_or_gt 0 z with hz0 | hzneg
      · exact (limsup_mul_log_nonpos (fun n ↦ (μ₁ n).prod (μ₂ n)) K).trans
          (EReal.coe_nonneg.mpr hz0)
      · let α : ℝ := -z
        have hα : 0 < α := neg_pos.mpr hzneg
        have hα_lt : ENNReal.ofReal α < sInf (I_prod '' K) := by
          rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hα.le]
          exact EReal.neg_lt_neg_iff.mp (by simpa [α, EReal.coe_neg] using hz)
        have hex (q : X × Y) (hq : q ∈ K) :
            ∃ (r₁ r₂ : ℝ) (u₁ u₂ : ℝ≥0),
              0 < r₁ ∧ 0 < r₂ ∧ α ≤ (u₁ : ℝ) + (u₂ : ℝ) ∧
              ((u₁ : ℝ≥0∞) ≤ ⨅ x ∈ Metric.closedBall q.1 r₁, I₁ x) ∧
              ((u₂ : ℝ≥0∞) ≤ ⨅ y ∈ Metric.closedBall q.2 r₂, I₂ y) :=
          exists_closedBall_rate_bounds hI₁.lowerSemicontinuous hI₂.lowerSemicontinuous hα
            (hα_lt.trans_le (sInf_le (mem_image_of_mem I_prod hq)))
        classical
        choose r₁ r₂ u₁ u₂ hr₁ hr₂ hu_sum hb₁ hb₂ using hex
        let W (q : X × Y) : Set (X × Y) :=
          if hq : q ∈ K then
            Metric.ball q.1 (r₁ q hq) ×ˢ Metric.ball q.2 (r₂ q hq)
          else ∅
        have hW_open (q : X × Y) : IsOpen (W q) := by
          dsimp only [W]
          split_ifs
          · exact Metric.isOpen_ball.prod Metric.isOpen_ball
          · exact isOpen_empty
        obtain ⟨t, htK, ht_fin, ht_cover⟩ := hK.elim_finite_subcover_image
          (fun q _ ↦ hW_open q) fun q hq ↦ mem_biUnion hq (by
            simp only [W, dite_eq_left hq, mem_prod, Metric.mem_ball, dist_self]
            exact ⟨hr₁ q hq, hr₂ q hq⟩)
        have ht_ne : ht_fin.toFinset.Nonempty := by
          obtain ⟨q₀, hq₀⟩ := hKne
          obtain ⟨q, hqt, _hqW⟩ := mem_iUnion₂.mp (ht_cover hq₀)
          exact ⟨q, ht_fin.mem_toFinset.mpr hqt⟩
        let F (q : X × Y) : Set (X × Y) :=
          if hq : q ∈ K then
            Metric.closedBall q.1 (r₁ q hq) ×ˢ Metric.closedBall q.2 (r₂ q hq)
          else ∅
        have hK_sub_F : K ⊆ ⋃ q ∈ ht_fin.toFinset, F q := by
          intro q hq
          obtain ⟨q', hq't, hqW⟩ := mem_iUnion₂.mp (ht_cover hq)
          have hq'K : q' ∈ K := htK hq't
          refine mem_biUnion (ht_fin.mem_toFinset.mpr hq't) ?_
          simp only [W, F, dite_eq_left hq'K, mem_prod] at hqW ⊢
          exact ⟨Metric.ball_subset_closedBall hqW.1, Metric.ball_subset_closedBall hqW.2⟩
        have hbi := limsup_mul_log_measure_biUnion_finset_of_nonempty hε
          (fun n ↦ (μ₁ n).prod (μ₂ n)) ht_ne F
        refine (limsup_le_limsup (Eventually.of_forall fun n ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hK_sub_F))
            (EReal.coe_nonneg.mpr (ε n).2))).trans (hbi.le.trans (Finset.sup_le fun q hq ↦ ?_))
        have hqK : q ∈ K := htK (ht_fin.mem_toFinset.mp hq)
        let F₁q : Set X := Metric.closedBall q.1 (r₁ q hqK)
        let F₂q : Set Y := Metric.closedBall q.2 (r₂ q hqK)
        have hFq_eq : F q = F₁q ×ˢ F₂q := by simp [F, F₁q, F₂q, dite_eq_left hqK]
        have hsplit (n : ℕ) :
            ((ε n : ℝ) : EReal) * ENNReal.log (((μ₁ n).prod (μ₂ n)) (F q)) =
              ((ε n : ℝ) : EReal) * ENNReal.log (μ₁ n F₁q) +
                ((ε n : ℝ) : EReal) * ENNReal.log (μ₂ n F₂q) := by
          have he : (0 : EReal) ≤ ((ε n : ℝ) : EReal) := EReal.coe_nonneg.mpr (ε n).2
          rw [hFq_eq, Measure.prod_prod, ENNReal.log_mul_add,
            EReal.left_distrib_of_nonneg_of_ne_top he (EReal.coe_ne_top _)]
        simp_rw [hsplit]
        have hadd_le :
            limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ₁ n F₁q) +
              ((ε n : ℝ) : EReal) * ENNReal.log (μ₂ n F₂q)) atTop ≤
            limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ₁ n F₁q)) atTop +
              limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ₂ n F₂q)) atTop :=
          EReal.limsup_add_le
            (.inr (ne_top_of_le_ne_top EReal.zero_ne_top (limsup_mul_log_nonpos μ₂ F₂q)))
            (.inl (ne_top_of_le_ne_top EReal.zero_ne_top (limsup_mul_log_nonpos μ₁ F₁q)))
        have hb1_le :
            limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ₁ n F₁q)) atTop ≤
              -(((u₁ q hqK : ℝ)) : EReal) :=
          (h₁.upper_bound F₁q Metric.isClosed_closedBall).trans
            (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hb₁ q hqK)))
        have hb2_le :
            limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ₂ n F₂q)) atTop ≤
              -(((u₂ q hqK : ℝ)) : EReal) :=
          (h₂.upper_bound F₂q Metric.isClosed_closedBall).trans
            (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hb₂ q hqK)))
        refine hadd_le.trans ((add_le_add hb1_le hb2_le).trans ?_)
        rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hsum_q := hu_sum q hqK
        dsimp only [α] at hsum_q
        linarith
  have hTight : IsExponentiallyTight atTop ε (fun n ↦ (μ₁ n).prod (μ₂ n)) :=
    isExponentiallyTight_prod_proper hε h₁ hI₁ h₂ hI₂
  simp_rw [hprod_eq]
  exact ⟨hWeak.hasLDP_of_isExponentiallyTight hε hTight,
    hWeak.isGoodRateFunction_of_isExponentiallyTight hTight⟩

/-- **Independent product LDP** (Section 5.1, Proof of Theorem `ThmLDPpgeq2`): if real sequences
$(X_n)$ and $(Y_n)$ satisfy LDPs at speed $\varepsilon_n \to 0$ with good rate functions $I_1$ and
$I_2$, and $X_n$ and $Y_n$ are independent for each $n$, then $(X_n, Y_n)$ satisfies an LDP on
$\mathbb{R}^2$ with speed $\varepsilon_n$ and good rate function $(z_1, z_2) \mapsto I_1(z_1) +
I_2(z_2)$. -/
theorem hasLDP_prod_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    {X Y : ℕ → Ω → ℝ} {I₁ I₂ : ℝ → ℝ≥0∞}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P)
    (hindep : ∀ n, IndepFun (X n) (Y n) P)
    (h₁ : HasLDP atTop ε (fun n ↦ P.map (X n)) I₁) (hI₁ : IsGoodRateFunction I₁)
    (h₂ : HasLDP atTop ε (fun n ↦ P.map (Y n)) I₂) (hI₂ : IsGoodRateFunction I₂) :
    HasLDP atTop ε (fun n ↦ P.map (fun ω ↦ (X n ω, Y n ω)))
        (fun q : ℝ × ℝ ↦ I₁ q.1 + I₂ q.2) ∧
      IsGoodRateFunction (fun q : ℝ × ℝ ↦ I₁ q.1 + I₂ q.2) :=
  hasLDP_prod_of_indepFun_proper hε hX hY hindep h₁ hI₁ h₂ hI₂

end LargeDeviations

end Papers.arxiv_2512_24367
