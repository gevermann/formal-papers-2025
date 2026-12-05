module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Welker, Lorenz Kuger, Tim Roith,
   Berthy Feng, Martin Burger, Timo Gerkmann, Henry Chapman, "Position-Blind Ptychography:
   Viability of image reconstruction via data-driven variational inference", arXiv:2509.25269
   (v1), https://arxiv.org/abs/2509.25269v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AlternatingMinimization.Basic
public import PaperLib.Optimization.FirstOrder.AlternatingMinimization.Composite
public import Papers.arxiv_2509_25269.VariationalRegularizers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Position-Blind Ptychography: Convergence Analysis of Alternating Variational Inference

Formalization (under standard Lean axioms) of Section 3.3 (`sections/3_01_cvg_analysis.tex`)
of `arXiv:2509.25269v1`:

## Source correspondence
* `sections/3_01_cvg_analysis.tex` L38--45: objective splitting (`viSplitObj`,
  `viSplitObj_eq_meanFieldParamObj_sub_logNorm`).
* **Assumption 3.1** (`ass:Lstandard`, L7--9) and **Assumption 3.2** (`ass:uminc`, L13--15):
  `IsStandardAMObj`, `HasUniqueCoordMins`.
* **Lemma 3.3** (L19--32; Tseng 2001, Thm. 4.1): `am_tseng_cluster_point_stationarity`,
  `viSplit_tseng_cluster_stationarity`.
* **Assumption 3.4** (L50--52): proper, convex, closed-sublevel variational regularizers (`F₂`,
  `F₃`).
* **Lemma 3.5** (L70--82): `gaussianEntropy_strictConcave_and_neg_convex` (repaired from convexity
  to strict concavity of `H`, and complex prefactor repaired in `VariationalBayes.lean`).
* **Lemma 3.6** (`lem:prior-log-concavity`, L86--92): `challisBarber_F2_F3_convexOn_of_logConcave`.
* **Lemma 3.7** (L96--102): `posLogBarrier_prior_logConcave` (and `VariationalRegularizers.lean`
  `posLogBarrier_gaussian_lintegral_eq_top` showing bare compactly-supported log-concave priors
  violate Gaussian variational properness).
* **Lemma 3.8** (L106--108; Beck 2015, Lem. 3.3): `viComposite_beck_stationarity`,
  `viGaussian_logConcave_beck_stationarity` (general positive log-concave image and position
  potentials with quadratic growth), `ptycho_huberTV_posVar_beck_stationarity`, and
  `ptycho_huberTV_logBarrier_beck_stationarity`.
* **Joint intended-domain witness**: `ptycho_convergence_intended_domain_witness` on a non-constant
  `2 × 2` complex object, `4 × 4` non-constant probe, and `K = 2` distinct interior positions.
-/

@[expose] public section

namespace Papers.arxiv_2509_25269

open Filter MeasureTheory PaperLib ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Splitting of the VI Objective and Tseng (2001, Theorem 4.1) Stationarity -/

section SplittingAndTseng

/-- Split two-block variational Bayes objective
$\mathcal{L}(\chi, \rho) = \mathcal{F}_1(\chi, \rho) + \mathcal{F}_2(\chi) + \mathcal{F}_3(\rho)$
(`sections/3_01_cvg_analysis.tex`). -/
def viSplitObj {E₁ E₂ : Type*} (F₁ : E₁ → E₂ → ℝ) (F₂ : E₁ → ℝ) (F₃ : E₂ → ℝ)
    (χ : E₁) (ρ : E₂) : ℝ :=
  F₁ χ ρ + F₂ χ + F₃ ρ

theorem viSplitObj_def {E₁ E₂ : Type*} (F₁ : E₁ → E₂ → ℝ) (F₂ : E₁ → ℝ) (F₃ : E₂ → ℝ)
    (χ : E₁) (ρ : E₂) :
    viSplitObj F₁ F₂ F₃ χ ρ = F₁ χ ρ + F₂ χ + F₃ ρ :=
  rfl

private lemma neg_coe_sub_add_coe_ne_bot_ne_top {a b c : ℝ} {x : EReal}
    (h : ((a : ℝ) : EReal) = -((b : ℝ) : EReal) - x + ((c : ℝ) : EReal)) :
    x ≠ ⊥ ∧ x ≠ ⊤ := by
  refine ⟨fun hb ↦ ?_, fun ht ↦ ?_⟩
  · rw [hb, ← EReal.coe_neg, EReal.coe_sub_bot, EReal.top_add_coe] at h
    exact EReal.coe_ne_top _ h
  · rw [ht, EReal.sub_top, EReal.bot_add] at h
    exact EReal.coe_ne_bot _ h

/-- Bridge from `meanFieldParamObj` to the three-term splitting
$\mathcal{L}(\chi, \rho) = \mathcal{F}_1 + \mathcal{F}_2 + \mathcal{F}_3$
for tilted prior densities `p_img = m_x.tilted logPriorX` and `p_pos = m_r.tilted logPriorR`. -/
theorem viSplitObj_eq_meanFieldParamObj_sub_logNorm {X R E₁ E₂ : Type*}
    [MeasurableSpace X] [MeasurableSpace R]
    {m_x : Measure X} {m_r : Measure R} [NeZero m_x] [NeZero m_r]
    (qImg : E₁ → Measure X) (qPos : E₂ → Measure R)
    [∀ χ, IsProbabilityMeasure (qImg χ)] [∀ ρ, IsProbabilityMeasure (qPos ρ)]
    {logPriorX : X → ℝ} {logPriorR : R → ℝ} (nll : X × R → ℝ)
    (hexpX : Integrable (fun x ↦ Real.exp (logPriorX x)) m_x)
    (hexpR : Integrable (fun r ↦ Real.exp (logPriorR r)) m_r)
    (χ : E₁) (ρ : E₂)
    (hiX : Integrable logPriorX (qImg χ)) (hiR : Integrable logPriorR (qPos ρ))
    (hklX : klDiv (qImg χ) (m_x.tilted logPriorX) ≠ ∞)
    (hklR : klDiv (qPos ρ) (m_r.tilted logPriorR) ≠ ∞) :
    ((meanFieldParamObj qImg qPos (m_x.tilted logPriorX) (m_r.tilted logPriorR) nll χ ρ : ℝ) :
        EReal) =
      ((meanFieldF1 nll (qImg χ) (qPos ρ) : ℝ) : EReal) +
        (-((∫ x, logPriorX x ∂(qImg χ) : ℝ) : EReal) - relDiffEntropy m_x (qImg χ)) +
        (-((∫ r, logPriorR r ∂(qPos ρ) : ℝ) : EReal) - relDiffEntropy m_r (qPos ρ)) +
        ((Real.log (∫ x, Real.exp (logPriorX x) ∂m_x) +
          Real.log (∫ r, Real.exp (logPriorR r) ∂m_r) : ℝ) : EReal) := by
  have hx := klDiv_bayesPosterior_eq_viNegElbo (m := m_x) (q := qImg χ) (nll := 0)
    hexpX hiX (integrable_zero _ _ _) aemeasurable_const (fun _ ↦ le_rfl)
  have hr := klDiv_bayesPosterior_eq_viNegElbo (m := m_r) (q := qPos ρ) (nll := 0)
    hexpR hiR (integrable_zero _ _ _) aemeasurable_const (fun _ ↦ le_rfl)
  have hpx : bayesPosterior (m_x.tilted logPriorX) (0 : X → ℝ) = m_x.tilted logPriorX := by
    rw [bayesPosterior_def]; simp
  have hpr : bayesPosterior (m_r.tilted logPriorR) (0 : R → ℝ) = m_r.tilted logPriorR := by
    rw [bayesPosterior_def]; simp
  have _ := isProbabilityMeasure_tilted hexpX
  have _ := isProbabilityMeasure_tilted hexpR
  have hzX : bayesEvidence (m_x.tilted logPriorX) (0 : X → ℝ) = 1 := by
    rw [bayesEvidence_def]; simp
  have hzR : bayesEvidence (m_r.tilted logPriorR) (0 : R → ℝ) = 1 := by
    rw [bayesEvidence_def]; simp
  rw [hpx, hzX, Real.log_one, add_zero, viNegElbo_def] at hx
  rw [hpr, hzR, Real.log_one, add_zero, viNegElbo_def] at hr
  simp only [Pi.zero_apply, integral_zero, EReal.coe_zero, zero_sub] at hx hr
  have hx_coe : (klDiv (qImg χ) (m_x.tilted logPriorX) : EReal) =
      ((meanFieldKLTerm (m_x.tilted logPriorX) (qImg χ) : ℝ) : EReal) := by
    rw [meanFieldKLTerm_def, ← EReal.coe_ennreal_toReal hklX]
  have hr_coe : (klDiv (qPos ρ) (m_r.tilted logPriorR) : EReal) =
      ((meanFieldKLTerm (m_r.tilted logPriorR) (qPos ρ) : ℝ) : EReal) := by
    rw [meanFieldKLTerm_def, ← EReal.coe_ennreal_toReal hklR]
  rw [hx_coe] at hx
  rw [hr_coe] at hr
  rw [meanFieldParamObj_def, meanFieldObj_def, EReal.coe_add, EReal.coe_add, hx, hr]
  obtain ⟨hrelX_nb, hrelX_nt⟩ := neg_coe_sub_add_coe_ne_bot_ne_top hx
  obtain ⟨hrelR_nb, hrelR_nt⟩ := neg_coe_sub_add_coe_ne_bot_ne_top hr
  lift relDiffEntropy m_x (qImg χ) to ℝ using ⟨hrelX_nt, hrelX_nb⟩ with eX
  lift relDiffEntropy m_r (qPos ρ) to ℝ using ⟨hrelR_nt, hrelR_nb⟩ with eR
  norm_cast
  ring

/-- Joint continuity and compact sublevel sets for a real-valued two-block objective `L`
(`ass:Lstandard`). -/
def IsStandardAMObj {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    (L : E₁ → E₂ → ℝ) : Prop :=
  Continuous (Function.uncurry L) ∧ ∀ α : ℝ, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α }

@[simp] theorem isStandardAMObj_iff {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    (L : E₁ → E₂ → ℝ) :
    IsStandardAMObj L ↔
      Continuous (Function.uncurry L) ∧ ∀ α : ℝ, IsCompact { p : E₁ × E₂ | L p.1 p.2 ≤ α } :=
  Iff.rfl

/-- Uniqueness of coordinatewise global minimizers along every slice (`ass:uminc`). -/
def HasUniqueCoordMins {E₁ E₂ : Type*} (L : E₁ → E₂ → ℝ) : Prop :=
  (∀ v : E₂, ∃! u : E₁, IsMinOn (fun z ↦ L z v) Set.univ u) ∧
    (∀ u : E₁, ∃! v : E₂, IsMinOn (fun z ↦ L u z) Set.univ v)

@[simp] theorem hasUniqueCoordMins_iff {E₁ E₂ : Type*} (L : E₁ → E₂ → ℝ) :
    HasUniqueCoordMins L ↔
      (∀ v : E₂, ∃! u : E₁, IsMinOn (fun z ↦ L z v) Set.univ u) ∧
        (∀ u : E₁, ∃! v : E₂, IsMinOn (fun z ↦ L u z) Set.univ v) :=
  Iff.rfl

/-- Under `IsStandardAMObj` and `HasUniqueCoordMins`, a two-block alternating minimization
sequence descends monotonically, admits at least one cluster point, every cluster point
`(χ_star, ρ_star)` is a coordinatewise global minimizer, and whenever `L` is differentiable at
`(χ_star, ρ_star)` its joint Fréchet derivative, Hilbert product gradient, and partial gradients
vanish (Tseng 2001, Thm. 4.1). -/
theorem am_tseng_cluster_point_stationarity {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {L : H₁ → H₂ → ℝ} {χ : ℕ → H₁} {ρ : ℕ → H₂}
    (hstd : IsStandardAMObj L) (huniq : HasUniqueCoordMins L)
    (hseq : Optimization.IsTwoBlockAltMinSeq L χ ρ) :
    Antitone (fun k ↦ L (χ k) (ρ k)) ∧
      (∃ (χ_star : H₁) (ρ_star : H₂),
        MapClusterPt (χ_star, ρ_star) Filter.atTop (fun k ↦ (χ k, ρ k))) ∧
      ∀ (χ_star : H₁) (ρ_star : H₂),
        MapClusterPt (χ_star, ρ_star) Filter.atTop (fun k ↦ (χ k, ρ k)) →
          IsMinOn (fun u ↦ L u ρ_star) Set.univ χ_star ∧
          IsMinOn (fun v ↦ L χ_star v) Set.univ ρ_star ∧
          (DifferentiableAt ℝ (Function.uncurry L) (χ_star, ρ_star) →
            fderiv ℝ (Function.uncurry L) (χ_star, ρ_star) = 0 ∧
            gradient (Function.uncurry L ∘ WithLp.ofLp) (WithLp.toLp 2 (χ_star, ρ_star)) = 0 ∧
            gradient (fun u ↦ L u ρ_star) χ_star = 0 ∧
            gradient (fun v ↦ L χ_star v) ρ_star = 0) := by
  refine ⟨hseq.antitone, hseq.exists_mapClusterPt_of_isCompact_sublevel hstd.2, ?_⟩
  intro χ_star ρ_star hclust
  have hmin := hseq.isMinOn_of_mapClusterPt_of_unique hstd.1 hstd.2 huniq.1 huniq.2 hclust
  refine ⟨hmin.1, hmin.2, fun hdiff ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact hseq.fderiv_eq_zero_of_mapClusterPt_of_unique hstd.1 hstd.2 huniq.1 huniq.2 hclust hdiff
  · exact hseq.gradient_eq_zero_of_mapClusterPt_of_unique hstd.1 hstd.2 huniq.1 huniq.2 hclust hdiff
  · have hd₁ : DifferentiableAt ℝ (fun u : H₁ ↦ (u, ρ_star)) χ_star :=
      differentiableAt_id.prodMk (differentiableAt_const ρ_star)
    exact hseq.gradient_fst_eq_zero_of_mapClusterPt_of_unique hstd.1 hstd.2 huniq.1 huniq.2 hclust
      (by simpa [Function.comp_def] using DifferentiableAt.comp χ_star hdiff hd₁)
  · have hd₂ : DifferentiableAt ℝ (fun v : H₂ ↦ (χ_star, v)) ρ_star :=
      (differentiableAt_const χ_star).prodMk differentiableAt_id
    exact hseq.gradient_snd_eq_zero_of_mapClusterPt_of_unique hstd.1 hstd.2 huniq.1 huniq.2 hclust
      (by simpa [Function.comp_def] using DifferentiableAt.comp ρ_star hdiff hd₂)

/-- Specialization of `am_tseng_cluster_point_stationarity` to `viSplitObj F₁ F₂ F₃`. -/
theorem viSplit_tseng_cluster_stationarity {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {F₁ : H₁ → H₂ → ℝ} {F₂ : H₁ → ℝ} {F₃ : H₂ → ℝ} {χ : ℕ → H₁} {ρ : ℕ → H₂}
    (hstd : IsStandardAMObj (viSplitObj F₁ F₂ F₃))
    (huniq : HasUniqueCoordMins (viSplitObj F₁ F₂ F₃))
    (hseq : Optimization.IsTwoBlockAltMinSeq (viSplitObj F₁ F₂ F₃) χ ρ) :
    ∀ (χ_star : H₁) (ρ_star : H₂),
      MapClusterPt (χ_star, ρ_star) Filter.atTop (fun k ↦ (χ k, ρ k)) →
        IsMinOn (fun u ↦ viSplitObj F₁ F₂ F₃ u ρ_star) Set.univ χ_star ∧
        IsMinOn (fun v ↦ viSplitObj F₁ F₂ F₃ χ_star v) Set.univ ρ_star ∧
        (DifferentiableAt ℝ (Function.uncurry (viSplitObj F₁ F₂ F₃)) (χ_star, ρ_star) →
          gradient (Function.uncurry (viSplitObj F₁ F₂ F₃) ∘ WithLp.ofLp)
            (WithLp.toLp 2 (χ_star, ρ_star)) = 0) := by
  have hmain := am_tseng_cluster_point_stationarity hstd huniq hseq
  intro χ_star ρ_star hclust
  have hpt := hmain.2.2 χ_star ρ_star hclust
  exact ⟨hpt.1, hpt.2.1, fun hd ↦ (hpt.2.2 hd).2.1⟩

end SplittingAndTseng

/-! ### 2. Entropy Concavity, Challis-Barber, and Position Log-Barrier Priors -/

section EntropyChallisBarberAndLogConcavity

/-- Differential entropies of `imgGaussianMeasure` and `posGaussianMeasure` are strictly concave
in `σ > 0` (`-H` is convex, while convexity of `H` itself and the `1/2` complex prefactor are
refuted on `Fin 1`). -/
theorem gaussianEntropy_strictConcave_and_neg_convex {H W K : ℕ} :
    (∀ (μ : Fin H × Fin W → ℂ) {σ : Fin H × Fin W → ℝ}, (∀ i, 0 < σ i) →
      relDiffEntropy (volume : Measure (Fin H × Fin W → ℂ)) (imgGaussianMeasure μ σ) =
        ((imgGaussEntropy σ : ℝ) : EReal)) ∧
    (∀ (μ : Fin K → Fin 2 → ℝ) {σ : Fin K → ℝ}, (∀ k, 0 < σ k) →
      relDiffEntropy (Measure.pi fun _ : Fin K × Fin 2 ↦ (volume : Measure ℝ))
        (posGaussianMeasure μ σ) = ((posGaussEntropy σ : ℝ) : EReal)) ∧
    StrictConcaveOn ℝ { σ : Fin H × Fin W → ℝ | ∀ i, 0 < σ i }
      (imgGaussEntropy (ι := Fin H × Fin W)) ∧
    StrictConcaveOn ℝ { σ : Fin K → ℝ | ∀ k, 0 < σ k } (posGaussEntropy (K := K)) ∧
    ConvexOn ℝ { p : (Fin H × Fin W → ℂ) × (Fin H × Fin W → ℝ) | ∀ i, 0 < p.2 i }
      (fun p ↦ -imgGaussEntropy (ι := Fin H × Fin W) p.2) ∧
    ConvexOn ℝ { p : (Fin K → Fin 2 → ℝ) × (Fin K → ℝ) | ∀ k, 0 < p.2 k }
      (fun p ↦ -posGaussEntropy (K := K) p.2) ∧
    (¬ ConvexOn ℝ { σ : Fin 1 → ℝ | ∀ i, 0 < σ i } (imgGaussEntropy (ι := Fin 1))) ∧
    (¬ ConvexOn ℝ { σ : Fin 1 → ℝ | ∀ k, 0 < σ k } (posGaussEntropy (K := 1))) :=
  ⟨fun μ {_} hσ ↦ relDiffEntropy_imgGaussianMeasure μ hσ,
   fun μ {_} hσ ↦ relDiffEntropy_posGaussianMeasure μ hσ,
   strictConcaveOn_imgGaussEntropy,
   strictConcaveOn_posGaussEntropy,
   convexOn_neg_imgGaussEntropy_prod,
   convexOn_neg_posGaussEntropy_prod,
   imgGaussEntropy_not_convex_witness.2.2.2,
   posGaussEntropy_not_convex_witness.2.2.2⟩

/-- If the image and position prior densities `p_x(x) = exp(-U_x(x))` and `p_r(r) = exp(-U_r(r))`
are log-concave and integrable under standard Gaussian reparametrizations, then `F₂(μ_χ, σ_χ)`
and `F₃(μ_ρ, σ_ρ)` are convex on `{σ > 0}` (`lem:prior-log-concavity`). -/
theorem challisBarber_F2_F3_convexOn_of_logConcave {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {U_x : (ι → ℂ) → ℝ} {U_r : (Fin K × Fin 2 → ℝ) → ℝ}
    (hm_x : Measurable U_x) (hm_r : Measurable U_r)
    (hlc_x : TauCeti.LogConcave fun x ↦ ENNReal.ofReal (Real.exp (-U_x x)))
    (hlc_r : TauCeti.LogConcave fun r ↦ ENNReal.ofReal (Real.exp (-U_r r)))
    (hInt_x : ∀ (μ : ι → ℂ) (σ : ι → ℝ),
      Integrable (fun z ↦ U_x (fun i ↦ μ i + (σ i : ℂ) * z i)) (imgGaussianMeasure (ι := ι) 0 1))
    (hInt_r : ∀ (μ : Fin K → Fin 2 → ℝ) (σ : Fin K → ℝ),
      Integrable (fun z ↦ U_r (fun p ↦ μ p.1 p.2 + σ p.1 * z p))
        (posGaussianMeasure (K := K) 0 1)) :
    ConvexOn ℝ { p : (ι → ℂ) × (ι → ℝ) | ∀ i, 0 < p.2 i } (fun p ↦ imgF2 U_x p.1 p.2) ∧
      ConvexOn ℝ { p : (Fin K → Fin 2 → ℝ) × (Fin K → ℝ) | ∀ k, 0 < p.2 k }
        (fun p ↦ posF3 U_r p.1 p.2) := by
  have hUx : ConvexOn ℝ Set.univ U_x := by
    rw [show U_x = fun x ↦ -(-U_x x) from funext fun _ ↦ (neg_neg _).symm]
    exact (TauCeti.logConcave_ofReal_exp_iff.mp hlc_x).neg
  have hUr : ConvexOn ℝ Set.univ U_r := by
    rw [show U_r = fun r ↦ -(-U_r r) from funext fun _ ↦ (neg_neg _).symm]
    exact (TauCeti.logConcave_ofReal_exp_iff.mp hlc_r).neg
  exact ⟨F2_convexOn hUx hm_x hInt_x, F3_convexOn hUr hm_r hInt_r⟩

/-- The position log-barrier prior `posPriorDensityVec` is log-concave and its negative log
`posLogBarrierPriorVec` is proper, lower semicontinuous, epigraph-convex, and has compact
sublevel sets (transferred to `PosEuclidean K` via `posLogBarrierHilbertReg`). -/
theorem posLogBarrier_prior_logConcave {K : ℕ} (H W : ℕ) {l lamPos : ℝ}
    (hl : 0 < l) (hpos : 0 < lamPos) :
    TauCeti.LogConcave (posPriorDensityVec (K := K) H W l lamPos) ∧
      TauCeti.IsProper (posLogBarrierHilbertReg (K := K) H W l lamPos) ∧
      LowerSemicontinuous (posLogBarrierHilbertReg (K := K) H W l lamPos) ∧
      Convex ℝ { p : PosEuclidean K × ℝ | posLogBarrierHilbertReg H W l lamPos p.1 ≤ p.2 } ∧
      ∀ α : EReal, α < ⊤ →
        IsCompact { v : PosEuclidean K | posLogBarrierHilbertReg H W l lamPos v ≤ α } :=
  ⟨logConcave_posPriorDensityVec H W l hpos.le,
   posLogBarrierHilbertReg_isProper H W l hpos.le,
   lowerSemicontinuous_posLogBarrierHilbertReg H W l hpos.le,
   convex_epigraph_posLogBarrierHilbertReg H W l hpos.le,
   fun α hα ↦ isCompact_sublevel_posLogBarrierHilbertReg H W hl hpos α hα⟩

end EntropyChallisBarberAndLogConcavity

/-! ### 3. Beck (2015, Lemma 3.3) Composite Stationarity for Variational Ptychography -/

section BeckStationarity

/-- For any composite two-block objective `F(χ, ρ) = F₁(χ, ρ) + g₁(χ) + g₂(ρ)` on real Hilbert
spaces `(H₁, H₂)` where `F₁` has `L`-Lipschitz gradient `grad` and `g₁, g₂` are proper, convex,
lower semicontinuous regularizers, any alternating minimization sequence starting in
`dom(g₁) × dom(g₂)` admits cluster points under compact sublevel sets, and every cluster point
`(χ_star, ρ_star)` satisfies the coupled subdifferential stationarity conditions
`-grad₁(χ_star, ρ_star) ∈ ∂g₁(χ_star)` and `-grad₂(χ_star, ρ_star) ∈ ∂g₂(ρ_star)` (Beck 2015,
Lem. 3.3). -/
theorem viComposite_beck_stationarity {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {L : ℝ} {F₁ : H₁ → H₂ → ℝ} {grad : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂)}
    {g₁ : H₁ → EReal} {g₂ : H₂ → EReal} {χ : ℕ → H₁} {ρ : ℕ → H₂}
    (hsmooth : TauCeti.HasLipschitzGrad L (Function.uncurry F₁ ∘ WithLp.ofLp) grad)
    (hg₁_prop : TauCeti.IsProper g₁) (hg₁_lsc : LowerSemicontinuous g₁)
    (hg₁_conv : Convex ℝ { p : H₁ × ℝ | g₁ p.1 ≤ p.2 })
    (hg₂_prop : TauCeti.IsProper g₂) (hg₂_lsc : LowerSemicontinuous g₂)
    (hg₂_conv : Convex ℝ { p : H₂ × ℝ | g₂ p.1 ≤ p.2 })
    (hx₀ : g₁ (χ 0) ≠ ⊤) (hy₀ : g₂ (ρ 0) ≠ ⊤)
    (hseq : Optimization.IsCompositeTwoBlockAltMinSeq F₁ g₁ g₂ χ ρ) :
    Antitone (fun k ↦ Optimization.compositeTwoBlockObj F₁ g₁ g₂ (χ k) (ρ k)) ∧
      ((∀ α : ℝ, IsCompact
        { p : H₁ × H₂ | Optimization.compositeTwoBlockEreal F₁ g₁ g₂ p.1 p.2 ≤ α }) →
        ∃ (χ_star : H₁) (ρ_star : H₂),
          MapClusterPt (χ_star, ρ_star) Filter.atTop (fun k ↦ (χ k, ρ k))) ∧
      ∀ (χ_star : H₁) (ρ_star : H₂),
        MapClusterPt (χ_star, ρ_star) Filter.atTop (fun k ↦ (χ k, ρ k)) →
          -(grad (WithLp.toLp 2 (χ_star, ρ_star))).ofLp.1 ∈
              TauCeti.subdifferential (innerₗ H₁) g₁ χ_star ∧
            -(grad (WithLp.toLp 2 (χ_star, ρ_star))).ofLp.2 ∈
              TauCeti.subdifferential (innerₗ H₂) g₂ ρ_star :=
  ⟨hseq.antitone hg₁_prop hg₂_prop hx₀ hy₀,
   fun hcomp ↦ hseq.exists_mapClusterPt_of_isCompact_sublevel hg₁_prop hg₂_prop hx₀ hy₀ hcomp,
   fun _ _ hclust ↦ hseq.hasLipschitzGrad_subdiff_of_mapClusterPt hsmooth hg₁_prop hg₁_lsc hg₁_conv
     hg₂_prop hg₂_lsc hg₂_conv hx₀ hy₀ hclust⟩

/-- General Gaussian variational instantiation of Beck (2015, Lem. 3.3) on
`(ImgVarHilbert H W, PosVarHilbert K)` for arbitrary positive log-concave prior densities
`exp(-U_x(x))` and `exp(-U_r(r))` with quadratic growth bounds (ensuring continuity and finite
Gaussian expectations on all of `(ImgVarHilbert H W, PosVarHilbert K)`). -/
theorem viGaussian_logConcave_beck_stationarity {H W K : ℕ} {L C_x C_r : ℝ}
    {F₁ : ImgVarHilbert H W → PosVarHilbert K → ℝ}
    {grad : WithLp 2 (ImgVarHilbert H W × PosVarHilbert K) →
      WithLp 2 (ImgVarHilbert H W × PosVarHilbert K)}
    {U_x : (Fin H × Fin W → ℂ) → ℝ} {U_r : (Fin K × Fin 2 → ℝ) → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L (Function.uncurry F₁ ∘ WithLp.ofLp) grad)
    (hlc_x : TauCeti.LogConcave fun x ↦ ENNReal.ofReal (Real.exp (-U_x x)))
    (hlc_r : TauCeti.LogConcave fun r ↦ ENNReal.ofReal (Real.exp (-U_r r)))
    (hUx_growth : ∀ x, |U_x x| ≤ C_x * (1 + ∑ p : Fin H × Fin W, ‖x p‖ ^ 2))
    (hUr_growth : ∀ r, |U_r r| ≤ C_r * (1 + ∑ p : Fin K × Fin 2, |r p| ^ 2))
    {χ : ℕ → ImgVarHilbert H W} {ρ : ℕ → PosVarHilbert K}
    (hχ₀ : ∀ hw, 0 < imgVarStd (χ 0) hw) (hρ₀ : ∀ k, 0 < posVarStd (ρ 0) k)
    (hseq : Optimization.IsCompositeTwoBlockAltMinSeq F₁
      (imgVarErealReg (H := H) (W := W) U_x) (posVarErealReg (K := K) U_r) χ ρ) :
    ∀ (χ_star : ImgVarHilbert H W) (ρ_star : PosVarHilbert K),
      MapClusterPt (χ_star, ρ_star) Filter.atTop (fun k ↦ (χ k, ρ k)) →
        -(grad (WithLp.toLp 2 (χ_star, ρ_star))).ofLp.1 ∈
            TauCeti.subdifferential (innerₗ (ImgVarHilbert H W)) (imgVarErealReg U_x) χ_star ∧
          -(grad (WithLp.toLp 2 (χ_star, ρ_star))).ofLp.2 ∈
            TauCeti.subdifferential (innerₗ (PosVarHilbert K)) (posVarErealReg U_r) ρ_star := by
  have hUx_conv : ConvexOn ℝ Set.univ U_x := by
    rw [show U_x = fun x ↦ -(-U_x x) from funext fun _ ↦ (neg_neg _).symm]
    exact (TauCeti.logConcave_ofReal_exp_iff.mp hlc_x).neg
  have hUr_conv : ConvexOn ℝ Set.univ U_r := by
    rw [show U_r = fun r ↦ -(-U_r r) from funext fun _ ↦ (neg_neg _).symm]
    exact (TauCeti.logConcave_ofReal_exp_iff.mp hlc_r).neg
  have ⟨hlsc₁, hconv₁⟩ := lowerSemicontinuous_and_convex_imgVarErealReg hUx_conv hUx_growth
  have ⟨hlsc₂, hconv₂⟩ := lowerSemicontinuous_and_convex_posVarErealReg hUr_conv hUr_growth
  have hx₀ : imgVarErealReg (H := H) (W := W) U_x (χ 0) ≠ ⊤ := by
    rw [imgVarErealReg_def, ite_eq_left_iff.mpr fun h ↦ absurd hχ₀ h]; exact EReal.coe_ne_top _
  have hy₀ : posVarErealReg (K := K) U_r (ρ 0) ≠ ⊤ := by
    rw [posVarErealReg_def, ite_eq_left_iff.mpr fun h ↦ absurd hρ₀ h]; exact EReal.coe_ne_top _
  exact (viComposite_beck_stationarity hsmooth (imgVarErealReg_isProper U_x) hlsc₁ hconv₁
    (posVarErealReg_isProper U_r) hlsc₂ hconv₂ hx₀ hy₀ hseq).2.2

/-- Concrete variational-Bayes instantiation of Beck (2015, Lem. 3.3) on
`(ImgVarHilbert H W, PosVarHilbert K)` using the Huber-TV image variational functional
`imgHuberTVVarReg` (`F₂`) and a log-concave position variational regularizer
`posVarErealReg` (`F₃`). -/
theorem ptycho_huberTV_posVar_beck_stationarity {H W K : ℕ} {α lamImg L C : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lamImg)
    {F₁ : ImgVarHilbert H W → PosVarHilbert K → ℝ}
    {grad : WithLp 2 (ImgVarHilbert H W × PosVarHilbert K) →
      WithLp 2 (ImgVarHilbert H W × PosVarHilbert K)}
    {U_r : (Fin K × Fin 2 → ℝ) → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L (Function.uncurry F₁ ∘ WithLp.ofLp) grad)
    (hlc_r : TauCeti.LogConcave fun r ↦ ENNReal.ofReal (Real.exp (-U_r r)))
    (hUr_growth : ∀ r, |U_r r| ≤ C * (1 + ∑ p : Fin K × Fin 2, |r p| ^ 2))
    {χ : ℕ → ImgVarHilbert H W} {ρ : ℕ → PosVarHilbert K}
    (hχ₀ : ∀ hw, 0 < imgVarStd (χ 0) hw) (hρ₀ : ∀ k, 0 < posVarStd (ρ 0) k)
    (hseq : Optimization.IsCompositeTwoBlockAltMinSeq F₁
      (imgHuberTVVarReg H W α lamImg) (posVarErealReg (K := K) U_r) χ ρ) :
    ∀ (χ_star : ImgVarHilbert H W) (ρ_star : PosVarHilbert K),
      MapClusterPt (χ_star, ρ_star) Filter.atTop (fun k ↦ (χ k, ρ k)) →
        -(grad (WithLp.toLp 2 (χ_star, ρ_star))).ofLp.1 ∈
            TauCeti.subdifferential (innerₗ (ImgVarHilbert H W))
              (imgHuberTVVarReg H W α lamImg) χ_star ∧
          -(grad (WithLp.toLp 2 (χ_star, ρ_star))).ofLp.2 ∈
            TauCeti.subdifferential (innerₗ (PosVarHilbert K)) (posVarErealReg U_r) ρ_star := by
  have hUr_conv : ConvexOn ℝ Set.univ U_r := by
    rw [show U_r = fun r ↦ -(-U_r r) from funext fun _ ↦ (neg_neg _).symm]
    exact (TauCeti.logConcave_ofReal_exp_iff.mp hlc_r).neg
  have ⟨hlsc₂, hconv₂⟩ := lowerSemicontinuous_and_convex_posVarErealReg hUr_conv hUr_growth
  have hx₀ : imgHuberTVVarReg H W α lamImg (χ 0) ≠ ⊤ := by
    rw [imgHuberTVVarReg_def, ite_eq_left_iff.mpr fun h ↦ absurd hχ₀ h]; exact EReal.coe_ne_top _
  have hy₀ : posVarErealReg (K := K) U_r (ρ 0) ≠ ⊤ := by
    rw [posVarErealReg_def, ite_eq_left_iff.mpr fun h ↦ absurd hρ₀ h]; exact EReal.coe_ne_top _
  exact (viComposite_beck_stationarity hsmooth (imgHuberTVVarReg_isProper H W α lamImg)
    (lowerSemicontinuous_imgHuberTVVarReg H W hα lamImg)
    (convex_epigraph_imgHuberTVVarReg H W hα hlam)
    (posVarErealReg_isProper U_r) hlsc₂ hconv₂ hx₀ hy₀ hseq).2.2

/-- Concrete Huber-TV + log-barrier instantiation of Beck (2015, Lem. 3.3) on
`(ImgEuclidean H W, PosEuclidean K)`, yielding both block subdifferential stationarity and exact
image gradient stationarity `grad₁ + lamImg • complexHuberTVGrad α u_star = 0`. -/
theorem ptycho_huberTV_logBarrier_beck_stationarity {H W K : ℕ}
    {α lamImg l lamPos L : ℝ} (hα : 0 < α) (hlamImg : 0 ≤ lamImg) (hlamPos : 0 ≤ lamPos)
    {F₁ : ImgEuclidean H W → PosEuclidean K → ℝ}
    {grad : WithLp 2 (ImgEuclidean H W × PosEuclidean K) →
      WithLp 2 (ImgEuclidean H W × PosEuclidean K)}
    {u : ℕ → ImgEuclidean H W} {v : ℕ → PosEuclidean K}
    (hsmooth : TauCeti.HasLipschitzGrad L (Function.uncurry F₁ ∘ WithLp.ofLp) grad)
    (hv₀ : ∀ k, posTransform H W l ((posRealEquiv K).symm (v 0) k) ∈
      Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)
    (hseq : Optimization.IsCompositeTwoBlockAltMinSeq F₁
      (fun x ↦ (imgHuberTVHilbertReg H W α lamImg x : EReal))
      (posLogBarrierHilbertReg (K := K) H W l lamPos) u v) :
    ∀ (u_star : ImgEuclidean H W) (v_star : PosEuclidean K),
      MapClusterPt (u_star, v_star) Filter.atTop (fun k ↦ (u k, v k)) →
        (grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1 +
            lamImg • complexHuberTVGrad α u_star = 0 ∧
          -(grad (WithLp.toLp 2 (u_star, v_star))).ofLp.2 ∈
            TauCeti.subdifferential (innerₗ (PosEuclidean K))
              (posLogBarrierHilbertReg H W l lamPos) v_star := by
  have hg₁_conv : Convex ℝ { p : ImgEuclidean H W × ℝ |
      (imgHuberTVHilbertReg H W α lamImg p.1 : EReal) ≤ p.2 } := by
    simpa only [Set.mem_univ, ite_true] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_imgHuberTVHilbertReg H W hα hlamImg)
  have hg₁_cont : Continuous (imgHuberTVHilbertReg H W α lamImg) :=
    (hasLipschitzGrad_imgHuberTVHilbertReg H W hα hlamImg).continuous
  have hg₁_lsc : LowerSemicontinuous (fun x ↦ (imgHuberTVHilbertReg H W α lamImg x : EReal)) :=
    (continuous_coe_real_ereal.comp hg₁_cont).lowerSemicontinuous
  have hv₀_top := posLogBarrierHilbertReg_ne_top_of_mem H W l hlamPos hv₀
  intro u_star v_star hclust
  have hsub := (viComposite_beck_stationarity hsmooth (TauCeti.isProper_coe _) hg₁_lsc hg₁_conv
    (posLogBarrierHilbertReg_isProper H W l hlamPos)
    (lowerSemicontinuous_posLogBarrierHilbertReg H W l hlamPos)
    (convex_epigraph_posLogBarrierHilbertReg H W l hlamPos)
    (EReal.coe_ne_top _) hv₀_top hseq).2.2 u_star v_star hclust
  have hderiv := (hasLipschitzGrad_imgHuberTVHilbertReg H W hα hlamImg).hasFDerivAt u_star
  have hmin : IsMinOn (fun z ↦ imgHuberTVHilbertReg H W α lamImg z +
      ⟪(grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1, z - u_star⟫) Set.univ u_star := by
    rw [isMinOn_univ_iff]
    intro z
    have hi := (TauCeti.mem_subdifferential_coe_iff (innerₗ (ImgEuclidean H W))
      (imgHuberTVHilbertReg H W α lamImg)).1 hsub.1 z
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hi
    simp only [sub_self, inner_zero_right, add_zero]
    linarith
  have hlin : HasFDerivAt
      (fun z ↦ ⟪(grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1, z - u_star⟫)
      (innerSL ℝ (grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1) u_star := by
    have heq : (fun z : ImgEuclidean H W ↦
          ⟪(grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1, z - u_star⟫) =
        fun z ↦ innerSL ℝ (grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1 z -
          ⟪(grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1, u_star⟫ := by
      ext z; simp [inner_sub_right]
    rw [heq]
    exact (innerSL ℝ _).hasFDerivAt.sub_const _
  have hsum_d : HasFDerivAt (fun z ↦ imgHuberTVHilbertReg H W α lamImg z +
      ⟪(grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1, z - u_star⟫)
      (innerSL ℝ (lamImg • complexHuberTVGrad α u_star +
        (grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1)) u_star := by
    convert hderiv.add hlin using 1
    ext w; simp
  have hferm : innerSL ℝ (lamImg • complexHuberTVGrad α u_star +
      (grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1) = 0 := by
    rw [← hsum_d.fderiv]
    exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall (isMinOn_univ_iff.1 hmin))
  have hzero : (grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1 +
      lamImg • complexHuberTVGrad α u_star = 0 := by
    have h0 := congrArg (fun ℓ : ImgEuclidean H W →L[ℝ] ℝ ↦
      ℓ (lamImg • complexHuberTVGrad α u_star + (grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1))
      hferm
    change ⟪lamImg • complexHuberTVGrad α u_star + (grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1,
      lamImg • complexHuberTVGrad α u_star + (grad (WithLp.toLp 2 (u_star, v_star))).ofLp.1⟫ = 0
      at h0
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
    rwa [add_comm] at h0
  exact ⟨hzero, hsub.2⟩

end BeckStationarity

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section IntendedDomainWitness

private def witnessObj : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 1 + Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 2

private noncomputable def witnessProbe : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun h w ↦ ⟨((h.val : ℝ) + 1) / 4, ((w.val : ℝ) - 1) / 4⟩

private noncomputable def witnessPos : Fin 2 → ℝ × ℝ :=
  fun k ↦ if k = 0 then (1 / 2, 1 / 2) else (3 / 2, 3 / 2)

private noncomputable def witnessU0 : ImgEuclidean 2 2 := imgRealEquiv 2 2 witnessObj
private noncomputable def witnessV0 : PosEuclidean 2 := posRealEquiv 2 witnessPos

private noncomputable def witnessBarGrad : PosEuclidean 2 :=
  posRealEquiv 2 (fun k ↦ if k = 0 then (-4 / 63, -4 / 63) else (4 / 63, 4 / 63))

private noncomputable def witnessA : PosEuclidean 2 →L[ℝ] ImgEuclidean 2 2 :=
  ContinuousLinearMap.smulRight (innerSL ℝ witnessV0) witnessU0

private noncomputable def witnessF0 : ImgEuclidean 2 2 → PosEuclidean 2 → ℝ := fun u v ↦
  (1 / 2 : ℝ) * ‖u - witnessU0‖ ^ 2 - ⟪complexHuberTVGrad 1 witnessU0, u - witnessU0⟫ +
    (1 / 2 : ℝ) * ‖v - witnessV0‖ ^ 2 - ⟪witnessBarGrad, v - witnessV0⟫ +
    ((4 * ‖witnessA‖ + 1)⁻¹ : ℝ) * ⟪u - witnessU0, witnessA (v - witnessV0)⟫

private noncomputable def witnessGrad0 :
    WithLp 2 (ImgEuclidean 2 2 × PosEuclidean 2) →
      WithLp 2 (ImgEuclidean 2 2 × PosEuclidean 2) := fun p ↦
  let u := p.ofLp.1
  let v := p.ofLp.2
  WithLp.toLp 2
    (u - witnessU0 - complexHuberTVGrad 1 witnessU0 +
        ((4 * ‖witnessA‖ + 1)⁻¹ : ℝ) • witnessA (v - witnessV0),
      v - witnessV0 - witnessBarGrad +
        ((4 * ‖witnessA‖ + 1)⁻¹ : ℝ) • witnessA.adjoint (u - witnessU0))

private lemma witnessF0_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 2 (Function.uncurry witnessF0 ∘ WithLp.ofLp) witnessGrad0 := by
  let c : ℝ := (4 * ‖witnessA‖ + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  have hcA : c * ‖witnessA‖ ≤ 1 / 4 := by
    dsimp only [c]; rw [inv_mul_le_iff₀ (by positivity)]; nlinarith [norm_nonneg witnessA]
  refine ⟨by positivity, fun p ↦ ?_, fun p₁ p₂ ↦ ?_⟩
  · let pr₁ : WithLp 2 (ImgEuclidean 2 2 × PosEuclidean 2) →L[ℝ] ImgEuclidean 2 2 :=
      (ContinuousLinearMap.fst ℝ (ImgEuclidean 2 2) (PosEuclidean 2)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (ImgEuclidean 2 2)
          (PosEuclidean 2)).toContinuousLinearMap
    let pr₂ : WithLp 2 (ImgEuclidean 2 2 × PosEuclidean 2) →L[ℝ] PosEuclidean 2 :=
      (ContinuousLinearMap.snd ℝ (ImgEuclidean 2 2) (PosEuclidean 2)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (ImgEuclidean 2 2)
          (PosEuclidean 2)).toContinuousLinearMap
    have h1 : HasFDerivAt (fun q ↦ (1 / 2 : ℝ) * ‖pr₁ q - witnessU0‖ ^ 2)
        (innerSL ℝ (p.ofLp.1 - witnessU0) ∘L pr₁) p := by
      have hd := ((hasStrictFDerivAt_norm_sq (p.ofLp.1 - witnessU0)).hasFDerivAt.comp p
        (pr₁.hasFDerivAt.sub_const witnessU0)).const_smul (1 / 2 : ℝ)
      refine hd.congr_fderiv ?_
      ext w; simp [pr₁, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
    have h2 : HasFDerivAt (fun q ↦ ⟪complexHuberTVGrad 1 witnessU0, pr₁ q - witnessU0⟫)
        (innerSL ℝ (complexHuberTVGrad 1 witnessU0) ∘L pr₁) p :=
      ((innerSL ℝ (complexHuberTVGrad 1 witnessU0)).hasFDerivAt.comp p
        (pr₁.hasFDerivAt.sub_const witnessU0)).congr_fderiv (by ext w; simp [innerSL_apply_apply])
    have h3 : HasFDerivAt (fun q ↦ (1 / 2 : ℝ) * ‖pr₂ q - witnessV0‖ ^ 2)
        (innerSL ℝ (p.ofLp.2 - witnessV0) ∘L pr₂) p := by
      have hd := ((hasStrictFDerivAt_norm_sq (p.ofLp.2 - witnessV0)).hasFDerivAt.comp p
        (pr₂.hasFDerivAt.sub_const witnessV0)).const_smul (1 / 2 : ℝ)
      refine hd.congr_fderiv ?_
      ext w; simp [pr₂, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
    have h4 : HasFDerivAt (fun q ↦ ⟪witnessBarGrad, pr₂ q - witnessV0⟫)
        (innerSL ℝ witnessBarGrad ∘L pr₂) p :=
      ((innerSL ℝ witnessBarGrad).hasFDerivAt.comp p
        (pr₂.hasFDerivAt.sub_const witnessV0)).congr_fderiv (by ext w; simp [innerSL_apply_apply])
    have hbil : HasFDerivAt (fun q ↦ ⟪pr₁ q - witnessU0, witnessA (pr₂ q - witnessV0)⟫)
        ((innerSL ℝ (witnessA (p.ofLp.2 - witnessV0)) ∘L pr₁) +
          (innerSL ℝ (witnessA.adjoint (p.ofLp.1 - witnessU0)) ∘L pr₂)) p := by
      have hd := HasFDerivAt.inner ℝ (pr₁.hasFDerivAt.sub_const witnessU0)
        (witnessA.hasFDerivAt.comp p (pr₂.hasFDerivAt.sub_const witnessV0))
      refine hd.congr_fderiv ?_
      ext w
      simp [pr₁, pr₂, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm, inner_sub_left, inner_sub_right, map_sub]
      ring
    refine ((((h1.sub h2).add h3).sub h4).add (hbil.const_smul c)).congr_fderiv ?_
    ext w
    simp [witnessGrad0, pr₁, pr₂, innerSL_apply_apply, WithLp.prod_inner_apply,
      inner_add_left, inner_sub_left, real_inner_smul_left, c]
    ring
  · have h1 : (witnessGrad0 p₁ - witnessGrad0 p₂).ofLp.1 =
        (p₁.ofLp.1 - p₂.ofLp.1) + c • witnessA (p₁.ofLp.2 - p₂.ofLp.2) := by
      dsimp only [witnessGrad0]
      simp only [WithLp.ofLp_sub, Prod.fst_sub, map_sub, c]
      module
    have h2 : (witnessGrad0 p₁ - witnessGrad0 p₂).ofLp.2 =
        (p₁.ofLp.2 - p₂.ofLp.2) + c • witnessA.adjoint (p₁.ofLp.1 - p₂.ofLp.1) := by
      dsimp only [witnessGrad0]
      simp only [WithLp.ofLp_sub, Prod.snd_sub, map_sub, c]
      module
    have hn1 : ‖(witnessGrad0 p₁ - witnessGrad0 p₂).ofLp.1‖ ≤
        ‖p₁.ofLp.1 - p₂.ofLp.1‖ + (1 / 4) * ‖p₁.ofLp.2 - p₂.ofLp.2‖ := by
      rw [h1]
      calc ‖(p₁.ofLp.1 - p₂.ofLp.1) + c • witnessA (p₁.ofLp.2 - p₂.ofLp.2)‖
          ≤ ‖p₁.ofLp.1 - p₂.ofLp.1‖ + ‖c • witnessA (p₁.ofLp.2 - p₂.ofLp.2)‖ := norm_add_le _ _
        _ = ‖p₁.ofLp.1 - p₂.ofLp.1‖ + c * ‖witnessA (p₁.ofLp.2 - p₂.ofLp.2)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        _ ≤ ‖p₁.ofLp.1 - p₂.ofLp.1‖ + (c * ‖witnessA‖) * ‖p₁.ofLp.2 - p₂.ofLp.2‖ := by
            rw [mul_assoc]; gcongr; exact witnessA.le_opNorm _
        _ ≤ ‖p₁.ofLp.1 - p₂.ofLp.1‖ + (1 / 4) * ‖p₁.ofLp.2 - p₂.ofLp.2‖ := by gcongr
    have hn2 : ‖(witnessGrad0 p₁ - witnessGrad0 p₂).ofLp.2‖ ≤
        ‖p₁.ofLp.2 - p₂.ofLp.2‖ + (1 / 4) * ‖p₁.ofLp.1 - p₂.ofLp.1‖ := by
      rw [h2]
      calc ‖(p₁.ofLp.2 - p₂.ofLp.2) + c • witnessA.adjoint (p₁.ofLp.1 - p₂.ofLp.1)‖
          ≤ ‖p₁.ofLp.2 - p₂.ofLp.2‖ + ‖c • witnessA.adjoint (p₁.ofLp.1 - p₂.ofLp.1)‖ :=
            norm_add_le _ _
        _ = ‖p₁.ofLp.2 - p₂.ofLp.2‖ + c * ‖witnessA.adjoint (p₁.ofLp.1 - p₂.ofLp.1)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        _ ≤ ‖p₁.ofLp.2 - p₂.ofLp.2‖ + (c * ‖witnessA‖) * ‖p₁.ofLp.1 - p₂.ofLp.1‖ := by
            rw [mul_assoc, ← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint witnessA]
            gcongr; exact witnessA.adjoint.le_opNorm _
        _ ≤ ‖p₁.ofLp.2 - p₂.ofLp.2‖ + (1 / 4) * ‖p₁.ofLp.1 - p₂.ofLp.1‖ := by gcongr
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _)), mul_pow,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have hsq1 : ‖(witnessGrad0 p₁ - witnessGrad0 p₂).ofLp.1‖ ^ 2 ≤
        2 * ‖p₁.ofLp.1 - p₂.ofLp.1‖ ^ 2 + 2 * ((1 / 4) * ‖p₁.ofLp.2 - p₂.ofLp.2‖) ^ 2 := by
      have hp1 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
      nlinarith [sq_nonneg (‖p₁.ofLp.1 - p₂.ofLp.1‖ - (1 / 4) * ‖p₁.ofLp.2 - p₂.ofLp.2‖)]
    have hsq2 : ‖(witnessGrad0 p₁ - witnessGrad0 p₂).ofLp.2‖ ^ 2 ≤
        2 * ‖p₁.ofLp.2 - p₂.ofLp.2‖ ^ 2 + 2 * ((1 / 4) * ‖p₁.ofLp.1 - p₂.ofLp.1‖) ^ 2 := by
      have hp2 := pow_le_pow_left₀ (norm_nonneg _) hn2 2
      nlinarith [sq_nonneg (‖p₁.ofLp.2 - p₂.ofLp.2‖ - (1 / 4) * ‖p₁.ofLp.1 - p₂.ofLp.1‖)]
    have hcomb : 2 * ‖p₁.ofLp.1 - p₂.ofLp.1‖ ^ 2 + 2 * ((1 / 4) * ‖p₁.ofLp.2 - p₂.ofLp.2‖) ^ 2 +
        (2 * ‖p₁.ofLp.2 - p₂.ofLp.2‖ ^ 2 + 2 * ((1 / 4) * ‖p₁.ofLp.1 - p₂.ofLp.1‖) ^ 2) ≤
        2 ^ 2 * (‖p₁.ofLp.1 - p₂.ofLp.1‖ ^ 2 + ‖p₁.ofLp.2 - p₂.ofLp.2‖ ^ 2) := by
      nlinarith [sq_nonneg ‖p₁.ofLp.1 - p₂.ofLp.1‖, sq_nonneg ‖p₁.ofLp.2 - p₂.ofLp.2‖]
    change ‖(witnessGrad0 p₁ - witnessGrad0 p₂).ofLp.1‖ ^ 2 +
        ‖(witnessGrad0 p₁ - witnessGrad0 p₂).ofLp.2‖ ^ 2 ≤
      2 ^ 2 * (‖(p₁ - p₂).ofLp.1‖ ^ 2 + ‖(p₁ - p₂).ofLp.2‖ ^ 2)
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at hsq1 hsq2 hcomb ⊢
    linarith

private lemma witnessPos_dom (k : Fin 2) :
    witnessPos k ∈ shiftDomain 2 2 ∧
      posTransform 2 2 1 (witnessPos k) ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 := by
  fin_cases k
  · exact ⟨by norm_num [witnessPos, mem_shiftDomain_iff],
      by simp [witnessPos, posTransform_def]; norm_num⟩
  · exact ⟨by norm_num [witnessPos, mem_shiftDomain_iff],
      by simp [witnessPos, posTransform_def]; norm_num⟩

private noncomputable def bar1d (t : ℝ) : ℝ :=
  -Real.log (1 - (t - 1) / 4) - Real.log (1 + (t - 1) / 4)

private lemma witnessBarGrad_mem_subdifferential :
    witnessBarGrad ∈ TauCeti.subdifferential (innerₗ (PosEuclidean 2))
      (posLogBarrierHilbertReg (K := 2) 2 2 1 1) witnessV0 := by
  have hbar1d_deriv : ∀ t ∈ Set.Ioo (-3 : ℝ) 5,
      HasDerivAt bar1d (1 / (5 - t) - 1 / (3 + t)) t := by
    intro t ht
    have h1 : 0 < 1 - (t - 1) / 4 := by linarith [ht.2]
    have h2 : 0 < 1 + (t - 1) / 4 := by linarith [ht.1]
    have hd1 := ((((hasDerivAt_id t).sub_const 1).div_const 4).const_sub (1 : ℝ)).log h1.ne'
    have hd2 := ((((hasDerivAt_id t).sub_const 1).div_const 4).const_add (1 : ℝ)).log h2.ne'
    refine (hd1.neg.sub hd2).congr_deriv ?_
    have h5 : (5 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have h3 : (3 : ℝ) + t ≠ 0 := by linarith [ht.1]
    simp only [id_eq]
    rw [show 1 - (t - 1) / 4 = (5 - t) / 4 by ring,
      show 1 + (t - 1) / 4 = (3 + t) / 4 by ring]
    field_simp [h5, h3]
  have hv₀_val : witnessV0 (0, 0) = 1 / 2 ∧ witnessV0 (0, 1) = 1 / 2 ∧
      witnessV0 (1, 0) = 3 / 2 ∧ witnessV0 (1, 1) = 3 / 2 := by
    simp [witnessV0, witnessPos]
  have hd00 := (hbar1d_deriv (witnessV0 (0, 0)) ⟨by linarith [hv₀_val.1],
    by linarith [hv₀_val.1]⟩).comp_hasFDerivAt witnessV0
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 × Fin 2 ↦ ℝ) (0, 0) :
      PosEuclidean 2 →L[ℝ] ℝ).hasFDerivAt (x := witnessV0))
  have hd01 := (hbar1d_deriv (witnessV0 (0, 1)) ⟨by linarith [hv₀_val.2.1],
    by linarith [hv₀_val.2.1]⟩).comp_hasFDerivAt witnessV0
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 × Fin 2 ↦ ℝ) (0, 1) :
      PosEuclidean 2 →L[ℝ] ℝ).hasFDerivAt (x := witnessV0))
  have hd10 := (hbar1d_deriv (witnessV0 (1, 0)) ⟨by linarith [hv₀_val.2.2.1],
    by linarith [hv₀_val.2.2.1]⟩).comp_hasFDerivAt witnessV0
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 × Fin 2 ↦ ℝ) (1, 0) :
      PosEuclidean 2 →L[ℝ] ℝ).hasFDerivAt (x := witnessV0))
  have hd11 := (hbar1d_deriv (witnessV0 (1, 1)) ⟨by linarith [hv₀_val.2.2.2],
    by linarith [hv₀_val.2.2.2]⟩).comp_hasFDerivAt witnessV0
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 × Fin 2 ↦ ℝ) (1, 1) :
      PosEuclidean 2 →L[ℝ] ℝ).hasFDerivAt (x := witnessV0))
  have hbar_real_deriv : HasFDerivAt
      (fun v : PosEuclidean 2 ↦
        bar1d (v (0, 0)) + bar1d (v (0, 1)) + bar1d (v (1, 0)) + bar1d (v (1, 1)))
      (innerSL ℝ witnessBarGrad) witnessV0 := by
    refine (((hd00.add hd01).add hd10).add hd11).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul,
      PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, hv₀_val, RCLike.inner_apply, conj_trivial]
    simp [witnessBarGrad]
    ring
  have hbar_ntop := posLogBarrierHilbertReg_ne_top_of_mem 2 2 1 zero_le_one
    (v := witnessV0) (fun k ↦ (witnessPos_dom k).2)
  have hbar_agree : ∀ w : PosEuclidean 2,
      (∀ k, posTransform 2 2 1 ((posRealEquiv 2).symm w k) ∈
        Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) →
      (posLogBarrierHilbertReg (K := 2) 2 2 1 1 w).toReal =
        bar1d (w (0, 0)) + bar1d (w (0, 1)) + bar1d (w (1, 0)) + bar1d (w (1, 1)) := by
    intro w hw
    have hlog2d (k : Fin 2) :
        logBarrier2D (posTransform 2 2 1 ((posRealEquiv 2).symm w k)) =
          ((logBarrier2DReal (posTransform 2 2 1 ((posRealEquiv 2).symm w k)) : ℝ) : EReal) := by
      have h1 := (hw k).1
      have h2 := (hw k).2
      rw [logBarrier2D_def, logBarrier1D_def, logBarrier1D_def,
        ite_eq_left_iff.mpr fun h ↦ absurd (abs_lt.mpr h1) h,
        ite_eq_left_iff.mpr fun h ↦ absurd (abs_lt.mpr h2) h,
        ← EReal.coe_add, logBarrier2DReal_def]
    rw [posLogBarrierHilbertReg_def, posLogBarrierPriorVec_def, Fin.sum_univ_two,
      posLogBarrierPrior_def, posLogBarrierPrior_def, EReal.coe_one, one_mul, one_mul, hlog2d 0,
      hlog2d 1, ← EReal.coe_add, EReal.toReal_coe]
    simp only [logBarrier2DReal_def, posTransform_fst, posTransform_snd,
      posRealEquiv_symm_apply, bar1d]
    norm_num; ring
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (PosEuclidean 2))
    (posLogBarrierHilbertReg_isProper 2 2 1 zero_le_one).ne_bot hbar_ntop).2 fun v hv ↦ ?_
  have hv_box : ∀ k, posTransform 2 2 1 ((posRealEquiv 2).symm v k) ∈
      Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 := by
    intro k
    refine logBarrier2D_lt_top_iff.mp (lt_top_iff_ne_top.mpr fun htk ↦ ?_)
    have htk' : posLogBarrierPrior 2 2 1 1 ((posRealEquiv 2).symm v k) = ⊤ := by
      rw [posLogBarrierPrior_def, EReal.coe_one, one_mul]; exact htk
    rw [posLogBarrierHilbertReg_def, posLogBarrierPriorVec_def, Fin.sum_univ_two] at hv
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rw [htk', EReal.top_add_of_ne_bot (posLogBarrierPrior_ne_bot 1 zero_le_one _)] at hv
      exact hv rfl
    · rw [htk', EReal.add_top_of_ne_bot (posLogBarrierPrior_ne_bot 1 zero_le_one _)] at hv
      exact hv rfl
  let φ : ℝ → ℝ := fun t ↦
    bar1d ((witnessV0 + t • (v - witnessV0)) (0, 0)) +
      bar1d ((witnessV0 + t • (v - witnessV0)) (0, 1)) +
      bar1d ((witnessV0 + t • (v - witnessV0)) (1, 0)) +
      bar1d ((witnessV0 + t • (v - witnessV0)) (1, 1))
  have hline : HasDerivAt (fun t : ℝ ↦ witnessV0 + t • (v - witnessV0)) (v - witnessV0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v - witnessV0)).const_add witnessV0
  have hφ_d : HasDerivAt φ ⟪witnessBarGrad, v - witnessV0⟫ 0 := by
    have hbar0 : HasFDerivAt
        (fun w : PosEuclidean 2 ↦
          bar1d (w (0, 0)) + bar1d (w (0, 1)) + bar1d (w (1, 0)) + bar1d (w (1, 1)))
        (innerSL ℝ witnessBarGrad) (witnessV0 + (0 : ℝ) • (v - witnessV0)) := by
      simpa using hbar_real_deriv
    have hc := hbar0.comp_hasDerivAt (0 : ℝ) hline
    change HasDerivAt φ ((innerSL ℝ witnessBarGrad) (v - witnessV0)) 0 at hc
    rwa [innerSL_apply_apply] at hc
  have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪witnessBarGrad, v - witnessV0⟫) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ_d.hasDerivWithinAt
  have hbar_conv := convex_epigraph_posLogBarrierHilbertReg (K := 2) 2 2 1 zero_le_one
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slope φ 0 t ≤ (posLogBarrierHilbertReg (K := 2) 2 2 1 1 v).toReal -
        (posLogBarrierHilbertReg (K := 2) 2 2 1 1 witnessV0).toReal := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    set w := witnessV0 + t • (v - witnessV0)
    have hw_eq : w = (1 - t) • witnessV0 + t • v := by simp [w]; module
    have hconv_t := TauCeti.le_coe_of_convex_epigraph hbar_conv hbar_ntop hv
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← hw_eq] at hconv_t
    have hw_box : ∀ k, posTransform 2 2 1 ((posRealEquiv 2).symm w k) ∈
        Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 := by
      intro k
      have hmem := (convex_Ioo (-1 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1)
        (witnessPos_dom k).2 (hv_box k) (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have haff : posTransform 2 2 1 ((posRealEquiv 2).symm w k) =
          (1 - t) • posTransform 2 2 1 ((posRealEquiv 2).symm witnessV0 k) +
          t • posTransform 2 2 1 ((posRealEquiv 2).symm v k) := by
        rw [hw_eq, map_add, map_smul, map_smul]
        ext <;> simp [posTransform_fst, posTransform_snd] <;> linarith [sub_add_cancel 1 t]
      rw [haff]
      exact hmem
    have hreal := EReal.toReal_le_toReal hconv_t
      ((posLogBarrierHilbertReg_isProper 2 2 1 zero_le_one).ne_bot w) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe, hbar_agree w hw_box, hbar_agree witnessV0 fun k ↦ (witnessPos_dom k).2]
      at hreal
    rw [hbar_agree witnessV0 fun k ↦ (witnessPos_dom k).2]
    dsimp only [w] at hreal
    simp only [slope_def_field, φ, zero_smul, add_zero, sub_zero]
    rw [div_le_iff₀ ht.1]
    linarith
  have hinner := le_of_tendsto hslope_lim hslope_le
  rw [innerₗ_apply_apply, real_inner_comm]
  linarith

private lemma witnessAltMinSeq :
    Optimization.IsCompositeTwoBlockAltMinSeq witnessF0
      (fun x ↦ (imgHuberTVHilbertReg 2 2 1 1 x : EReal))
      (posLogBarrierHilbertReg (K := 2) 2 2 1 1) (fun _ ↦ witnessU0) (fun _ ↦ witnessV0) := by
  have hbar_ntop := posLogBarrierHilbertReg_ne_top_of_mem 2 2 1 zero_le_one
    (v := witnessV0) (fun k ↦ (witnessPos_dom k).2)
  rw [Optimization.isCompositeTwoBlockAltMinSeq_iff]
  refine ⟨fun _ u ↦ ?_, fun _ v ↦ ?_⟩
  · rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 : witnessF0 witnessU0 witnessV0 ≤
        witnessF0 u witnessV0 + ⟪complexHuberTVGrad 1 witnessU0, u - witnessU0⟫ := by
      dsimp only [witnessF0]
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_right,
        sub_zero, add_zero, map_zero]
      nlinarith [sq_nonneg ‖u - witnessU0‖,
        real_inner_comm (complexHuberTVGrad 1 witnessU0) (u - witnessU0)]
    have h2 := (convexOn_imgHuberTVHilbertReg 2 2 one_pos zero_le_one).add_inner_le_of_hasFDerivAt
      (g := fun u ↦ (1 : ℝ) • complexHuberTVGrad 1 u)
      ((hasLipschitzGrad_imgHuberTVHilbertReg 2 2 one_pos zero_le_one).hasFDerivAt witnessU0) u
    rw [one_smul] at h2
    linarith
  · by_cases hv : posLogBarrierHilbertReg (K := 2) 2 2 1 1 v = ⊤
    · rw [hv, EReal.coe_add_top]; exact le_top
    · have hbar_nb := (posLogBarrierHilbertReg_isProper 2 2 1 zero_le_one).ne_bot v
      have hbar_nb0 := (posLogBarrierHilbertReg_isProper 2 2 1 zero_le_one).ne_bot witnessV0
      rw [← EReal.coe_toReal hv hbar_nb, ← EReal.coe_toReal hbar_ntop hbar_nb0,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hsub := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
        (innerₗ (PosEuclidean 2))
        (posLogBarrierHilbertReg_isProper 2 2 1 zero_le_one).ne_bot hbar_ntop).1
        witnessBarGrad_mem_subdifferential v hv
      rw [innerₗ_apply_apply, real_inner_comm] at hsub
      dsimp only [witnessF0]
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_right,
        sub_zero, map_zero, inner_zero_left]
      nlinarith [sq_nonneg ‖v - witnessV0‖]

/-- **Joint Intended-Domain Witness**:
Explicit non-degenerate $2 \times 2$ complex ptychographic reconstruction problem (`Hp = 4, Wp = 4`,
`K = 2` distinct interior scan positions) verifying joint satisfiability of the forward model,
noiseless measurement likelihood, log-concave Huber-TV and log-barrier priors, compact sublevel
sets, alternating minimization sequence, and non-trivial Beck (2015, Lem. 3.3) cluster-point
stationarity under standard Lean axioms. -/
theorem ptycho_convergence_intended_domain_witness :
    let x₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 1 + Complex.I
      | 1, 0 => Complex.I
      | 1, 1 => 2
    let probe₀ : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun h w ↦ ⟨((h.val : ℝ) + 1) / 4, ((w.val : ℝ) - 1) / 4⟩
    let rs₀ : Fin 2 → ℝ × ℝ := fun k ↦ if k = 0 then (1 / 2, 1 / 2) else (3 / 2, 3 / 2)
    let y₀ : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fullForwardOp probe₀ rs₀ x₀
    let u₀ : ImgEuclidean 2 2 := imgRealEquiv 2 2 x₀
    let v₀ : PosEuclidean 2 := posRealEquiv 2 rs₀
    let g₂' : PosEuclidean 2 := posRealEquiv 2
      (fun k ↦ if k = 0 then (-4 / 63, -4 / 63) else (4 / 63, 4 / 63))
    let A : PosEuclidean 2 →L[ℝ] ImgEuclidean 2 2 :=
      ContinuousLinearMap.smulRight (innerSL ℝ v₀) u₀
    let f₀ : ImgEuclidean 2 2 → PosEuclidean 2 → ℝ := fun u v ↦
      (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2 - ⟪complexHuberTVGrad 1 u₀, u - u₀⟫ +
      (1 / 2 : ℝ) * ‖v - v₀‖ ^ 2 - ⟪g₂', v - v₀⟫ +
      ((4 * ‖A‖ + 1)⁻¹ : ℝ) * ⟪u - u₀, A (v - v₀)⟫
    let grad₀ : WithLp 2 (ImgEuclidean 2 2 × PosEuclidean 2) →
        WithLp 2 (ImgEuclidean 2 2 × PosEuclidean 2) := fun p ↦
      let u := p.ofLp.1
      let v := p.ofLp.2
      WithLp.toLp 2
        (u - u₀ - complexHuberTVGrad 1 u₀ + ((4 * ‖A‖ + 1)⁻¹ : ℝ) • A (v - v₀),
         v - v₀ - g₂' + ((4 * ‖A‖ + 1)⁻¹ : ℝ) • A.adjoint (u - u₀))
    x₀ 0 0 ≠ x₀ 0 1 ∧ probe₀ 0 0 ≠ probe₀ 1 1 ∧ rs₀ 0 ≠ rs₀ 1 ∧
      (∀ k, rs₀ k ∈ shiftDomain 2 2 ∧
        posTransform 2 2 1 (rs₀ k) ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) ∧
      gaussianMeasNLL 1 probe₀ y₀ rs₀ x₀ = 0 ∧
      0 < complexHuberTV 1 x₀ ∧
      posLogBarrierPriorVec 2 2 1 1 rs₀ ≠ ⊤ ∧
      TauCeti.LogConcave (fun x : Matrix (Fin 2) (Fin 2) ℂ ↦
        ENNReal.ofReal (Real.exp (-1 * complexHuberTV 1 x))) ∧
      TauCeti.LogConcave (posPriorDensityVec (K := 2) 2 2 1 1) ∧
      TauCeti.IsProper (imgHuberTVVarReg 2 2 1 1) ∧
      LowerSemicontinuous (imgHuberTVVarReg 2 2 1 1) ∧
      Convex ℝ { p : ImgVarHilbert 2 2 × ℝ | imgHuberTVVarReg 2 2 1 1 p.1 ≤ p.2 } ∧
      TauCeti.HasLipschitzGrad 2 (Function.uncurry f₀ ∘ WithLp.ofLp) grad₀ ∧
      Optimization.IsCompositeTwoBlockAltMinSeq f₀
        (fun x ↦ (imgHuberTVHilbertReg 2 2 1 1 x : EReal))
        (posLogBarrierHilbertReg (K := 2) 2 2 1 1) (fun _ ↦ u₀) (fun _ ↦ v₀) ∧
      MapClusterPt (u₀, v₀) Filter.atTop (fun _ : ℕ ↦ (u₀, v₀)) ∧
      (grad₀ (WithLp.toLp 2 (u₀, v₀))).ofLp.1 ≠ 0 ∧
      (grad₀ (WithLp.toLp 2 (u₀, v₀))).ofLp.2 ≠ 0 ∧
      ((grad₀ (WithLp.toLp 2 (u₀, v₀))).ofLp.1 + (1 : ℝ) • complexHuberTVGrad 1 u₀ = 0) ∧
      -(grad₀ (WithLp.toLp 2 (u₀, v₀))).ofLp.2 ∈
        TauCeti.subdifferential (innerₗ (PosEuclidean 2))
          (posLogBarrierHilbertReg (K := 2) 2 2 1 1) v₀ := by
  intro x₀ probe₀ rs₀ y₀ u₀ v₀ g₂' A f₀ grad₀
  have hx_nc : x₀ 0 0 ≠ x₀ 0 1 := by
    intro h
    have h00 : x₀ 0 0 = 1 := rfl
    have h01 : x₀ 0 1 = 1 + Complex.I := rfl
    have him := congrArg Complex.im h
    rw [h00, h01] at him
    norm_num at him
  have hp_nc : probe₀ 0 0 ≠ probe₀ 1 1 := by
    intro h; have him := congrArg Complex.im h; norm_num [probe₀] at him
  have hrs_nc : rs₀ 0 ≠ rs₀ 1 := by
    intro h; have h1 := congrArg Prod.fst h; norm_num [rs₀] at h1
  have hhtv_pos : 0 < complexHuberTV 1 x₀ := by
    have h10 : imgDiffNorm x₀ 0 0 = Real.sqrt 3 := by
      simp only [imgDiffNorm_def, imgDiffH_def, imgDiffV_def]
      have h00 : x₀ 0 0 = 1 := rfl
      have h01 : x₀ 0 ⟨1, by decide⟩ = 1 + Complex.I := rfl
      have h10' : x₀ ⟨1, by decide⟩ 0 = Complex.I := rfl
      have h1 : ‖x₀ 0 0 - x₀ 0 ⟨1, by decide⟩‖ ^ 2 = 1 := by
        rw [h00, h01, show (1 : ℂ) - (1 + Complex.I) = -Complex.I by ring,
          norm_neg, Complex.norm_I, one_pow]
      have h2 : ‖x₀ 0 0 - x₀ ⟨1, by decide⟩ 0‖ ^ 2 = 2 := by
        rw [h00, h10', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      simp only [Fin.val_zero, Nat.zero_add, Nat.reduceLT, ↓reduceDIte, Fin.isValue, h1, h2]
      norm_num
    have hhuber_nn (t : ℝ) : 0 ≤ VariationalAnalysis.huberLoss 1 t := by
      by_cases ht : |t| ≤ 1
      · rw [VariationalAnalysis.huberLoss_of_abs_le ht]; positivity
      · rw [VariationalAnalysis.huberLoss_of_lt_abs (lt_of_not_ge ht)]; linarith [not_le.mp ht]
    have hge : VariationalAnalysis.huberLoss 1 (imgDiffNorm x₀ 0 0) ≤ complexHuberTV 1 x₀ := by
      rw [complexHuberTV_def]
      refine (Finset.single_le_sum (f := fun w : Fin 2 ↦
          VariationalAnalysis.huberLoss 1 (imgDiffNorm x₀ 0 w))
        (fun _ _ ↦ hhuber_nn _) (Finset.mem_univ 0)).trans
        (Finset.single_le_sum (f := fun h : Fin 2 ↦
          ∑ w : Fin 2, VariationalAnalysis.huberLoss 1 (imgDiffNorm x₀ h w))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hhuber_nn _) (Finset.mem_univ 0))
    have h00_pos : 0 < VariationalAnalysis.huberLoss 1 (imgDiffNorm x₀ 0 0) := by
      rw [h10]
      have hlt : 1 < |Real.sqrt 3| := by
        rw [abs_of_nonneg (Real.sqrt_nonneg 3)]
        exact Real.lt_sqrt_of_sq_lt (by norm_num)
      rw [VariationalAnalysis.huberLoss_of_lt_abs hlt]
      linarith
    exact lt_of_lt_of_le h00_pos hge
  have hbar_ntop : posLogBarrierPriorVec 2 2 1 1 rs₀ ≠ ⊤ :=
    posLogBarrierHilbertReg_ne_top_of_mem 2 2 1 zero_le_one (v := witnessV0)
      (fun k ↦ (witnessPos_dom k).2)
  have hhtv_grad_ne : complexHuberTVGrad 1 u₀ ≠ 0 := by
    intro h0
    have hconv := convexOn_imgHuberTVHilbertReg 2 2 one_pos zero_le_one
    have hd := (hasLipschitzGrad_imgHuberTVHilbertReg 2 2 one_pos zero_le_one).hasFDerivAt u₀
    rw [one_smul, h0] at hd
    have hmin0 := hconv.add_inner_le_of_hasFDerivAt (g := fun _ ↦ (0 : ImgEuclidean 2 2)) hd 0
    have h0v : imgHuberTVHilbertReg 2 2 1 1 0 = 0 := by
      simp [imgHuberTVHilbertReg_def, complexHuberTV_def, imgDiffNorm_def, imgDiffH_def,
        imgDiffV_def]
    have huv : imgHuberTVHilbertReg 2 2 1 1 u₀ = complexHuberTV 1 x₀ := by
      simp [imgHuberTVHilbertReg_def, u₀]
    rw [inner_zero_left, add_zero, h0v, huv] at hmin0
    linarith
  have hg2_ne : g₂' ≠ 0 := by
    intro h0; have hc := congrArg (fun v : PosEuclidean 2 ↦ v (0, 0)) h0; simp [g₂'] at hc
  have hgrad0_1 : (grad₀ (WithLp.toLp 2 (u₀, v₀))).ofLp.1 = -complexHuberTVGrad 1 u₀ := by
    simp [grad₀]
  have hgrad0_2 : (grad₀ (WithLp.toLp 2 (u₀, v₀))).ofLp.2 = -g₂' := by
    simp [grad₀]
  have hbeck := ptycho_huberTV_logBarrier_beck_stationarity (K := 2) one_pos zero_le_one
    zero_le_one witnessF0_hasLipschitzGrad (fun k ↦ (witnessPos_dom k).2) witnessAltMinSeq
    witnessU0 witnessV0 tendsto_const_nhds.mapClusterPt
  exact ⟨hx_nc, hp_nc, hrs_nc, witnessPos_dom,
    by simp [y₀, gaussianMeasNLL_def one_pos],
    hhtv_pos, hbar_ntop,
    logConcave_huberTV_prior zero_le_one one_pos,
    logConcave_posPriorDensityVec 2 2 1 zero_le_one,
    imgHuberTVVarReg_isProper 2 2 1 1,
    lowerSemicontinuous_imgHuberTVVarReg 2 2 one_pos 1,
    convex_epigraph_imgHuberTVVarReg 2 2 one_pos zero_le_one,
    witnessF0_hasLipschitzGrad,
    witnessAltMinSeq,
    tendsto_const_nhds.mapClusterPt,
    by rw [hgrad0_1]; exact neg_ne_zero.mpr hhtv_grad_ne,
    by rw [hgrad0_2]; exact neg_ne_zero.mpr hg2_ne,
    hbeck.1, hbeck.2⟩

end IntendedDomainWitness

end Papers.arxiv_2509_25269
