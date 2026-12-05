module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Fiedler, Alessandro Scagliotti,
   "Towards optimal control of ensembles of discrete-time systems", arXiv:2511.04230,
   https://arxiv.org/abs/2511.04230. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04230.Existence
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence
import TauCeti.Topology.Instances.ENNReal
import TauCeti.Topology.Semicontinuity.GammaConvergence

/-!
# $\Gamma$-Convergence and Approximation of Discrete-Time Ensemble Optimal Control

This module formalizes Section 4 (`\label{sec:ecc:gammaConv}`, `main.tex:449-632`) of Fiedler and
Scagliotti, *Towards optimal control of ensembles of discrete-time systems* (`arXiv:2511.04230`):

1. **Empirical approximation of the ensemble optimal control problem**
   (`\label{eq:dteoc:ecc:approxOCP}`, `main.tex:452-456`): evaluation of `avgCost` at an empirical
   probability measure `TauCeti.Probability.empiricalMeasureOfFintype θ`.
2. **Varadarajan empirical measure convergence remark** (`main.tex:460-465`): almost sure weak
   convergence of empirical measures of i.i.d. samples on second-countable Borel spaces, and
   existence of approximating empirical measure sequences for any `μ : ProbabilityMeasure Θ`.
3. **Dirac sequence weak convergence and joint continuity intuition** (`main.tex:477-482`):
   weak convergence `diracProba (θ_seq k) → diracProba θInf`, evaluation of `avgCost` at Dirac
   measures, and joint continuity of trajectories and costs in `(θ, u)`.
4. **Sufficient conditions for Assumption 6** (`main.tex:498-543`):
   - **Compact parameter space $\Theta$** (`main.tex:508-516`): continuity + `CompactSpace Θ`
     implies `IntegralTermsConvergenceAssump`.
   - **Uniform integrability** (`main.tex:519-543`): uniform tail integrability of stage and
     terminal costs along `μ_seq` implies `IntegralTermsConvergenceAssump`.
5. **$\Gamma$-convergence of ensemble average costs** (`\label{thm:dteoc:GammaConvergence}`,
   `main.tex:546-619`): `liminf` inequality without Assumption 6 (`main.tex:616-619`) and full
   `TauCeti.TendstoGamma` convergence under Assumptions 1, 2, 5, and 6.
6. **Convergence of infima and minimisers** (`\label{cor:ecc:convOfMin}`, `main.tex:621-632`):
   convergence of `valueFunc`, optimality of cluster points of minimizer sequences, and
   precompactness of minimizer sequences when `valueFunc ... μ ≠ ⊤`.

## Main declarations

* `Papers.arxiv_2511_04230.avgCost_empiricalMeasureOfFintype`,
  `Papers.arxiv_2511_04230.avgCost_empiricalMeasureOfFintype_fin`: empirical objective.
* `Papers.arxiv_2511_04230.ae_tendsto_empiricalMeasure_of_iIndepFun`,
  `Papers.arxiv_2511_04230.exists_empiricalMeasure_tendsto`: Varadarajan empirical approximation
  remark (`main.tex:460-465`).
* `Papers.arxiv_2511_04230.avgCost_diracProba`,
  `Papers.arxiv_2511_04230.tendsto_diracProba_of_tendsto`,
  `Papers.arxiv_2511_04230.continuous_totalCost0_prod`,
  `Papers.arxiv_2511_04230.continuous_totalCost_prod`: Dirac weak convergence and joint
  continuity (`main.tex:477-482`).
* `Papers.arxiv_2511_04230.integralTermsConvergenceAssump_of_compactSpace`,
  `Papers.arxiv_2511_04230.integralTermsConvergenceAssump_of_uniformIntegrable`,
  `Papers.arxiv_2511_04230.integralTermsConvergenceAssump_of_tendsto_limsup_tail`: compact-`Θ`
  and uniform-integrability criteria for Assumption 6 (`main.tex:508-543`).
* `Papers.arxiv_2511_04230.liminf_avgCost_le_of_tendsto`,
  `Papers.arxiv_2511_04230.tendstoGamma_avgCost`: Theorem 2 and Remark
  (`\label{thm:dteoc:GammaConvergence}`, `main.tex:546-619`).
* `Papers.arxiv_2511_04230.equicoercive_avgCost_of_stageCostCoercivityAssump`,
  `Papers.arxiv_2511_04230.tendsto_valueFunc_of_tendsto`,
  `Papers.arxiv_2511_04230.isMinOn_avgCost_of_tendsto_minimizers`,
  `Papers.arxiv_2511_04230.isCompact_closure_range_minimizers_of_valueFunc_ne_top`: Corollary 1
  (`\label{cor:ecc:convOfMin}`, `main.tex:621-632`).

## Source correspondence

* `main.tex` (`arXiv:2511.04230`):
  - `\label{eq:dteoc:ecc:approxOCP}` (`main.tex:452-456`): `avgCost_empiricalMeasureOfFintype`,
    `avgCost_empiricalMeasureOfFintype_fin`
  - Remark (`main.tex:460-465`): `ae_tendsto_empiricalMeasure_of_iIndepFun`,
    `exists_empiricalMeasure_tendsto`
  - Intuition (`main.tex:477-482`): `avgCost_diracProba`, `tendsto_diracProba_of_tendsto`,
    `continuous_totalCost0_prod`, `continuous_totalCost_prod`
  - Lemma (`main.tex:508-516`): `integralTermsConvergenceAssump_of_compactSpace`
  - Lemma (`main.tex:519-543`): `integralTermsConvergenceAssump_of_uniformIntegrable`,
    `integralTermsConvergenceAssump_of_tendsto_limsup_tail`
  - `\label{thm:dteoc:GammaConvergence}` (`main.tex:546-615`): `tendstoGamma_avgCost`
  - Remark (`main.tex:616-619`): `liminf_avgCost_le_of_tendsto`
  - `\label{cor:ecc:convOfMin}` (`main.tex:621-632`): `tendsto_valueFunc_of_tendsto`,
    `isMinOn_avgCost_of_tendsto_minimizers`,
    `isCompact_closure_range_minimizers_of_valueFunc_ne_top`

## Formalization Notes

* In `Corollary 1` (`\label{cor:ecc:convOfMin}`, `main.tex:621-629`), precompactness of global
  minimizer sequences `(u^{(k)})_k` can fail when `valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ = ⊤` (see
  `Papers/arxiv_2511_04230/Errata.lean` and `README.md#formalization-notes`);
  `isCompact_closure_range_minimizers_of_valueFunc_ne_top` establishes precompactness under the
  repaired finite-infimum condition `valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ ≠ ⊤`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04230

/-! ### Empirical Measure Approximation and Varadarajan Remark -/

section EmpiricalApproximation

/-- **Empirical objective (`\label{eq:dteoc:ecc:approxOCP}`, `main.tex:452-456`)**: evaluating
`avgCost` at an empirical probability measure `TauCeti.Probability.empiricalMeasureOfFintype θ`
yields the uniform sample average of individual finite-horizon costs. -/
theorem avgCost_empiricalMeasureOfFintype {X U Θ κ : Type*} [MeasurableSpace X]
    [MeasurableSpace Θ] [Fintype κ] [Nonempty κ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} (ℓu : U → ℝ) {F_N : X → Θ → ℝ}
    (hm : MeasurabilityAssump f ℓ₀ F_N) {xBar₀ : Θ → X} (hx₀ : Measurable xBar₀)
    (u : Fin N → U) (θ : κ → Θ) :
    avgCost hN f ℓ₀ ℓu F_N xBar₀ u (TauCeti.Probability.empiricalMeasureOfFintype θ) =
      ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i : κ, ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ (θ i)) (θ i)) := by
  rw [avgCost_def]
  exact TauCeti.Probability.lintegral_empiricalMeasureOfFintype
    (measurable_ennreal_ofReal_totalCost_of_measurabilityAssump hN ℓu hm hx₀ u)

/-- **Empirical objective (`\label{eq:dteoc:ecc:approxOCP}`, `Fin M` form with `[NeZero M]`)**:
`avgCost` at `TauCeti.Probability.empiricalMeasureOfFintype θ` for `θ : Fin M → Θ`. -/
theorem avgCost_empiricalMeasureOfFintype_fin {X U Θ : Type*} [MeasurableSpace X]
    [MeasurableSpace Θ] {N M : ℕ} (hN : 0 < N) [NeZero M]
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} (ℓu : U → ℝ) {F_N : X → Θ → ℝ}
    (hm : MeasurabilityAssump f ℓ₀ F_N) {xBar₀ : Θ → X} (hx₀ : Measurable xBar₀)
    (u : Fin N → U) (θ : Fin M → Θ) :
    avgCost hN f ℓ₀ ℓu F_N xBar₀ u (TauCeti.Probability.empiricalMeasureOfFintype θ) =
      ((M : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i : Fin M, ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ (θ i)) (θ i)) := by
  simpa only [Fintype.card_fin] using
    avgCost_empiricalMeasureOfFintype hN ℓu hm hx₀ u θ

/-- **Remark (`main.tex:460-465`, Varadarajan's theorem for i.i.d. samples)**: for a sequence
`(X_k)_k` of i.i.d. `Θ`-valued random variables with law `μ : ProbabilityMeasure Θ` on a
second-countable Borel space `Θ`, the empirical probability measures converge weakly to `μ`
almost surely. -/
theorem ae_tendsto_empiricalMeasure_of_iIndepFun {Ω Θ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [TopologicalSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {X : ℕ → Ω → Θ} {μ : ProbabilityMeasure Θ}
    (hX_meas : ∀ i : ℕ, Measurable (X i)) (hindep : ProbabilityTheory.iIndepFun X P)
    (hmap : ∀ i : ℕ, P.map (X i) = (μ : Measure Θ)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ ↦ TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) k)
        atTop (𝓝 μ) := by
  have hciid : TauCeti.Probability.ConditionallyIIDWith P X (fun _ ↦ μ) :=
    TauCeti.Probability.conditionallyIIDWith_const_iff_iIndepFun_and_map_eq.mpr
      ⟨fun i ↦ (hX_meas i).aemeasurable, hindep, hmap⟩
  exact hciid.tendsto_empiricalMeasure_ae

/-- **Remark (`main.tex:460-465`, existence of finitely supported empirical approximations)**:
for every Borel probability measure `μ : ProbabilityMeasure Θ` on a second-countable Borel space
`Θ` (in particular, any compact metric space), there exists a sequence `ω : ℕ → Θ` whose
empirical probability measures `TauCeti.Probability.empiricalMeasure ω k` converge weakly to `μ`. -/
theorem exists_empiricalMeasure_tendsto {Θ : Type*} [TopologicalSpace Θ]
    [SecondCountableTopology Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : ProbabilityMeasure Θ) :
    ∃ ω : ℕ → Θ,
      Tendsto (fun k : ℕ ↦ TauCeti.Probability.empiricalMeasure ω k) atTop (𝓝 μ) := by
  let P : Measure (ℕ → Θ) := Measure.infinitePi fun _ : ℕ ↦ (μ : Measure Θ)
  have hmeas : ∀ i : ℕ, Measurable (fun ω : ℕ → Θ ↦ ω i) := fun i ↦ measurable_pi_apply i
  have hindep : ProbabilityTheory.iIndepFun (fun i (ω : ℕ → Θ) ↦ ω i) P :=
    ProbabilityTheory.iIndepFun_infinitePi (Ω := fun _ : ℕ ↦ Θ)
      (P := fun _ : ℕ ↦ (μ : Measure Θ)) (X := fun _ : ℕ ↦ id) fun _ ↦ measurable_id
  have hmap : ∀ i : ℕ, P.map (fun ω : ℕ → Θ ↦ ω i) = (μ : Measure Θ) := by
    intro i
    ext s hs
    rw [Measure.map_apply (hmeas i) hs]
    have hpre : (fun ω : ℕ → Θ ↦ ω i) ⁻¹' s = Set.pi ({i} : Finset ℕ) fun _ ↦ s := by
      ext ω
      simp
    rw [hpre, Measure.infinitePi_pi _ fun _ _ ↦ hs]
    simp
  have hae := ae_tendsto_empiricalMeasure_of_iIndepFun hmeas hindep hmap
  exact hae.exists

end EmpiricalApproximation

/-! ### Dirac Sequence Intuition and Joint Continuity in `(θ, u)` -/

section DiracAndContinuity

private lemma continuous_finset_sum_fun {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a : α ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- **Dirac evaluation (`main.tex:480`)**: evaluating `avgCost` at `MeasureTheory.diracProba θ`
reduces to `ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ)`. -/
theorem avgCost_diracProba {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {N : ℕ} (hN : 0 < N) {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} (ℓu : U → ℝ)
    {F_N : X → Θ → ℝ} (hm : MeasurabilityAssump f ℓ₀ F_N) {xBar₀ : Θ → X}
    (hx₀ : Measurable xBar₀) (u : Fin N → U) (θ : Θ) :
    avgCost hN f ℓ₀ ℓu F_N xBar₀ u (MeasureTheory.diracProba θ) =
      ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ) := by
  rw [avgCost_def]
  exact lintegral_dirac' _
    (measurable_ennreal_ofReal_totalCost_of_measurabilityAssump hN ℓu hm hx₀ u)

/-- **Weak convergence of Dirac measures (`main.tex:479`)**: if `θ_seq k → θInf` in `Θ`, then
`MeasureTheory.diracProba (θ_seq k) → MeasureTheory.diracProba θInf` in `ProbabilityMeasure Θ`. -/
theorem tendsto_diracProba_of_tendsto {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {θ_seq : ℕ → Θ} {θInf : Θ} (hθ : Tendsto θ_seq atTop (𝓝 θInf)) :
    Tendsto (fun k : ℕ ↦ MeasureTheory.diracProba (θ_seq k)) atTop
      (𝓝 (MeasureTheory.diracProba θInf)) :=
  (MeasureTheory.continuous_diracProba.tendsto θInf).comp hθ

/-- Joint continuity of `p : Θ × (Fin N → U) ↦ stateTrajectory hN f p.2 (xBar₀ p.1) p.1 n`
under `AdditionalContinuityAssump` (`main.tex:481-482`). -/
theorem continuous_stateTrajectory_prod {X U Θ : Type*} [TopologicalSpace X]
    [TopologicalSpace U] [TopologicalSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀) (n : ℕ) :
    Continuous (fun p : Θ × (Fin N → U) ↦ stateTrajectory hN f p.2 (xBar₀ p.1) p.1 n) := by
  obtain ⟨hx₀, hf, -, -⟩ := hadd
  induction n with
  | zero =>
    exact hx₀.comp continuous_fst
  | succ k ih =>
    have hstep :
        (fun p : Θ × (Fin N → U) ↦ stateTrajectory hN f p.2 (xBar₀ p.1) p.1 (k + 1)) =
          fun p : Θ × (Fin N → U) ↦
            f (stateTrajectory hN f p.2 (xBar₀ p.1) p.1 k) (extendControl hN p.2 k) p.1 := by
      ext p
      simp [stateTrajectory_def]
    rw [hstep]
    have hext : Continuous (fun p : Θ × (Fin N → U) ↦ extendControl hN p.2 k) := by
      by_cases hk : k < N
      · have hfn :
            (fun p : Θ × (Fin N → U) ↦ extendControl hN p.2 k) =
              fun p : Θ × (Fin N → U) ↦ p.2 ⟨k, hk⟩ := by
          ext p
          simp [extendControl_of_lt hN p.2 hk]
        rw [hfn]
        exact (continuous_apply (⟨k, hk⟩ : Fin N)).comp continuous_snd
      · have hfn :
            (fun p : Θ × (Fin N → U) ↦ extendControl hN p.2 k) =
              fun p : Θ × (Fin N → U) ↦ p.2 ⟨0, hN⟩ := by
          ext p
          simp [extendControl_def, hk]
        rw [hfn]
        exact (continuous_apply (⟨0, hN⟩ : Fin N)).comp continuous_snd
    exact hf.comp (ih.prodMk (hext.prodMk continuous_fst))

/-- Joint continuity of `(θ, u) ↦ totalCost0 hN f ℓ₀ F_N u (xBar₀ θ) θ` under
`AdditionalContinuityAssump` (`main.tex:481-482`). -/
theorem continuous_totalCost0_prod {X U Θ : Type*} [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀) :
    Continuous (fun p : Θ × (Fin N → U) ↦ totalCost0 hN f ℓ₀ F_N p.2 (xBar₀ p.1) p.1) := by
  have htraj := continuous_stateTrajectory_prod hN hadd
  obtain ⟨-, -, hℓ₀, hF⟩ := hadd
  have hsum :
      Continuous (fun p : Θ × (Fin N → U) ↦
        ∑ n : Fin N, ℓ₀ (stateTrajectory hN f p.2 (xBar₀ p.1) p.1 n) (p.2 n) p.1) :=
    continuous_finset_sum_fun Finset.univ fun n _ ↦
      hℓ₀.comp ((htraj n).prodMk (((continuous_apply n).comp continuous_snd).prodMk continuous_fst))
  have hterm :
      Continuous (fun p : Θ × (Fin N → U) ↦
        F_N (stateTrajectory hN f p.2 (xBar₀ p.1) p.1 N) p.1) :=
    hF.comp ((htraj N).prodMk continuous_fst)
  exact hsum.add hterm

/-- Joint continuity of `(θ, u) ↦ totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ` under
`AdditionalContinuityAssump` and continuity of `ℓu` (`main.tex:481-482`). -/
theorem continuous_totalCost_prod {X U Θ : Type*} [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀) (hℓu : Continuous ℓu) :
    Continuous (fun p : Θ × (Fin N → U) ↦ totalCost hN f ℓ₀ ℓu F_N p.2 (xBar₀ p.1) p.1) := by
  have heq :
      (fun p : Θ × (Fin N → U) ↦ totalCost hN f ℓ₀ ℓu F_N p.2 (xBar₀ p.1) p.1) =
        fun p : Θ × (Fin N → U) ↦
          (∑ n : Fin N, ℓu (p.2 n)) + totalCost0 hN f ℓ₀ F_N p.2 (xBar₀ p.1) p.1 := by
    ext p
    exact totalCost_eq_sum_add_totalCost0 hN f ℓ₀ ℓu F_N p.2 (xBar₀ p.1) p.1
  rw [heq]
  have hsum_u : Continuous (fun p : Θ × (Fin N → U) ↦ ∑ n : Fin N, ℓu (p.2 n)) :=
    continuous_finset_sum_fun Finset.univ fun n _ ↦
      hℓu.comp ((continuous_apply n).comp continuous_snd)
  exact hsum_u.add (continuous_totalCost0_prod hN hadd)

end DiracAndContinuity

/-! ### Sufficient Conditions for Assumption 6 (`IntegralTermsConvergenceAssump`) -/

section SufficientConditionsForAssumption6

/-- Continuity in `θ` of the stage cost `φ_n(θ) = ℓ₀(ϕ_u(n), u(n), θ)` under
`AdditionalContinuityAssump` (`main.tex:501, 513`). -/
theorem continuous_stageCost_theta {X U Θ : Type*} [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀) (u : Fin N → U) (n : Fin N) :
    Continuous (fun θ : Θ ↦ ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) := by
  have htraj :
      Continuous (fun θ : Θ ↦ stateTrajectory hN f u (xBar₀ θ) θ n) :=
    (continuous_stateTrajectory_prod hN hadd n).comp (continuous_id.prodMk continuous_const)
  exact hadd.2.2.1.comp (htraj.prodMk (continuous_const.prodMk continuous_id))

/-- Continuity in `θ` of the terminal cost `φ_N(θ) = F_N(ϕ_u(N), θ)` under
`AdditionalContinuityAssump` (`main.tex:505, 513`). -/
theorem continuous_terminalCost_theta {X U Θ : Type*} [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀) (u : Fin N → U) :
    Continuous (fun θ : Θ ↦ F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) := by
  have htraj :
      Continuous (fun θ : Θ ↦ stateTrajectory hN f u (xBar₀ θ) θ N) :=
    (continuous_stateTrajectory_prod hN hadd N).comp (continuous_id.prodMk continuous_const)
  exact hadd.2.2.2.comp (htraj.prodMk continuous_id)

private lemma tendsto_lintegral_ofReal_of_compactSpace {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {μ_seq : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ}
    (hμ : Tendsto μ_seq atTop (𝓝 μ)) {φ : Θ → ℝ} (hφ_cont : Continuous φ)
    (hφ_nonneg : ∀ θ, 0 ≤ φ θ) :
    Tendsto (fun k : ℕ ↦ ∫⁻ θ, ENNReal.ofReal (φ θ) ∂(μ_seq k : Measure Θ)) atTop
      (𝓝 (∫⁻ θ, ENNReal.ofReal (φ θ) ∂(μ : Measure Θ))) := by
  let b : BoundedContinuousFunction Θ ℝ := BoundedContinuousFunction.mkOfCompact ⟨φ, hφ_cont⟩
  have hb_eq : ∀ ν : ProbabilityMeasure Θ,
      (∫⁻ θ, ENNReal.ofReal (φ θ) ∂(ν : Measure Θ)) =
        ENNReal.ofReal (∫ θ, b θ ∂(ν : Measure Θ)) := by
    intro ν
    have hb_apply : (fun θ ↦ b θ) = φ := rfl
    rw [← hb_apply]
    exact (ofReal_integral_eq_lintegral_ofReal (b.integrable _)
      (Eventually.of_forall hφ_nonneg)).symm
  simp_rw [hb_eq]
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) b
  exact (ENNReal.continuous_ofReal.tendsto _).comp hint

/-- **Lemma 6 (`main.tex:508-516`, Compact `Θ` implies Assumption 6)**: when `Θ` is compact,
`AdditionalContinuityAssump` and weak convergence `μ_seq → μ` imply
`IntegralTermsConvergenceAssump`. -/
theorem integralTermsConvergenceAssump_of_compactSpace {X U Θ : Type*} [TopologicalSpace X]
    [TopologicalSpace U] [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀)
    (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ)
    {μ_seq : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ}
    (hμ : Tendsto μ_seq atTop (𝓝 μ)) :
    IntegralTermsConvergenceAssump hN f ℓ₀ F_N xBar₀ μ_seq μ := by
  intro u
  refine ⟨fun n ↦ ?_, ?_⟩
  · exact tendsto_lintegral_ofReal_of_compactSpace hμ
      (continuous_stageCost_theta hN hadd u n) (fun θ ↦ hℓ₀_nonneg _ _ θ)
  · exact tendsto_lintegral_ofReal_of_compactSpace hμ
      (continuous_terminalCost_theta hN hadd u) (fun θ ↦ hF_nonneg _ θ)

private lemma tendsto_lintegral_ofReal_of_uniformIntegrable {Θ : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {μ_seq : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ}
    (hμ : Tendsto μ_seq atTop (𝓝 μ)) {φ : Θ → ℝ} (hφ_cont : Continuous φ)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ M : ℝ≥0, ∀ᶠ k in atTop,
        ∫⁻ θ in {θ : Θ | (M : ℝ≥0∞) ≤ ENNReal.ofReal (φ θ)},
          ENNReal.ofReal (φ θ) ∂(μ_seq k : Measure Θ) ≤ ε) :
    Tendsto (fun k : ℕ ↦ ∫⁻ θ, ENNReal.ofReal (φ θ) ∂(μ_seq k : Measure Θ)) atTop
      (𝓝 (∫⁻ θ, ENNReal.ofReal (φ θ) ∂(μ : Measure Θ))) := by
  let g : Θ → ℝ≥0 := fun θ ↦ Real.toNNReal (φ θ)
  have hg_cont : Continuous g := continuous_real_toNNReal.comp hφ_cont
  have hg_coe : ∀ θ : Θ, ((g θ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (φ θ) := fun _ ↦ rfl
  simp_rw [← hg_coe, ENNReal.coe_le_coe] at htail
  simp_rw [← hg_coe]
  have hμ_fin : Tendsto (fun k ↦ (μ_seq k).toFiniteMeasure) atTop (𝓝 μ.toFiniteMeasure) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto μ).comp hμ
  exact TauCeti.tendsto_lintegral_of_forall_exists_setLIntegral_le hg_cont hμ_fin htail

/-- **Lemma 7 (`main.tex:519-543`, Uniform integrability implies Assumption 6)**: if for every
control `u`, the stage and terminal cost functions `φ_n(θ)` are uniformly integrable along
`μ_seq` (`∀ ε > 0, ∃ M : ℝ≥0, ∀ᶠ k in atTop, ∫⁻ θ in {θ | M ≤ ENNReal.ofReal (φ_n θ)}, ... ≤ ε`),
then `IntegralTermsConvergenceAssump` holds. -/
theorem integralTermsConvergenceAssump_of_uniformIntegrable {X U Θ : Type*} [TopologicalSpace X]
    [TopologicalSpace U] [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀)
    {μ_seq : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ}
    (hμ : Tendsto μ_seq atTop (𝓝 μ))
    (hui_stage : ∀ (u : Fin N → U) (n : Fin N) (ε : ℝ≥0∞), 0 < ε →
      ∃ M : ℝ≥0, ∀ᶠ k in atTop,
        ∫⁻ θ in {θ : Θ | (M : ℝ≥0∞) ≤
          ENNReal.ofReal (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ)},
          ENNReal.ofReal (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ)
            ∂(μ_seq k : Measure Θ) ≤ ε)
    (hui_term : ∀ (u : Fin N → U) (ε : ℝ≥0∞), 0 < ε →
      ∃ M : ℝ≥0, ∀ᶠ k in atTop,
        ∫⁻ θ in {θ : Θ | (M : ℝ≥0∞) ≤
          ENNReal.ofReal (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ)},
          ENNReal.ofReal (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ)
            ∂(μ_seq k : Measure Θ) ≤ ε) :
    IntegralTermsConvergenceAssump hN f ℓ₀ F_N xBar₀ μ_seq μ := by
  intro u
  refine ⟨fun n ↦ ?_, ?_⟩
  · exact tendsto_lintegral_ofReal_of_uniformIntegrable hμ
      (continuous_stageCost_theta hN hadd u n) (hui_stage u n)
  · exact tendsto_lintegral_ofReal_of_uniformIntegrable hμ
      (continuous_terminalCost_theta hN hadd u) (hui_term u)

private lemma forall_exists_setLIntegral_le_of_tendsto_limsup {Θ : Type*} [MeasurableSpace Θ]
    {μ_seq : ℕ → ProbabilityMeasure Θ} {g : Θ → ℝ≥0∞}
    (htail : Tendsto
      (fun M : ℝ≥0 ↦
        limsup (fun k : ℕ ↦
          ∫⁻ θ in {θ : Θ | (M : ℝ≥0∞) < g θ}, g θ ∂(μ_seq k : Measure Θ)) atTop)
      atTop (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ M : ℝ≥0, ∀ᶠ k in atTop,
        ∫⁻ θ in {θ : Θ | (M : ℝ≥0∞) ≤ g θ}, g θ ∂(μ_seq k : Measure Θ) ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hev_M : ∀ᶠ M : ℝ≥0 in atTop,
      limsup (fun k : ℕ ↦
        ∫⁻ θ in {θ : Θ | (M : ℝ≥0∞) < g θ}, g θ ∂(μ_seq k : Measure Θ)) atTop <
        (δ : ℝ≥0∞) :=
    htail.eventually (Iio_mem_nhds hδ_pos)
  obtain ⟨M₀, hM₀⟩ := hev_M.exists
  refine ⟨M₀ + 1, ?_⟩
  have hev_k : ∀ᶠ k in atTop,
      (∫⁻ θ in {θ : Θ | (M₀ : ℝ≥0∞) < g θ}, g θ ∂(μ_seq k : Measure Θ)) < (δ : ℝ≥0∞) :=
    eventually_lt_of_limsup_lt hM₀ (by isBoundedDefault)
  filter_upwards [hev_k] with k hk
  have hsub :
      {θ : Θ | ((M₀ + 1 : ℝ≥0) : ℝ≥0∞) ≤ g θ} ⊆ {θ : Θ | (M₀ : ℝ≥0∞) < g θ} := by
    intro θ hθ
    rw [Set.mem_ofPred_eq] at hθ ⊢
    exact (ENNReal.coe_lt_coe.mpr (lt_add_one M₀)).trans_le hθ
  exact (lintegral_mono_set hsub).trans (hk.le.trans hδ_lt.le)

/-- **Lemma 7 (`main.tex:519-526`, `lim_{M→∞} limsup_k` form)**: vanishing of the
`lim_{M → ∞} limsup_{k → ∞}` upper-tail integrals implies `IntegralTermsConvergenceAssump`. -/
theorem integralTermsConvergenceAssump_of_tendsto_limsup_tail {X U Θ : Type*}
    [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀)
    {μ_seq : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ}
    (hμ : Tendsto μ_seq atTop (𝓝 μ))
    (hui_stage : ∀ (u : Fin N → U) (n : Fin N),
      Tendsto
        (fun M : ℝ≥0 ↦
          limsup (fun k : ℕ ↦
            ∫⁻ θ in {θ : Θ | (M : ℝ≥0∞) <
              ENNReal.ofReal (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ)},
              ENNReal.ofReal (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ)
                ∂(μ_seq k : Measure Θ)) atTop)
        atTop (𝓝 0))
    (hui_term : ∀ u : Fin N → U,
      Tendsto
        (fun M : ℝ≥0 ↦
          limsup (fun k : ℕ ↦
            ∫⁻ θ in {θ : Θ | (M : ℝ≥0∞) <
              ENNReal.ofReal (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ)},
              ENNReal.ofReal (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ)
                ∂(μ_seq k : Measure Θ)) atTop)
        atTop (𝓝 0)) :
    IntegralTermsConvergenceAssump hN f ℓ₀ F_N xBar₀ μ_seq μ :=
  integralTermsConvergenceAssump_of_uniformIntegrable hN hadd hμ
    (fun u n ↦ forall_exists_setLIntegral_le_of_tendsto_limsup (hui_stage u n))
    (fun u ↦ forall_exists_setLIntegral_le_of_tendsto_limsup (hui_term u))

end SufficientConditionsForAssumption6

/-! ### $\Gamma$-Convergence and Convergence of Infima and Minimisers -/

section GammaConvergenceAndMinimizers

private lemma lowerSemicontinuous_ennreal_ofReal_comp {U : Type*} [TopologicalSpace U]
    {g : U → ℝ} (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun v : U ↦ ENNReal.ofReal (g v)) := by
  intro v y hy
  have hy_ne_top : y ≠ ⊤ := ne_top_of_lt hy
  have hy_lt : y.toReal < g v := by
    have h1 : ENNReal.ofReal y.toReal < ENNReal.ofReal (g v) := by
      simpa only [ENNReal.ofReal_toReal hy_ne_top] using hy
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp h1
  filter_upwards [hg v y.toReal hy_lt] with w hw
  have h1 : ENNReal.ofReal y.toReal < ENNReal.ofReal (g w) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hw
  simpa only [ENNReal.ofReal_toReal hy_ne_top] using h1

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [zero_add] using ha0.add hs0

private lemma tendsto_finset_sum_ennreal {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞}
    {a : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma lintegral_ofReal_le_lintegral_ofReal_add_of_abs_sub_le {Θ : Type*}
    [MeasurableSpace Θ] (μ : ProbabilityMeasure Θ) {g₁ g₂ : Θ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hg₂ : ∀ θ, 0 ≤ g₂ θ) (hdiff : ∀ θ, |g₁ θ - g₂ θ| ≤ ε) :
    (∫⁻ θ, ENNReal.ofReal (g₁ θ) ∂(μ : Measure Θ)) ≤
      (∫⁻ θ, ENNReal.ofReal (g₂ θ) ∂(μ : Measure Θ)) + ENNReal.ofReal ε := by
  have hpoint : ∀ θ : Θ, ENNReal.ofReal (g₁ θ) ≤ ENNReal.ofReal (g₂ θ) + ENNReal.ofReal ε := by
    intro θ
    have hsub : g₁ θ - g₂ θ ≤ ε := (le_abs_self (g₁ θ - g₂ θ)).trans (hdiff θ)
    have h1 : g₁ θ ≤ g₂ θ + ε := by linarith
    calc
      ENNReal.ofReal (g₁ θ) ≤ ENNReal.ofReal (g₂ θ + ε) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (g₂ θ) + ENNReal.ofReal ε := ENNReal.ofReal_add (hg₂ θ) hε
  calc
    (∫⁻ θ, ENNReal.ofReal (g₁ θ) ∂(μ : Measure Θ))
        ≤ ∫⁻ θ, (ENNReal.ofReal (g₂ θ) + ENNReal.ofReal ε) ∂(μ : Measure Θ) :=
          lintegral_mono hpoint
    _ = (∫⁻ θ, ENNReal.ofReal (g₂ θ) ∂(μ : Measure Θ)) +
          ∫⁻ _ : Θ, ENNReal.ofReal ε ∂(μ : Measure Θ) :=
          lintegral_add_right _ measurable_const
    _ = (∫⁻ θ, ENNReal.ofReal (g₂ θ) ∂(μ : Measure Θ)) + ENNReal.ofReal ε := by
          rw [lintegral_const, measure_univ, mul_one]

private lemma tendsto_isClassK_of_tendsto_zero {α : ℝ → ℝ} (hα : ODE.IsClassK α)
    {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun k ↦ α (d k)) atTop (𝓝 0) := by
  have hwithin : Tendsto d atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within d hd (Eventually.of_forall hd0)
  have hcont : Tendsto (fun k ↦ α (d k)) atTop (𝓝 (α 0)) :=
    (hα.1 0 le_rfl).tendsto.comp hwithin
  simpa only [hα.map_zero] using hcont

private lemma sum_liminf_ennreal_le {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    (∑ i ∈ s, liminf (f i) atTop) ≤ liminf (fun k ↦ ∑ i ∈ s, f i k) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add_right ih _).trans (ENNReal.le_liminf_add (f a) fun k ↦ ∑ i ∈ s, f i k)

/-- **Remark (`main.tex:616-619`, $\Gamma$-$\liminf$ inequality without Assumption 6)**: under
Assumptions 1, 2, and 5 (`TransitionContinuityAssump`, `LossContinuityAssump`,
`AdditionalContinuityAssump`), Borel product measurability, nonnegativity of `ℓ₀`, `ℓu`, `F_N`,
and weak convergence `μ_seq → μ`, the $\Gamma$-$\liminf$ inequality holds for every
`u_seq → uStar` without requiring `IntegralTermsConvergenceAssump`. -/
theorem liminf_avgCost_le_of_tendsto {X U Θ : Type*} [MetricSpace X] [MetricSpace U]
    [MetricSpace Θ] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopologyEither X Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hf : TransitionContinuityAssump f) (hℓ : LossContinuityAssump ℓ₀ ℓu F_N)
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀)
    (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hℓu_nonneg : ∀ u, 0 ≤ ℓu u)
    (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ)
    {μ_seq : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ}
    (hμ : Tendsto μ_seq atTop (𝓝 μ))
    {u_seq : ℕ → Fin N → U} {uStar : Fin N → U}
    (hu : Tendsto u_seq atTop (𝓝 uStar)) :
    avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar μ ≤
      liminf (fun k : ℕ ↦ avgCost hN f ℓ₀ ℓu F_N xBar₀ (u_seq k) (μ_seq k)) atTop := by
  have hm : MeasurabilityAssump f ℓ₀ F_N := measurabilityAssump_of_additionalContinuityAssump hadd
  have hx₀ : Measurable xBar₀ := hadd.1.measurable
  have hu_coord : ∀ m : Fin N, Tendsto (fun k ↦ u_seq k m) atTop (𝓝 (uStar m)) :=
    fun m ↦ ((continuous_apply m).tendsto uStar).comp hu
  have hdist_zero : ∀ m : Fin N, Tendsto (fun k ↦ dist (uStar m) (u_seq k m)) atTop (𝓝 0) := by
    intro m
    have h1 := tendsto_iff_dist_tendsto_zero.mp (hu_coord m)
    simpa only [dist_comm] using h1
  -- 1. Terminal cost integral term via Fatou's lemma for weak convergence
  obtain ⟨γ_F, hγF, hbound_F⟩ := terminalCost_dist_le_sum hN hf hℓ
  let ε_F : ℕ → ℝ := fun k ↦ ∑ m : Fin N, γ_F m (dist (uStar m) (u_seq k m))
  have hεF_nonneg : ∀ k, 0 ≤ ε_F k :=
    fun k ↦ Finset.sum_nonneg fun m _ ↦ (hγF m).isClassK.nonneg dist_nonneg
  have hεF_tendsto : Tendsto (fun k ↦ ENNReal.ofReal (ε_F k)) atTop (𝓝 0) := by
    have h0 : Tendsto ε_F atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun m _ ↦
        tendsto_isClassK_of_tendsto_zero (hγF m).isClassK (fun _ ↦ dist_nonneg) (hdist_zero m)
    have hcomp : Tendsto (fun k ↦ ENNReal.ofReal (ε_F k)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
    simpa only [ENNReal.ofReal_zero] using hcomp
  have hF_weak :
      (∫⁻ θ, ENNReal.ofReal (F_N (stateTrajectory hN f uStar (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) ≤
        liminf (fun k ↦ ∫⁻ θ, ENNReal.ofReal
          (F_N (stateTrajectory hN f uStar (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ)) atTop := by
    have hcont_F :
        Continuous (fun θ ↦ ENNReal.ofReal (F_N (stateTrajectory hN f uStar (xBar₀ θ) θ N) θ)) :=
      ENNReal.continuous_ofReal.comp (continuous_terminalCost_theta hN hadd uStar)
    exact TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hcont_F.lowerSemicontinuous hμ
  have hF_liminf :
      (∫⁻ θ, ENNReal.ofReal (F_N (stateTrajectory hN f uStar (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) ≤
        liminf (fun k ↦ ∫⁻ θ, ENNReal.ofReal
          (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ)
            ∂(μ_seq k : Measure Θ)) atTop := by
    refine hF_weak.trans ?_
    have hstep :
        ∀ k : ℕ,
          (∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f uStar (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ)) ≤
          (∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ)) +
            ENNReal.ofReal (ε_F k) :=
      fun k ↦ lintegral_ofReal_le_lintegral_ofReal_add_of_abs_sub_le (μ_seq k)
        (hεF_nonneg k) (fun θ ↦ hF_nonneg _ θ) (fun θ ↦ hbound_F (xBar₀ θ) θ uStar (u_seq k))
    refine (liminf_le_liminf (Eventually.of_forall hstep)).trans ?_
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hev_c : ∀ᶠ k in atTop, ENNReal.ofReal (ε_F k) ≤ (δ : ℝ≥0∞) :=
      hεF_tendsto.eventually (Iic_mem_nhds (ENNReal.coe_pos.mpr hδ))
    have hev_le :
        ∀ᶠ k in atTop,
          (∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ)) +
            ENNReal.ofReal (ε_F k) ≤
          (∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ)) +
            (δ : ℝ≥0∞) := by
      filter_upwards [hev_c] with k hk
      exact add_le_add_right hk _
    have hmono : Monotone (fun x : ℝ≥0∞ ↦ x + (δ : ℝ≥0∞)) := fun _ _ h ↦ add_le_add_left h _
    have hadd_lim :
        liminf (fun k ↦
          (∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ)) +
            (δ : ℝ≥0∞)) atTop =
        liminf (fun k ↦ ∫⁻ θ, ENNReal.ofReal
          (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ)) atTop +
          (δ : ℝ≥0∞) :=
      (hmono.map_liminf_of_continuousAt _ (continuous_id.add continuous_const).continuousAt).symm
    exact (liminf_le_liminf hev_le).trans_eq hadd_lim
  -- 2. Pure-control penalty sum
  have hℓu_lsc : LowerSemicontinuous (fun v : U ↦ ENNReal.ofReal (ℓu v)) :=
    lowerSemicontinuous_ennreal_ofReal_comp hℓ.2.1
  have hℓu_liminf :
      (∑ n : Fin N, ENNReal.ofReal (ℓu (uStar n))) ≤
        liminf (fun k ↦ ∑ n : Fin N, ENNReal.ofReal (ℓu (u_seq k n))) atTop := by
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_liminf_ennreal_le Finset.univ _)
    exact (lowerSemicontinuous_iff_seq.mp hℓu_lsc) (fun k ↦ u_seq k n) (uStar n) (hu_coord n)
  -- 3. Stage-cost integral sum
  have hℓ₀_liminf :
      (∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
        (ℓ₀ (stateTrajectory hN f uStar (xBar₀ θ) θ n) (uStar n) θ) ∂(μ : Measure Θ)) ≤
        liminf (fun k ↦ ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
          (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
            ∂(μ_seq k : Measure Θ)) atTop := by
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_liminf_ennreal_le Finset.univ _)
    obtain ⟨α_n, hαn, hbound_n⟩ := stageCost_dist_le_sum_of_lt hN hf hℓ n
    let ε_n : ℕ → ℝ := fun k ↦
      ∑ m : Fin (n.1 + 1), α_n m
        (dist (uStar ⟨m.1, Nat.lt_of_lt_of_le m.2 n.2⟩) (u_seq k ⟨m.1, Nat.lt_of_lt_of_le m.2 n.2⟩))
    have hεn_nonneg : ∀ k, 0 ≤ ε_n k :=
      fun k ↦ Finset.sum_nonneg fun m _ ↦ (hαn m).isClassK.nonneg dist_nonneg
    have hεn_tendsto : Tendsto (fun k ↦ ENNReal.ofReal (ε_n k)) atTop (𝓝 0) := by
      have h0 : Tendsto ε_n atTop (𝓝 0) :=
        tendsto_finset_sum_zero Finset.univ fun m _ ↦
          tendsto_isClassK_of_tendsto_zero (hαn m).isClassK (fun _ ↦ dist_nonneg)
            (hdist_zero ⟨m.1, Nat.lt_of_lt_of_le m.2 n.2⟩)
      have hcomp : Tendsto (fun k ↦ ENNReal.ofReal (ε_n k)) atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp h0
      simpa only [ENNReal.ofReal_zero] using hcomp
    have hn_weak :
        (∫⁻ θ, ENNReal.ofReal
          (ℓ₀ (stateTrajectory hN f uStar (xBar₀ θ) θ n) (uStar n) θ) ∂(μ : Measure Θ)) ≤
          liminf (fun k ↦ ∫⁻ θ, ENNReal.ofReal
            (ℓ₀ (stateTrajectory hN f uStar (xBar₀ θ) θ n) (uStar n) θ)
              ∂(μ_seq k : Measure Θ)) atTop :=
      TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure
        (ENNReal.continuous_ofReal.comp
          (continuous_stageCost_theta hN hadd uStar n)).lowerSemicontinuous
        hμ
    refine hn_weak.trans ?_
    have hstep :
        ∀ k : ℕ,
          (∫⁻ θ, ENNReal.ofReal
            (ℓ₀ (stateTrajectory hN f uStar (xBar₀ θ) θ n) (uStar n) θ)
              ∂(μ_seq k : Measure Θ)) ≤
          (∫⁻ θ, ENNReal.ofReal
            (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
              ∂(μ_seq k : Measure Θ)) + ENNReal.ofReal (ε_n k) :=
      fun k ↦ lintegral_ofReal_le_lintegral_ofReal_add_of_abs_sub_le (μ_seq k)
        (hεn_nonneg k) (fun θ ↦ hℓ₀_nonneg _ _ θ) (fun θ ↦ hbound_n (xBar₀ θ) θ uStar (u_seq k))
    refine (liminf_le_liminf (Eventually.of_forall hstep)).trans ?_
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hev_c : ∀ᶠ k in atTop, ENNReal.ofReal (ε_n k) ≤ (δ : ℝ≥0∞) :=
      hεn_tendsto.eventually (Iic_mem_nhds (ENNReal.coe_pos.mpr hδ))
    have hev_le :
        ∀ᶠ k in atTop,
          (∫⁻ θ, ENNReal.ofReal
            (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
              ∂(μ_seq k : Measure Θ)) + ENNReal.ofReal (ε_n k) ≤
          (∫⁻ θ, ENNReal.ofReal
            (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
              ∂(μ_seq k : Measure Θ)) + (δ : ℝ≥0∞) := by
      filter_upwards [hev_c] with k hk
      exact add_le_add_right hk _
    have hmono : Monotone (fun x : ℝ≥0∞ ↦ x + (δ : ℝ≥0∞)) := fun _ _ h ↦ add_le_add_left h _
    have hadd_lim :
        liminf (fun k ↦
          (∫⁻ θ, ENNReal.ofReal
            (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
              ∂(μ_seq k : Measure Θ)) + (δ : ℝ≥0∞)) atTop =
        liminf (fun k ↦ ∫⁻ θ, ENNReal.ofReal
          (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
            ∂(μ_seq k : Measure Θ)) atTop + (δ : ℝ≥0∞) :=
      (hmono.map_liminf_of_continuousAt _ (continuous_id.add continuous_const).continuousAt).symm
    exact (liminf_le_liminf hev_le).trans_eq hadd_lim
  -- Combine via superadditivity of `liminf` on `ℝ≥0∞`
  have hdecomp :
      ∀ (u : Fin N → U) (ν : ProbabilityMeasure Θ),
        avgCost hN f ℓ₀ ℓu F_N xBar₀ u ν =
          (∫⁻ θ, ENNReal.ofReal (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) ∂(ν : Measure Θ)) +
            (∑ n : Fin N, ENNReal.ofReal (ℓu (u n))) +
            ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
              (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) ∂(ν : Measure Θ) :=
    fun u ν ↦ avgCost_eq_lintegral_finalCost_add_sum_of_measurabilityAssump
      hN hm hx₀ hℓ₀_nonneg hℓu_nonneg hF_nonneg u ν
  simp only [hdecomp]
  calc
    (∫⁻ θ, ENNReal.ofReal (F_N (stateTrajectory hN f uStar (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) +
        (∑ n : Fin N, ENNReal.ofReal (ℓu (uStar n))) +
        ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
          (ℓ₀ (stateTrajectory hN f uStar (xBar₀ θ) θ n) (uStar n) θ) ∂(μ : Measure Θ)
      ≤ (liminf (fun k ↦ ∫⁻ θ, ENNReal.ofReal
          (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ)) atTop +
          liminf (fun k ↦ ∑ n : Fin N, ENNReal.ofReal (ℓu (u_seq k n))) atTop) +
          liminf (fun k ↦ ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
            (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
              ∂(μ_seq k : Measure Θ)) atTop :=
        add_le_add (add_le_add hF_liminf hℓu_liminf) hℓ₀_liminf
    _ ≤ liminf (fun k ↦
          (∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ)) +
            ∑ n : Fin N, ENNReal.ofReal (ℓu (u_seq k n))) atTop +
          liminf (fun k ↦ ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
            (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
              ∂(μ_seq k : Measure Θ)) atTop :=
        add_le_add_left (ENNReal.le_liminf_add _ _) _
    _ ≤ liminf (fun k ↦
          (∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ)) +
            (∑ n : Fin N, ENNReal.ofReal (ℓu (u_seq k n))) +
            ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
              (ℓ₀ (stateTrajectory hN f (u_seq k) (xBar₀ θ) θ n) (u_seq k n) θ)
                ∂(μ_seq k : Measure Θ)) atTop :=
        ENNReal.le_liminf_add _ _

/-- **Theorem 2 (`\label{thm:dteoc:GammaConvergence}`, `main.tex:546-549`)**: under Assumptions 1,
2, 5, and 6, Borel product measurability, nonnegativity of `ℓ₀`, `ℓu`, `F_N`, and weak convergence
`μ_seq → μ`, the approximating ensemble average cost functionals
`fun k u ↦ (avgCost hN f ℓ₀ ℓu F_N xBar₀ u (μ_seq k) : EReal)` $\Gamma$-converge to
`fun u ↦ (avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ : EReal)` in the product topology on `Fin N → U`. -/
theorem tendstoGamma_avgCost {X U Θ : Type*} [MetricSpace X] [MetricSpace U]
    [MetricSpace Θ] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopologyEither X Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hf : TransitionContinuityAssump f) (hℓ : LossContinuityAssump ℓ₀ ℓu F_N)
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀)
    (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hℓu_nonneg : ∀ u, 0 ≤ ℓu u)
    (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ)
    {μ_seq : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ}
    (hμ : Tendsto μ_seq atTop (𝓝 μ))
    (hint : IntegralTermsConvergenceAssump hN f ℓ₀ F_N xBar₀ μ_seq μ) :
    TauCeti.TendstoGamma
      (fun (k : ℕ) (u : Fin N → U) ↦ (avgCost hN f ℓ₀ ℓu F_N xBar₀ u (μ_seq k) : EReal))
      (fun u : Fin N → U ↦ (avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ : EReal)) where
  le_liminf uStar u_seq hu := by
    have hlim := liminf_avgCost_le_of_tendsto hN hf hℓ hadd hℓ₀_nonneg hℓu_nonneg hF_nonneg hμ hu
    have h1 := (EReal.coe_ennreal_strictMono.monotone.map_liminf_of_continuousAt
      (F := atTop) (a := fun k ↦ avgCost hN f ℓ₀ ℓu F_N xBar₀ (u_seq k) (μ_seq k))
      (f_cont := continuous_coe_ennreal_ereal.continuousAt)
      (by isBoundedDefault) (by isBoundedDefault)).symm
    exact h1 ▸ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlim
  exists_tendsto_limsup_le uStar := by
    refine ⟨fun _ ↦ uStar, tendsto_const_nhds, ?_⟩
    have hm : MeasurabilityAssump f ℓ₀ F_N :=
      measurabilityAssump_of_additionalContinuityAssump hadd
    have hx₀ : Measurable xBar₀ := hadd.1.measurable
    obtain ⟨hstage_lim, hterm_lim⟩ := hint uStar
    have hdecomp :
        ∀ ν : ProbabilityMeasure Θ,
          avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar ν =
            (∫⁻ θ, ENNReal.ofReal
              (F_N (stateTrajectory hN f uStar (xBar₀ θ) θ N) θ) ∂(ν : Measure Θ)) +
              (∑ n : Fin N, ENNReal.ofReal (ℓu (uStar n))) +
              ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
                (ℓ₀ (stateTrajectory hN f uStar (xBar₀ θ) θ n) (uStar n) θ) ∂(ν : Measure Θ) :=
      fun ν ↦ avgCost_eq_lintegral_finalCost_add_sum_of_measurabilityAssump
        hN hm hx₀ hℓ₀_nonneg hℓu_nonneg hF_nonneg uStar ν
    have ht_ennreal :
        Tendsto (fun k : ℕ ↦ avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar (μ_seq k)) atTop
          (𝓝 (avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar μ)) := by
      simp_rw [hdecomp]
      exact (hterm_lim.add tendsto_const_nhds).add
        (tendsto_finset_sum_ennreal Finset.univ fun n _ ↦ hstage_lim n)
    have ht_ereal :
        Tendsto (fun k : ℕ ↦ (avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar (μ_seq k) : EReal)) atTop
          (𝓝 (avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar μ : EReal)) :=
      (continuous_coe_ennreal_ereal.tendsto _).comp ht_ennreal
    exact ht_ereal.limsup_eq.le

/-- Uniform equicoercivity of the family `k ↦ avgCost hN f ℓ₀ ℓu F_N xBar₀ · (μ_seq k)` under
Assumption 4 (`StageCostCoercivityAssump ℓ₀ ℓu`) and nonnegativity of `F_N`. -/
theorem equicoercive_avgCost_of_stageCostCoercivityAssump {X U Θ : Type*} [TopologicalSpace U]
    [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ}
    (hcoerc : StageCostCoercivityAssump ℓ₀ ℓu) (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ)
    (xBar₀ : Θ → X) (μ_seq : ℕ → ProbabilityMeasure Θ) :
    TauCeti.Equicoercive
      (fun (k : ℕ) (u : Fin N → U) ↦ (avgCost hN f ℓ₀ ℓu F_N xBar₀ u (μ_seq k) : EReal)) := by
  obtain ⟨r, hr_nonneg, hr_coerc, hr_le⟩ := hcoerc
  have hsum_coerc := isCoerciveFunctional_sum_of_isCoerciveFunctional (N := N) hr_coerc
  rw [TauCeti.equicoercive_coe_ennreal_iff_nnreal]
  intro t
  refine ⟨closure {u : Fin N → U | ∑ n : Fin N, ENNReal.ofReal (r (u n)) ≤ (t : ℝ≥0∞)},
    TauCeti.isCoerciveFunctional_iff_nnreal.mp hsum_coerc t, fun k u hu ↦ ?_⟩
  refine subset_closure ?_
  exact (sum_le_avgCost hN hF_nonneg hr_nonneg hr_le xBar₀ u (μ_seq k)).trans hu

/-- **Corollary 1, Part 1 (`\label{cor:ecc:convOfMin}`, `main.tex:625`)**: under Assumptions 1, 2,
4, 5, and 6, Borel product measurability, nonnegativity of `ℓ₀`, `ℓu`, `F_N`, and weak convergence
`μ_seq → μ`, the optimal values `valueFunc hN f ℓ₀ ℓu F_N xBar₀ (μ_seq k)` converge to
`valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ`. -/
theorem tendsto_valueFunc_of_tendsto {X U Θ : Type*} [MetricSpace X] [MetricSpace U]
    [MetricSpace Θ] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopologyEither X Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hf : TransitionContinuityAssump f) (hℓ : LossContinuityAssump ℓ₀ ℓu F_N)
    (hcoerc : StageCostCoercivityAssump ℓ₀ ℓu)
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀)
    (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hℓu_nonneg : ∀ u, 0 ≤ ℓu u)
    (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ)
    {μ_seq : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ}
    (hμ : Tendsto μ_seq atTop (𝓝 μ))
    (hint : IntegralTermsConvergenceAssump hN f ℓ₀ F_N xBar₀ μ_seq μ) :
    Tendsto (fun k : ℕ ↦ valueFunc hN f ℓ₀ ℓu F_N xBar₀ (μ_seq k)) atTop
      (𝓝 (valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ)) := by
  have hGamma := tendstoGamma_avgCost hN hf hℓ hadd hℓ₀_nonneg hℓu_nonneg hF_nonneg hμ hint
  have hEqui :=
    equicoercive_avgCost_of_stageCostCoercivityAssump hN (f := f) hcoerc hF_nonneg xBar₀ μ_seq
  have hInf := hGamma.tendsto_iInf hEqui
  have hcoe_iInf :
      ∀ ν : ProbabilityMeasure Θ,
        (⨅ u : Fin N → U, (avgCost hN f ℓ₀ ℓu F_N xBar₀ u ν : EReal)) =
          (valueFunc hN f ℓ₀ ℓu F_N xBar₀ ν : EReal) := by
    intro ν
    rw [valueFunc_def]
    refine le_antisymm ?_
      (le_iInf fun u ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le _ u))
    generalize hm_def : (⨅ u : Fin N → U, (avgCost hN f ℓ₀ ℓu F_N xBar₀ u ν : EReal)) = m
    induction m using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      have hm_le : ∀ u : Fin N → U, (r : EReal) ≤ (avgCost hN f ℓ₀ ℓu F_N xBar₀ u ν : EReal) :=
        fun u ↦ hm_def ▸ iInf_le _ u
      rcases le_or_gt r 0 with hr0 | hr_pos
      · exact (EReal.coe_le_coe_iff.mpr hr0).trans (EReal.coe_ennreal_nonneg _)
      · have hr_coe : (r : EReal) = ((Real.toNNReal r : ℝ≥0∞) : EReal) := by
          calc
            (r : EReal) = ((Real.toNNReal r : ℝ) : EReal) := by rw [Real.coe_toNNReal r hr_pos.le]
            _ = ((Real.toNNReal r : ℝ≥0∞) : EReal) := rfl
        rw [hr_coe]
        refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iInf fun u ↦ ?_)
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (hr_coe ▸ hm_le u)
    | top =>
      have hall_top : ∀ u : Fin N → U, avgCost hN f ℓ₀ ℓu F_N xBar₀ u ν = ⊤ := by
        intro u
        have hu : (⊤ : EReal) ≤ (avgCost hN f ℓ₀ ℓu F_N xBar₀ u ν : EReal) := hm_def ▸ iInf_le _ u
        rw [top_le_iff] at hu
        exact EReal.coe_ennreal_eq_top_iff.mp hu
      have hinf_top : (⨅ u : Fin N → U, avgCost hN f ℓ₀ ℓu F_N xBar₀ u ν) = ⊤ := by
        simp [hall_top]
      rw [hinf_top]
      rfl
  simp_rw [hcoe_iInf] at hInf
  refine tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hy' : (y : EReal) < (valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ : EReal) :=
      EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hy
    filter_upwards [hInf.eventually (Ioi_mem_nhds hy')] with k hk
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp hk
  · have hy' : (valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ : EReal) < (y : EReal) :=
      EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hy
    filter_upwards [hInf.eventually (Iio_mem_nhds hy')] with k hk
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp hk

/-- **Corollary 1, Part 2 (`\label{cor:ecc:convOfMin}`, cluster-point optimality, `main.tex:628`)**:
if `u_seq k` minimizes `avgCost hN f ℓ₀ ℓu F_N xBar₀ · (μ_seq k)` for every `k` and a subsequence
`u_seq ∘ φ` (`Tendsto φ atTop atTop`) converges to `uStar`, then `uStar` is a global minimizer of
`avgCost hN f ℓ₀ ℓu F_N xBar₀ · μ` attaining `valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ`. -/
theorem isMinOn_avgCost_of_tendsto_minimizers {X U Θ : Type*} [MetricSpace X] [MetricSpace U]
    [MetricSpace Θ] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopologyEither X Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hf : TransitionContinuityAssump f) (hℓ : LossContinuityAssump ℓ₀ ℓu F_N)
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀)
    (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hℓu_nonneg : ∀ u, 0 ≤ ℓu u)
    (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ)
    {μ_seq : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ}
    (hμ : Tendsto μ_seq atTop (𝓝 μ))
    (hint : IntegralTermsConvergenceAssump hN f ℓ₀ F_N xBar₀ μ_seq μ)
    {u_seq : ℕ → Fin N → U}
    (hmin : ∀ (k : ℕ) (u : Fin N → U),
      avgCost hN f ℓ₀ ℓu F_N xBar₀ (u_seq k) (μ_seq k) ≤
        avgCost hN f ℓ₀ ℓu F_N xBar₀ u (μ_seq k))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {uStar : Fin N → U}
    (huStar : Tendsto (u_seq ∘ φ) atTop (𝓝 uStar)) :
    avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar μ = valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ ∧
      ∀ u : Fin N → U,
        avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar μ ≤ avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ := by
  have hGamma := tendstoGamma_avgCost hN hf hℓ hadd hℓ₀_nonneg hℓu_nonneg hF_nonneg hμ hint
  have hIsMin := hGamma.isMinOn_of_tendsto
    (fun k u _ ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hmin k u)) hφ huStar
  have hopt : ∀ u : Fin N → U,
      avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar μ ≤ avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ :=
    fun u ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mp (hIsMin (mem_univ u))
  refine ⟨?_, hopt⟩
  rw [valueFunc_def]
  exact le_antisymm (le_iInf hopt) (iInf_le _ uStar)

/-- **Corollary 1, Part 3 (`\label{cor:ecc:convOfMin}`, repaired precompactness, `main.tex:628`)**:
under the hypotheses of Corollary 1 together with finiteness of the limit infimum
`valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ ≠ ⊤`, any sequence `(u_seq k)_k` of global minimizers of
`avgCost hN f ℓ₀ ℓu F_N xBar₀ · (μ_seq k)` is precompact (`IsCompact (closure (Set.range u_seq))`),
and admits a subsequence converging to a global minimizer of `avgCost hN f ℓ₀ ℓu F_N xBar₀ · μ`. -/
theorem isCompact_closure_range_minimizers_of_valueFunc_ne_top {X U Θ : Type*} [MetricSpace X]
    [MetricSpace U] [MetricSpace Θ] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Θ]
    [BorelSpace Θ] [SecondCountableTopologyEither X Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    (hf : TransitionContinuityAssump f) (hℓ : LossContinuityAssump ℓ₀ ℓu F_N)
    (hcoerc : StageCostCoercivityAssump ℓ₀ ℓu)
    (hadd : AdditionalContinuityAssump f ℓ₀ F_N xBar₀)
    (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hℓu_nonneg : ∀ u, 0 ≤ ℓu u)
    (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ)
    {μ_seq : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ}
    (hμ : Tendsto μ_seq atTop (𝓝 μ))
    (hint : IntegralTermsConvergenceAssump hN f ℓ₀ F_N xBar₀ μ_seq μ)
    (hV_ne_top : valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ ≠ ⊤)
    {u_seq : ℕ → Fin N → U}
    (hmin : ∀ (k : ℕ) (u : Fin N → U),
      avgCost hN f ℓ₀ ℓu F_N xBar₀ (u_seq k) (μ_seq k) ≤
        avgCost hN f ℓ₀ ℓu F_N xBar₀ u (μ_seq k)) :
    IsCompact (closure (Set.range u_seq)) ∧
      ∃ (uStar : Fin N → U) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ Tendsto (u_seq ∘ ψ) atTop (𝓝 uStar) ∧
          avgCost hN f ℓ₀ ℓu F_N xBar₀ uStar μ = valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ := by
  have hV_tendsto := tendsto_valueFunc_of_tendsto hN hf hℓ hcoerc hadd
    hℓ₀_nonneg hℓu_nonneg hF_nonneg hμ hint
  obtain ⟨r, hr_nonneg, hr_coerc, hr_le⟩ := hcoerc
  have hsum_coerc := isCoerciveFunctional_sum_of_isCoerciveFunctional (N := N) hr_coerc
  let T : ℝ≥0 := (valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ).toNNReal + 1
  have hV_lt_T : valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ < (T : ℝ≥0∞) := by
    have hcoe : ((valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ).toNNReal : ℝ≥0∞) =
        valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ := ENNReal.coe_toNNReal hV_ne_top
    calc
      valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ
          = ((valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ).toNNReal : ℝ≥0∞) := hcoe.symm
      _ < ((valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ).toNNReal + 1 : ℝ≥0) :=
          ENNReal.coe_lt_coe.mpr (lt_add_one _)
  have hev_V : ∀ᶠ k in atTop, valueFunc hN f ℓ₀ ℓu F_N xBar₀ (μ_seq k) < (T : ℝ≥0∞) :=
    hV_tendsto.eventually (Iio_mem_nhds hV_lt_T)
  rw [eventually_atTop] at hev_V
  obtain ⟨K₀, hK₀⟩ := hev_V
  let K_tail : Set (Fin N → U) :=
    closure {u : Fin N → U | ∑ n : Fin N, ENNReal.ofReal (r (u n)) ≤ (T : ℝ≥0∞)}
  have hK_tail_compact : IsCompact K_tail :=
    TauCeti.isCoerciveFunctional_iff_nnreal.mp hsum_coerc T
  let K_head : Set (Fin N → U) := u_seq '' (↑(Finset.range K₀) : Set ℕ)
  have hK_head_compact : IsCompact K_head :=
    ((Finset.finite_toSet (Finset.range K₀)).image u_seq).isCompact
  have hrange_sub : Set.range u_seq ⊆ K_tail ∪ K_head := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : K₀ ≤ k
    · left
      refine subset_closure ?_
      have hmin_eq :
          avgCost hN f ℓ₀ ℓu F_N xBar₀ (u_seq k) (μ_seq k) =
            valueFunc hN f ℓ₀ ℓu F_N xBar₀ (μ_seq k) := by
        rw [valueFunc_def]
        exact le_antisymm (le_iInf (hmin k)) (iInf_le _ (u_seq k))
      calc
        ∑ n : Fin N, ENNReal.ofReal (r (u_seq k n))
            ≤ avgCost hN f ℓ₀ ℓu F_N xBar₀ (u_seq k) (μ_seq k) :=
              sum_le_avgCost hN hF_nonneg hr_nonneg hr_le xBar₀ (u_seq k) (μ_seq k)
        _ = valueFunc hN f ℓ₀ ℓu F_N xBar₀ (μ_seq k) := hmin_eq
        _ ≤ (T : ℝ≥0∞) := (hK₀ k hk).le
    · right
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hk)), rfl⟩
  have hK_union_compact : IsCompact (K_tail ∪ K_head) := hK_tail_compact.union hK_head_compact
  have hK_union_closed : IsClosed (K_tail ∪ K_head) := hK_union_compact.isClosed
  have hprecompact : IsCompact (closure (Set.range u_seq)) :=
    hK_union_compact.of_isClosed_subset isClosed_closure
      (hK_union_closed.closure_subset_iff.mpr hrange_sub)
  refine ⟨hprecompact, ?_⟩
  obtain ⟨uStar, -, ψ, hψ, huStar⟩ :=
    hprecompact.tendsto_subseq fun k ↦ subset_closure (Set.mem_range_self k)
  obtain ⟨hopt_val, -⟩ := isMinOn_avgCost_of_tendsto_minimizers hN hf hℓ hadd
    hℓ₀_nonneg hℓu_nonneg hF_nonneg hμ hint hmin hψ.tendsto_atTop huStar
  exact ⟨uStar, ψ, hψ, huStar, hopt_val⟩

end GammaConvergenceAndMinimizers

end Papers.arxiv_2511_04230
