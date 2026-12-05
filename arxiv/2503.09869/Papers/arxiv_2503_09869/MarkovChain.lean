module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Dehghan Tarzjani, Bhaskar
   Krishnamachari, "Computing the Saturation Throughput for Heterogeneous p-CSMA in a General
   Wireless Network", arXiv:2503.09869 (v1), https://arxiv.org/abs/2503.09869, DOI:
   https://doi.org/10.1109/ICCCN65249.2025.11133870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09869.Defs
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Markov Chain Formulation and Algorithm 1 for General-$T$ Heterogeneous $p$-CSMA

This module formalizes the general-$T$ discrete-time Markov chain properties and Algorithm 1
from Section V of Tarzjani and Krishnamachari (`arXiv:2503.09869v1`).

## Main declarations

* `Papers.arxiv_2503_09869.randomRecurrence`,
  `Papers.arxiv_2503_09869.condExp_randomRecurrence_historyFiltration`,
  `Papers.arxiv_2503_09869.isMarkovChain_randomRecurrence`: Lemma 1 (`lemma:markov_lemma`),
  establishing the conditional expectation Markov property and `TauCeti.Probability.IsMarkovChain`
  for a discrete-time process driven by independent noise innovations.
* `Papers.arxiv_2503_09869.isMarkovChain_csmaProcess`,
  `Papers.arxiv_2503_09869.transMatrix_nonneg`,
  `Papers.arxiv_2503_09869.transMatrix_row_sum_eq_one`,
  `Papers.arxiv_2503_09869.succProb_eq_prod`: Markov chain structure of the CSMA backoff state
  process $S(t)$, stochasticity of $P(s, s')$, and exact product formula for $R_i(s)$.
* `Papers.arxiv_2503_09869.algTransMatrix`,
  `Papers.arxiv_2503_09869.algRawThroughput`,
  `Papers.arxiv_2503_09869.algCorrectedThroughput`,
  `Papers.arxiv_2503_09869.algTransMatrix_eq_transMatrix`,
  `Papers.arxiv_2503_09869.algCorrectedThroughput_eq_saturationThroughput`,
  `Papers.arxiv_2503_09869.algRawThroughput_k2_T2_dirac_ne`,
  `Papers.arxiv_2503_09869.algRawThroughput_k2_T3_stationary_ne`: formalization of Algorithm 1,
  equivalence of its transition matrix and corrected throughput with `transMatrix` and
  `saturationThroughput`, and counterexamples documenting the pseudocode omissions on $K_2$.

## Source correspondence

* `new_main.tex` Section V (`lemma:markov_lemma`, lines 255–266): random-recurrence Markov lemma.
* `new_main.tex` Section V (`eqn:f_def`, `eqMarkov`, lines 276–294, 354–361): CSMA Markov chain
  dynamics, transition matrix, and state-conditional success probability $R_i(s)$.
* `new_main.tex` Section V (`Algorithm 1`, lines 365–416): `Throughput Calculation (G, p, T)`.

## Formalization Notes

Algorithm 1 (`new_main.tex`, lines 396–398 and 408) omits both the neighbor-silence collision check
when accumulating `succMat[s_t, i]` and the packet-duration factor $T$ in `throughput[i]`. Both
discrepancies are formalized via `algRawThroughput` versus `algCorrectedThroughput`.
-/

public section

open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2503_09869

noncomputable section

section MarkovLemma

universe u v

/-- Random-recurrence process $X_{n+1} = h_n(X_n, U_{n+1})$ initialized at $X_0$. -/
@[expose]
def randomRecurrence {Ω S E : Type*} (X₀ : Ω → S) (U : ℕ → Ω → E)
    (h : ℕ → S → E → S) : ℕ → Ω → S
  | 0 => X₀
  | n + 1 => fun ω ↦ h n (randomRecurrence X₀ U h n ω) (U (n + 1) ω)

@[simp]
lemma randomRecurrence_zero {Ω S E : Type*} (X₀ : Ω → S) (U : ℕ → Ω → E)
    (h : ℕ → S → E → S) :
    randomRecurrence X₀ U h 0 = X₀ := rfl

@[simp]
lemma randomRecurrence_succ {Ω S E : Type*} (X₀ : Ω → S) (U : ℕ → Ω → E)
    (h : ℕ → S → E → S) (n : ℕ) (ω : Ω) :
    randomRecurrence X₀ U h (n + 1) ω =
      h n (randomRecurrence X₀ U h n ω) (U (n + 1) ω) := rfl

/-- Universe-lifted target type family indexing `(X₀, U 1, U 2, ...)` by `ℕ`. -/
@[expose]
def initNoiseType (S : Type u) (E : Type v) : ℕ → Type (max u v)
  | 0 => ULift.{v} S
  | _ + 1 => ULift.{u} E

/-- Measurable space structure on `initNoiseType S E k`. -/
instance instMeasurableSpaceInitNoiseType {S : Type u} {E : Type v}
    [MeasurableSpace S] [MeasurableSpace E] (k : ℕ) :
    MeasurableSpace (initNoiseType S E k) :=
  match k with
  | 0 => ULift.instMeasurableSpace
  | _ + 1 => ULift.instMeasurableSpace

/-- Combined initial-and-noise sequence `0 ↦ ULift.up ∘ X₀` and `k + 1 ↦ ULift.up ∘ U (k + 1)`. -/
@[expose]
def initNoiseSeq {Ω : Type*} {S : Type u} {E : Type v} (X₀ : Ω → S) (U : ℕ → Ω → E) :
    ∀ k : ℕ, Ω → initNoiseType S E k
  | 0 => fun ω ↦ ULift.up (X₀ ω)
  | k + 1 => fun ω ↦ ULift.up (U (k + 1) ω)

@[simp]
lemma initNoiseSeq_zero {Ω : Type*} {S : Type u} {E : Type v} (X₀ : Ω → S) (U : ℕ → Ω → E) :
    initNoiseSeq X₀ U 0 = fun ω ↦ ULift.up (X₀ ω) := rfl

@[simp]
lemma initNoiseSeq_succ {Ω : Type*} {S : Type u} {E : Type v}
    (X₀ : Ω → S) (U : ℕ → Ω → E) (k : ℕ) :
    initNoiseSeq X₀ U (k + 1) = fun ω ↦ ULift.up (U (k + 1) ω) := rfl

private lemma comap_ulift_up {Ω : Type*} {α : Type u} [MeasurableSpace α] (f : Ω → α) :
    MeasurableSpace.comap (fun ω ↦ ULift.up.{v} (f ω)) inferInstance =
      MeasurableSpace.comap f inferInstance := by
  apply le_antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨ULift.up ⁻¹' s, MeasurableEquiv.ulift.symm.measurable hs, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨ULift.down ⁻¹' s, MeasurableEquiv.ulift.measurable hs, rfl⟩

private lemma comap_initNoiseSeq_zero {Ω : Type*} {S : Type u} {E : Type v}
    [MeasurableSpace S] [MeasurableSpace E] (X₀ : Ω → S) (U : ℕ → Ω → E) :
    MeasurableSpace.comap (initNoiseSeq X₀ U 0) inferInstance =
      MeasurableSpace.comap X₀ inferInstance :=
  comap_ulift_up.{u, v} X₀

private lemma comap_initNoiseSeq_succ {Ω : Type*} {S : Type u} {E : Type v}
    [MeasurableSpace S] [MeasurableSpace E] (X₀ : Ω → S) (U : ℕ → Ω → E) (k : ℕ) :
    MeasurableSpace.comap (initNoiseSeq X₀ U (k + 1)) inferInstance =
      MeasurableSpace.comap (U (k + 1)) inferInstance :=
  comap_ulift_up.{v, u} (U (k + 1))

/-- Filtration $\mathcal{G}_n = \sigma(X_0, U_1, \dots, U_n)$ generated by the initial state and
the first $n$ noise innovations. -/
@[expose]
def noiseFiltration {Ω : Type*} {S : Type u} {E : Type v} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace E]
    (X₀ : Ω → S) (U : ℕ → Ω → E) (hX₀ : Measurable X₀) (hU : ∀ k, Measurable (U (k + 1))) :
    Filtration ℕ mΩ where
  seq n := ⨆ k ≤ n, MeasurableSpace.comap (initNoiseSeq X₀ U k) inferInstance
  mono' _ _ hmn := iSup_le fun k ↦ iSup_le fun hk ↦
    le_iSup_of_le k (le_iSup_of_le (hk.trans hmn) le_rfl)
  le' _ := iSup_le fun k ↦ iSup_le fun _ ↦
    match k with
    | 0 => by
        rw [comap_initNoiseSeq_zero]
        exact hX₀.comap_le
    | k + 1 => by
        rw [comap_initNoiseSeq_succ]
        exact (hU k).comap_le

/-- Natural history filtration $\mathcal{F}_n = \sigma(X_0, \dots, X_n)$ of a process $X$. -/
@[expose]
def historyFiltration {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n)) : Filtration ℕ mΩ where
  seq n := ⨆ k ≤ n, MeasurableSpace.comap (X k) inferInstance
  mono' _ _ hmn := iSup_le fun k ↦ iSup_le fun hk ↦
    le_iSup_of_le k (le_iSup_of_le (hk.trans hmn) le_rfl)
  le' _ := iSup_le fun k ↦ iSup_le fun _ ↦ (hX k).comap_le

/-- Each state $X_n$ of a measurable random recurrence is measurable with respect to the
ambient $\sigma$-algebra. -/
lemma randomRecurrence_measurable {Ω S E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace E]
    {X₀ : Ω → S} {U : ℕ → Ω → E} {h : ℕ → S → E → S}
    (hX₀ : Measurable X₀) (hU : ∀ k, Measurable (U (k + 1)))
    (hh : ∀ n, Measurable (Function.uncurry (h n))) :
    ∀ n, Measurable (randomRecurrence X₀ U h n)
  | 0 => hX₀
  | n + 1 => (hh n).comp ((randomRecurrence_measurable hX₀ hU hh n).prodMk (hU n))

/-- Each state $X_n$ is measurable with respect to the noise filtration $\mathcal{G}_n$. -/
lemma randomRecurrence_measurable_noiseFiltration
    {Ω : Type*} {S : Type u} {E : Type v} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace E]
    {X₀ : Ω → S} {U : ℕ → Ω → E} {h : ℕ → S → E → S}
    (hX₀ : Measurable X₀) (hU : ∀ k, Measurable (U (k + 1)))
    (hh : ∀ n, Measurable (Function.uncurry (h n))) :
    ∀ n, Measurable[(noiseFiltration X₀ U hX₀ hU) n] (randomRecurrence X₀ U h n)
  | 0 => by
      rw [measurable_iff_comap_le, randomRecurrence_zero]
      refine le_iSup_of_le 0 (le_iSup_of_le le_rfl ?_)
      rw [comap_initNoiseSeq_zero]
  | n + 1 => by
      have hXn : Measurable[(noiseFiltration X₀ U hX₀ hU) (n + 1)]
          (randomRecurrence X₀ U h n) :=
        (randomRecurrence_measurable_noiseFiltration hX₀ hU hh n).mono
          ((noiseFiltration X₀ U hX₀ hU).mono (Nat.le_succ n)) le_rfl
      have hUn : Measurable[(noiseFiltration X₀ U hX₀ hU) (n + 1)] (U (n + 1)) := by
        rw [measurable_iff_comap_le]
        refine le_iSup_of_le (n + 1) (le_iSup_of_le le_rfl ?_)
        rw [comap_initNoiseSeq_succ]
      exact (hh n).comp (hXn.prodMk hUn)

/-- The natural history filtration $\mathcal{F}_n = \sigma(X_0, \dots, X_n)$ is contained in the
noise filtration $\mathcal{G}_n = \sigma(X_0, U_1, \dots, U_n)$. -/
lemma historyFiltration_le_noiseFiltration
    {Ω : Type*} {S : Type u} {E : Type v} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace E]
    {X₀ : Ω → S} {U : ℕ → Ω → E} {h : ℕ → S → E → S}
    (hX₀ : Measurable X₀) (hU : ∀ k, Measurable (U (k + 1)))
    (hh : ∀ n, Measurable (Function.uncurry (h n))) :
    historyFiltration (randomRecurrence X₀ U h) (randomRecurrence_measurable hX₀ hU hh) ≤
      noiseFiltration X₀ U hX₀ hU := by
  intro n
  refine iSup_le fun k ↦ iSup_le fun hkn ↦ ?_
  exact (measurable_iff_comap_le.mp
    (randomRecurrence_measurable_noiseFiltration hX₀ hU hh k)).trans
    ((noiseFiltration X₀ U hX₀ hU).mono hkn)

/-- Freezing lemma for conditional expectation: if $Y$ is $\mathcal{M}_0$-measurable, $Z$ is
independent of $\mathcal{M}_0$, and $\varphi$ is bounded and jointly measurable, then
$\mathbb{E}[\varphi(Y, Z) \mid \mathcal{M}_0](\omega) =
\int \varphi(Y(\omega), u)\,d\mathbb{P}_Z(u)$ almost surely. -/
private theorem condExp_comp_of_measurable_of_indep
    {Ω α E : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSpace E]
    (hm₀ : m₀ ≤ mΩ) {Y : Ω → α} {Z : Ω → E}
    (hY : Measurable[m₀] Y) (hZ : Measurable Z)
    (hindep : Indep m₀ (MeasurableSpace.comap Z inferInstance) μ)
    {φ : α → E → ℝ} (hφ : Measurable (Function.uncurry φ))
    (hb : ∃ C : ℝ, ∀ a e, ‖φ a e‖ ≤ C) :
    μ[fun ω ↦ φ (Y ω) (Z ω) | m₀] =ᵐ[μ] fun ω ↦ ∫ u, φ (Y ω) u ∂(μ.map Z) := by
  obtain ⟨C, hC⟩ := hb
  have hYmΩ : Measurable Y := hY.mono hm₀ le_rfl
  have hint : Integrable (fun ω ↦ φ (Y ω) (Z ω)) μ :=
    ⟨(hφ.comp (hYmΩ.prodMk hZ)).aestronglyMeasurable,
      .of_bounded (Filter.Eventually.of_forall fun ω ↦ hC (Y ω) (Z ω))⟩
  let ψ : α → ℝ := fun a ↦ ∫ u, φ a u ∂(μ.map Z)
  have hψ_meas : Measurable ψ := hφ.stronglyMeasurable.integral_prod_right'.measurable
  have hψY_sm : StronglyMeasurable[m₀] (fun ω ↦ ψ (Y ω)) :=
    (hψ_meas.comp hY).stronglyMeasurable
  have hψY_int : Integrable (fun ω ↦ ψ (Y ω)) μ := by
    refine ⟨(hψ_meas.comp hYmΩ).aestronglyMeasurable, .of_bounded (C := C) ?_⟩
    exact Filter.Eventually.of_forall fun ω ↦ by
      simpa using norm_integral_le_of_norm_le_const (μ := μ.map Z)
        (Filter.Eventually.of_forall fun u ↦ hC (Y ω) u)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₀ hint
    (fun s _ _ ↦ hψY_int.integrableOn) (fun A hA _ ↦ ?_)
    hψY_sm.aestronglyMeasurable).symm
  let indA : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hindA_m₀ : Measurable[m₀] indA := measurable_const.indicator hA
  have hpair_m₀ : Measurable[m₀] (fun ω ↦ (indA ω, Y ω)) := hindA_m₀.prodMk hY
  have hpair_mΩ : Measurable (fun ω ↦ (indA ω, Y ω)) := hpair_m₀.mono hm₀ le_rfl
  have hindep_pair : IndepFun (fun ω ↦ (indA ω, Y ω)) Z μ := by
    rw [IndepFun]
    exact indep_of_indep_of_le_left hindep (measurable_iff_comap_le.mp hpair_m₀)
  have hjoint : μ.map (fun ω ↦ ((indA ω, Y ω), Z ω)) =
      (μ.map (fun ω ↦ (indA ω, Y ω))).prod (μ.map Z) :=
    hindep_pair.map_prod_eq_prod_map_map hpair_mΩ.aemeasurable hZ.aemeasurable
  have hf1 : Measurable (fun p : (ℝ × α) × E ↦ p.1.1 * φ p.1.2 p.2) :=
    (measurable_fst.comp measurable_fst).mul
      (hφ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hf2 : Measurable (fun q : ℝ × α ↦ q.1 * ψ q.2) :=
    measurable_fst.mul (hψ_meas.comp measurable_snd)
  have hf1_int_map : Integrable (fun p : (ℝ × α) × E ↦ p.1.1 * φ p.1.2 p.2)
      (μ.map (fun ω ↦ ((indA ω, Y ω), Z ω))) := by
    rw [integrable_map_measure hf1.aestronglyMeasurable (hpair_mΩ.prodMk hZ).aemeasurable]
    refine ⟨(hf1.comp (hpair_mΩ.prodMk hZ)).aestronglyMeasurable,
      .of_bounded (C := C) (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
    have h1 : ‖indA ω‖ ≤ 1 := by
      by_cases hω : ω ∈ A <;> simp [indA, hω]
    calc ‖indA ω * φ (Y ω) (Z ω)‖
      _ = ‖indA ω‖ * ‖φ (Y ω) (Z ω)‖ := norm_mul _ _
      _ ≤ 1 * C := mul_le_mul h1 (hC _ _) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hf1_int : Integrable (fun p : (ℝ × α) × E ↦ p.1.1 * φ p.1.2 p.2)
      ((μ.map (fun ω ↦ (indA ω, Y ω))).prod (μ.map Z)) :=
    hjoint ▸ hf1_int_map
  have hlhs : ∫ ω in A, φ (Y ω) (Z ω) ∂μ =
      ∫ q : ℝ × α, q.1 * ψ q.2 ∂(μ.map (fun ω ↦ (indA ω, Y ω))) := by
    rw [← integral_indicator (hm₀ A hA)]
    have heq1 : (fun ω ↦ A.indicator (fun ω' ↦ φ (Y ω') (Z ω')) ω) =
        fun ω ↦ indA ω * φ (Y ω) (Z ω) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [indA, hω]
    rw [heq1, ← integral_map (hpair_mΩ.prodMk hZ).aemeasurable hf1.aestronglyMeasurable,
      hjoint, integral_prod _ hf1_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    simpa [ψ] using integral_const_mul q.1 (fun u ↦ φ q.2 u)
  have hrhs : ∫ ω in A, ψ (Y ω) ∂μ =
      ∫ q : ℝ × α, q.1 * ψ q.2 ∂(μ.map (fun ω ↦ (indA ω, Y ω))) := by
    rw [← integral_indicator (hm₀ A hA)]
    have heq2 : (fun ω ↦ A.indicator (fun ω' ↦ ψ (Y ω')) ω) =
        fun ω ↦ indA ω * ψ (Y ω) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [indA, hω]
    rw [heq2, ← integral_map hpair_mΩ.aemeasurable hf2.aestronglyMeasurable]
  exact hrhs.trans hlhs.symm

/-- **Lemma 1 (`lemma:markov_lemma`, noise-filtration form)**: for a random-recurrence process
$X_{n+1} = h_n(X_n, U_{n+1})$ driven by independent innovations $X_0, U_1, U_2, \dots$, the
conditional expectation of $f(X_{n+1})$ given $\mathcal{G}_n = \sigma(X_0, U_1, \dots, U_n)$
depends only on $X_n$. -/
theorem condExp_randomRecurrence_noiseFiltration
    {Ω : Type*} {S : Type u} {E : Type v} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace S] [MeasurableSpace E]
    {X₀ : Ω → S} {U : ℕ → Ω → E} {h : ℕ → S → E → S}
    (hX₀ : Measurable X₀) (hU : ∀ k, Measurable (U (k + 1)))
    (hh : ∀ n, Measurable (Function.uncurry (h n)))
    (hindep : iIndepFun (initNoiseSeq X₀ U) μ)
    (n : ℕ) {f : S → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    μ[fun ω ↦ f (randomRecurrence X₀ U h (n + 1) ω) |
        noiseFiltration X₀ U hX₀ hU n] =ᵐ[μ]
      fun ω ↦ ∫ u, f (h n (randomRecurrence X₀ U h n ω) u) ∂(μ.map (U (n + 1))) := by
  let 𝒢 := noiseFiltration X₀ U hX₀ hU
  have hm_le : ∀ k : ℕ,
      MeasurableSpace.comap (initNoiseSeq X₀ U k) inferInstance ≤ mΩ := fun k ↦
    match k with
    | 0 => by
        rw [comap_initNoiseSeq_zero]
        exact hX₀.comap_le
    | k + 1 => by
        rw [comap_initNoiseSeq_succ]
        exact (hU k).comap_le
  have hdisj : Disjoint (Set.Iic n) {n + 1} := by
    rw [Set.disjoint_singleton_right]
    simp
  have hind_sup : Indep (⨆ k ∈ Set.Iic n, MeasurableSpace.comap (initNoiseSeq X₀ U k) inferInstance)
      (⨆ k ∈ ({n + 1} : Set ℕ), MeasurableSpace.comap (initNoiseSeq X₀ U k) inferInstance) μ :=
    indep_iSup_of_disjoint hm_le hindep.iIndep hdisj
  have hind_n : Indep (𝒢 n) (MeasurableSpace.comap (U (n + 1)) inferInstance) μ := by
    have hrhs : (⨆ k ∈ ({n + 1} : Set ℕ),
        MeasurableSpace.comap (initNoiseSeq X₀ U k) inferInstance) =
        MeasurableSpace.comap (U (n + 1)) inferInstance := by
      rw [iSup_singleton, comap_initNoiseSeq_succ]
    rw [hrhs] at hind_sup
    exact hind_sup
  have hφ : Measurable (Function.uncurry (fun s u ↦ f (h n s u))) :=
    hf.comp (hh n)
  exact condExp_comp_of_measurable_of_indep (𝒢.le n)
    (randomRecurrence_measurable_noiseFiltration hX₀ hU hh n) (hU n) hind_n hφ
    (let ⟨C, hC⟩ := hb; ⟨C, fun s e ↦ hC (h n s e)⟩)

/-- **Lemma 1 (`lemma:markov_lemma`, natural-filtration form)**: for a random-recurrence process
$X_{n+1} = h_n(X_n, U_{n+1})$ driven by independent innovations $X_0, U_1, U_2, \dots$, the
conditional expectation of $f(X_{n+1})$ given the natural history
$\mathcal{F}_n = \sigma(X_0, \dots, X_n)$ equals $\int f(h_n(X_n, u))\,d\mathbb{P}_{U_{n+1}}(u)$. -/
theorem condExp_randomRecurrence_historyFiltration
    {Ω : Type*} {S : Type u} {E : Type v} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace S] [MeasurableSpace E]
    {X₀ : Ω → S} {U : ℕ → Ω → E} {h : ℕ → S → E → S}
    (hX₀ : Measurable X₀) (hU : ∀ k, Measurable (U (k + 1)))
    (hh : ∀ n, Measurable (Function.uncurry (h n)))
    (hindep : iIndepFun (initNoiseSeq X₀ U) μ)
    (n : ℕ) {f : S → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    μ[fun ω ↦ f (randomRecurrence X₀ U h (n + 1) ω) |
        historyFiltration (randomRecurrence X₀ U h)
          (randomRecurrence_measurable hX₀ hU hh) n] =ᵐ[μ]
      fun ω ↦ ∫ u, f (h n (randomRecurrence X₀ U h n ω) u) ∂(μ.map (U (n + 1))) := by
  let X := randomRecurrence X₀ U h
  let hX := randomRecurrence_measurable hX₀ hU hh
  let ℱ := historyFiltration X hX
  let 𝒢 := noiseFiltration X₀ U hX₀ hU
  obtain ⟨C, hC⟩ := hb
  have hle : ℱ n ≤ 𝒢 n := historyFiltration_le_noiseFiltration hX₀ hU hh n
  have hstep := condExp_randomRecurrence_noiseFiltration hX₀ hU hh hindep n hf ⟨C, hC⟩
  have hXn_ℱ : Measurable[ℱ n] (X n) :=
    Measurable.mono (measurable_iff_comap_le.mpr le_rfl)
      (le_iSup_of_le n (le_iSup_of_le le_rfl le_rfl)) le_rfl
  let g : S → ℝ := fun s ↦ ∫ u, f (h n s u) ∂(μ.map (U (n + 1)))
  have hg_meas : Measurable g :=
    (hf.comp (hh n)).stronglyMeasurable.integral_prod_right'.measurable
  have hgXn_sm : StronglyMeasurable[ℱ n] (fun ω ↦ g (X n ω)) :=
    (hg_meas.comp hXn_ℱ).stronglyMeasurable
  have hgXn_int : Integrable (fun ω ↦ g (X n ω)) μ := by
    refine ⟨(hg_meas.comp (hX n)).aestronglyMeasurable, .of_bounded (C := C) ?_⟩
    exact Filter.Eventually.of_forall fun ω ↦ by
      simpa using norm_integral_le_of_norm_le_const (μ := μ.map (U (n + 1)))
        (Filter.Eventually.of_forall fun u ↦ hC (h n (X n ω) u))
  exact (condExp_condExp_of_le hle (𝒢.le n)).symm.trans
    ((condExp_congr_ae hstep).trans
      (condExp_of_stronglyMeasurable (ℱ.le n) hgXn_sm hgXn_int).eventuallyEq)

/-- One-step Markov kernel $x \mapsto \nu_U.\mathrm{map}(h_0(x, \cdot))$ induced by a measurable
transition map $h_0 : S \times E \to S$ and innovation law $\nu_U$. -/
@[expose]
def pushforwardKernel {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (h₀ : S → E → S) (ν_U : Measure E) : Kernel S S :=
  (Kernel.id ×ₖ Kernel.const S ν_U).map (Function.uncurry h₀)

lemma isMarkovKernel_pushforwardKernel {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    {h₀ : S → E → S} (hh₀ : Measurable (Function.uncurry h₀))
    (ν_U : Measure E) [IsProbabilityMeasure ν_U] :
    IsMarkovKernel (pushforwardKernel h₀ ν_U) :=
  Kernel.IsMarkovKernel.map _ hh₀

lemma pushforwardKernel_apply {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    {h₀ : S → E → S} (hh₀ : Measurable (Function.uncurry h₀))
    (ν_U : Measure E) [IsProbabilityMeasure ν_U] (x : S) :
    pushforwardKernel h₀ ν_U x = ν_U.map (h₀ x) := by
  rw [pushforwardKernel, Kernel.map_apply _ hh₀, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply]
  have hh₀x : Measurable (h₀ x) := hh₀.comp (measurable_const.prodMk measurable_id)
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hh₀ hA, Measure.map_apply hh₀x hA,
    Measure.prod_apply (hh₀ hA), lintegral_dirac' _ (measurable_measure_prodMk_left (hh₀ hA))]
  rfl

/-- Homogeneous corollary of Lemma 1: when $h_n = h_0$ is time-invariant and $U_1, U_2, \dots$ are
i.i.d. with law $\nu_U$, the random-recurrence process is a homogeneous Markov chain with
respect to its natural history filtration and kernel `pushforwardKernel h₀ ν_U`. -/
theorem isMarkovChain_randomRecurrence
    {Ω : Type*} {S : Type u} {E : Type v} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace S] [MeasurableSpace E]
    {X₀ : Ω → S} {U : ℕ → Ω → E} {h₀ : S → E → S}
    {ν_U : Measure E} [IsProbabilityMeasure ν_U]
    (hX₀ : Measurable X₀) (hU : ∀ k, Measurable (U (k + 1)))
    (hh₀ : Measurable (Function.uncurry h₀))
    (hindep : iIndepFun (initNoiseSeq X₀ U) μ)
    (hlaw : ∀ n, μ.map (U (n + 1)) = ν_U) :
    have : IsMarkovKernel (pushforwardKernel h₀ ν_U) :=
      isMarkovKernel_pushforwardKernel hh₀ ν_U
    TauCeti.Probability.IsMarkovChain
      (historyFiltration (randomRecurrence X₀ U (fun _ ↦ h₀))
        (randomRecurrence_measurable hX₀ hU (fun _ ↦ hh₀)))
      (randomRecurrence X₀ U (fun _ ↦ h₀))
      (pushforwardKernel h₀ ν_U) μ := by
  have _ := isMarkovKernel_pushforwardKernel hh₀ ν_U
  let X := randomRecurrence X₀ U (fun _ ↦ h₀)
  let hX := randomRecurrence_measurable hX₀ hU (fun _ ↦ hh₀)
  have hh₀x : ∀ x : S, Measurable (h₀ x) := fun _ ↦
    hh₀.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun n ↦ Measurable.mono (measurable_iff_comap_le.mpr le_rfl)
    (le_iSup_of_le n (le_iSup_of_le le_rfl le_rfl)) le_rfl, fun n f hf hb ↦ ?_⟩
  have hcond := condExp_randomRecurrence_historyFiltration hX₀ hU (fun _ ↦ hh₀) hindep n hf hb
  filter_upwards [hcond] with ω hω
  rw [hω, hlaw n, pushforwardKernel_apply hh₀ ν_U (X n ω),
    integral_map (hh₀x (X n ω)).aemeasurable hf.aestronglyMeasurable]

end MarkovLemma

section CSMAMarkovChain

variable {V : Type*} [Fintype V]

/-- The Bernoulli product weights `txWeight p tx` sum to `1` over all binary transmission
vectors `tx : V → Bool`. -/
theorem sum_txWeight_eq_one [DecidableEq V] (p : V → ℝ) :
    ∑ tx : V → Bool, txWeight p tx = 1 := by
  simp_rw [txWeight_apply]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if b = true then p i else 1 - p i)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp

/-- Product Bernoulli probability measure on `V → Bool` with node transmission probabilities
$p_i \in [0, 1]$. -/
def bernoulliVecMeasure (p : V → ℝ) : Measure (V → Bool) :=
  Measure.sum fun tx : V → Bool ↦ ENNReal.ofReal (txWeight p tx) • Measure.dirac tx

lemma isProbabilityMeasure_bernoulliVecMeasure {p : V → ℝ} (hp : ValidProb p) :
    IsProbabilityMeasure (bernoulliVecMeasure p) := by
  classical
  refine ⟨?_⟩
  rw [bernoulliVecMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun tx _ ↦ txWeight_nonneg hp tx),
    sum_txWeight_eq_one p, ENNReal.ofReal_one]

/-- Discrete-time heterogeneous $p$-CSMA state process $S(t+1) = f(S(t), tx(t))$. -/
@[expose]
def csmaProcess {Ω : Type*} (G : SimpleGraph V) (T : ℕ) [NeZero T]
    (X₀ : Ω → (V → Fin T)) (tx : ℕ → Ω → (V → Bool)) : ℕ → Ω → (V → Fin T) :=
  randomRecurrence X₀ tx (fun _ s u ↦ step G s u)

/-- One-step Markov transition kernel on state space $V \to \mathrm{Fin}\,T$ induced by `step G`
and `bernoulliVecMeasure p`. -/
@[expose]
def csmaKernel (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T] :
    Kernel (V → Fin T) (V → Fin T) :=
  pushforwardKernel (step G) (bernoulliVecMeasure p)

/-- **General-$T$ CSMA Markov chain property (`new_main.tex`, lines 293–294)**: when the initial
state $S(0)$ and i.i.d. Bernoulli transmission vectors $\{tx(t)\}_{t \ge 1}$ are mutually
independent, $\{S(t)\}_{t \ge 0}$ is a homogeneous Markov chain with respect to its natural
history filtration and `csmaKernel G p T`. -/
theorem isMarkovChain_csmaProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (G : SimpleGraph V) {p : V → ℝ} (hp : ValidProb p) (T : ℕ) [NeZero T]
    {X₀ : Ω → (V → Fin T)} {tx : ℕ → Ω → (V → Bool)}
    (hX₀ : Measurable X₀) (htx : ∀ k, Measurable (tx (k + 1)))
    (hindep : iIndepFun (initNoiseSeq X₀ tx) μ)
    (hlaw : ∀ n, μ.map (tx (n + 1)) = bernoulliVecMeasure p) :
    have : IsProbabilityMeasure (bernoulliVecMeasure p) :=
      isProbabilityMeasure_bernoulliVecMeasure hp
    have : IsMarkovKernel (csmaKernel G p T) :=
      isMarkovKernel_pushforwardKernel (measurable_of_countable _) (bernoulliVecMeasure p)
    TauCeti.Probability.IsMarkovChain
      (historyFiltration (csmaProcess G T X₀ tx)
        (randomRecurrence_measurable hX₀ htx (fun _ ↦ measurable_of_countable _)))
      (csmaProcess G T X₀ tx) (csmaKernel G p T) μ := by
  have _ := isProbabilityMeasure_bernoulliVecMeasure hp
  exact isMarkovChain_randomRecurrence hX₀ htx (measurable_of_countable _) hindep hlaw

section DecidableVert

variable [DecidableEq V]

/-- Every entry of `transMatrix G p T` is nonnegative when $p_i \in [0, 1]$. -/
theorem transMatrix_nonneg (G : SimpleGraph V) {p : V → ℝ} (hp : ValidProb p)
    (T : ℕ) [NeZero T] (s s' : V → Fin T) :
    0 ≤ transMatrix G p T s s' := by
  rw [transMatrix_apply]
  refine Finset.sum_nonneg fun tx _ ↦ ?_
  split_ifs
  · exact txWeight_nonneg hp tx
  · exact le_rfl

/-- Every row of `transMatrix G p T` sums to `1` when $p_i \in [0, 1]$. -/
theorem transMatrix_row_sum_eq_one (G : SimpleGraph V) {p : V → ℝ} (_hp : ValidProb p)
    (T : ℕ) [NeZero T] (s : V → Fin T) :
    ∑ s' : V → Fin T, transMatrix G p T s s' = 1 := by
  simp_rw [transMatrix_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact sum_txWeight_eq_one p

/-- The point masses of `csmaKernel G p T` coincide with `transMatrix G p T`. -/
theorem csmaKernel_apply_singleton_real (G : SimpleGraph V) {p : V → ℝ} (hp : ValidProb p)
    (T : ℕ) [NeZero T] (s s' : V → Fin T) :
    (csmaKernel G p T s).real {s'} = transMatrix G p T s s' := by
  have : IsProbabilityMeasure (bernoulliVecMeasure p) :=
    isProbabilityMeasure_bernoulliVecMeasure hp
  rw [csmaKernel, pushforwardKernel_apply (measurable_of_countable _) (bernoulliVecMeasure p) s,
    Measure.real, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton s'),
    bernoulliVecMeasure,
    Measure.sum_apply _ ((measurableSet_singleton s').preimage (measurable_of_countable _)),
    tsum_fintype]
  have hterm : ∀ tx : V → Bool,
      ((ENNReal.ofReal (txWeight p tx) • Measure.dirac tx) (step G s ⁻¹' {s'})) =
      if step G s tx = s' then ENNReal.ofReal (txWeight p tx) else 0 := by
    intro tx
    rw [smul_apply,
      Measure.dirac_apply' tx ((measurableSet_singleton s').preimage (measurable_of_countable _))]
    by_cases htx : step G s tx = s' <;> simp [htx]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum (fun tx _ ↦ by split_ifs <;> simp)]
  rw [transMatrix_apply]
  refine Finset.sum_congr rfl fun tx _ ↦ ?_
  by_cases htx : step G s tx = s'
  · simp [htx, ENNReal.toReal_ofReal (txWeight_nonneg hp tx)]
  · simp [htx]

/-- Helper identity factoring a sum of coordinatewise products over `Fintype.piFinset A` into a
product of coordinatewise sums. -/
private lemma sum_piFinset_prod (A : V → Finset Bool) (w : V → Bool → ℝ) :
    (∑ tx ∈ Fintype.piFinset A, ∏ j : V, w j (tx j)) = ∏ j : V, ∑ b ∈ A j, w j b := by
  have hbij : (∑ tx ∈ Fintype.piFinset A, ∏ j : V, w j (tx j)) =
      ∑ f : ∀ j : V, {b : Bool // b ∈ A j}, ∏ j : V, w j (f j).1 := by
    symm
    refine Finset.sum_bij (fun (f : ∀ j : V, {b : Bool // b ∈ A j}) _ ↦ fun j ↦ (f j).1)
      (fun f _ ↦ Fintype.mem_piFinset.mpr fun j ↦ (f j).2)
      (fun f₁ _ f₂ _ h ↦ funext fun j ↦ Subtype.ext (congr_fun h j))
      (fun tx htx ↦ ⟨fun j ↦ ⟨tx j, (Fintype.mem_piFinset.mp htx) j⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, ← Fintype.prod_sum (fun j (b : {b : Bool // b ∈ A j}) ↦ w j b.1)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact Finset.sum_coe_sort (A j) (w j)

/-- **Exact product formula for $R_i(s)$ (`succProb`)**: if node $i$ is eligible in state $s$,
then $R_i(s) = p_i \prod_{j \in N(i),\, j \text{ eligible in } s} (1 - p_j)$; otherwise
$R_i(s) = 0$. -/
theorem succProb_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) {T : ℕ} [NeZero T] (s : V → Fin T) (i : V) :
    succProb G p s i =
      let : DecidablePred (eligible G s) := Classical.decPred _
      if eligible G s i then
        p i * ∏ j ∈ (G.neighborFinset i).filter (eligible G s), (1 - p j)
      else 0 := by
  classical
  by_cases hel : eligible G s i
  · simp only [hel, ite_true]
    let N : Finset V := (G.neighborFinset i).filter (eligible G s)
    let A : V → Finset Bool := fun j ↦
      if j = i then {true} else if j ∈ N then {false} else Finset.univ
    have hsucc_mem : ∀ tx : V → Bool, succeeds G s tx i ↔ tx ∈ Fintype.piFinset A := by
      intro tx
      rw [succeeds_iff_eligible_tx_false, Fintype.mem_piFinset]
      refine ⟨fun ⟨_, htxi, hfalse⟩ j ↦ ?_, fun hmem ↦ ⟨hel, ?_, fun j hadj helj ↦ ?_⟩⟩
      · by_cases hji : j = i
        · subst hji; simp [A, htxi]
        · by_cases hjN : j ∈ N
          · have hadj : G.Adj i j := (SimpleGraph.mem_neighborFinset G i j).mp
              (Finset.mem_filter.mp hjN).1
            have helj : eligible G s j := (Finset.mem_filter.mp hjN).2
            simp [A, hji, hjN, hfalse j hadj helj]
          · simp [A, hji, hjN]
      · have hi := hmem i
        simpa [A] using hi
      · have hji : j ≠ i := fun h ↦ G.loopless.irrefl i (h ▸ hadj)
        have hjN : j ∈ N := Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G i j).mpr hadj, helj⟩
        have hj := hmem j
        simpa [A, hji, hjN] using hj
    rw [succProb_apply]
    have hsum : (∑ tx : V → Bool, if succeeds G s tx i then txWeight p tx else 0) =
        ∑ tx ∈ Fintype.piFinset A, txWeight p tx := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext tx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsucc_mem tx
    rw [hsum]
    simp_rw [txWeight_apply]
    rw [sum_piFinset_prod A (fun j b ↦ if b = true then p j else 1 - p j)]
    have hi_not_N : i ∉ N := by
      simp [N, SimpleGraph.mem_neighborFinset]
    have hcoord : ∀ j : V, (∑ b ∈ A j, if b = true then p j else 1 - p j) =
        if j = i then p i else if j ∈ N then 1 - p j else 1 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [A]
      · by_cases hjN : j ∈ N
        · simp [A, hji, hjN]
        · simp [A, hji, hjN]
    simp_rw [hcoord]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [ite_true]
    congr 1
    have herase : (∏ x ∈ Finset.univ.erase i,
        if x = i then p i else if x ∈ N then 1 - p x else 1) =
        ∏ x ∈ Finset.univ.erase i, if x ∈ N then 1 - p x else 1 :=
      Finset.prod_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hx h)
    rw [herase, ← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext j
    rw [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h ↦ h.2, fun hjN ↦ ⟨⟨fun h ↦ hi_not_N (h ▸ hjN), Finset.mem_univ j⟩, hjN⟩⟩
  · simp only [hel, ite_false]
    rw [succProb_apply]
    refine Finset.sum_eq_zero fun tx _ ↦ ?_
    have hns : ¬ succeeds G s tx i := fun hs ↦
      hel ((transmits_iff G s tx i).mp ((succeeds_iff G s tx i).mp hs).1).1
    simp only [hns, ite_false]

lemma succProb_of_eligible (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) {T : ℕ} [NeZero T] {s : V → Fin T} {i : V} (hel : eligible G s i) :
    succProb G p s i =
      let : DecidablePred (eligible G s) := Classical.decPred _
      p i * ∏ j ∈ (G.neighborFinset i).filter (eligible G s), (1 - p j) := by
  rw [succProb_eq_prod]
  simp only [hel, ite_true]

lemma succProb_of_not_eligible (G : SimpleGraph V)
    (p : V → ℝ) {T : ℕ} [NeZero T] {s : V → Fin T} {i : V} (hel : ¬ eligible G s i) :
    succProb G p s i = 0 := by
  classical
  rw [succProb_eq_prod]
  simp only [hel, ite_false]

end DecidableVert

end CSMAMarkovChain

section Algorithm1

section AlgCore

variable {V : Type*}

/-- Validity condition in Algorithm 1 (`new_main.tex`, line 378): a binary decision vector $tx$
is valid for state $s$ iff only eligible nodes have $tx_i = \mathrm{true}$. -/
def algValidTx (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) : Prop :=
  ∀ i : V, tx i = true → eligible G s i

@[simp]
lemma algValidTx_iff (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) :
    algValidTx G s tx ↔ ∀ i : V, tx i = true → eligible G s i :=
  Iff.rfl

/-- Projection of an arbitrary decision vector `tx : V → Bool` onto the eligible set of state `s`
by zeroing out ineligible coordinates. -/
private def projValidTx (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) : V → Bool :=
  fun i ↦
    let : Decidable (eligible G s i) := Classical.propDecidable _
    if eligible G s i then tx i else false

private lemma projValidTx_valid (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) :
    algValidTx G s (projValidTx G s tx) := by
  intro i hi
  simp only [projValidTx] at hi
  split_ifs at hi with hel
  exact hel

private lemma step_projValidTx (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) :
    step G s (projValidTx G s tx) = step G s tx := by
  funext i
  have htr : transmits G s (projValidTx G s tx) i ↔ transmits G s tx i := by
    simp only [transmits_iff, projValidTx]
    split_ifs with hel
    · exact Iff.rfl
    · simp only [hel, false_and]
  by_cases h : transmits G s tx i
  · rw [step_apply_of_transmits G (htr.mpr h), step_apply_of_transmits G h]
  · rw [step_apply_of_not_transmits G (mt htr.mp h), step_apply_of_not_transmits G h]

private lemma succeeds_projValidTx (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) (i : V) :
    succeeds G s (projValidTx G s tx) i ↔ succeeds G s tx i := by
  have htr : ∀ k, transmits G s (projValidTx G s tx) k ↔ transmits G s tx k := by
    intro k
    simp only [transmits_iff, projValidTx]
    split_ifs with hel
    · exact Iff.rfl
    · simp only [hel, false_and]
  simp only [succeeds_iff, htr]

end AlgCore

section AlgFinite

variable {V : Type*} [Fintype V]

/-- Eligible-node product probability `succP` computed in lines 386–393 of Algorithm 1. -/
def algTxProb (G : SimpleGraph V) (p : V → ℝ) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) : ℝ :=
  let : DecidablePred (eligible G s) := Classical.decPred _
  ∏ i ∈ Finset.univ.filter (eligible G s), if tx i then p i else 1 - p i

lemma algTxProb_apply (G : SimpleGraph V) (p : V → ℝ) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) :
    algTxProb G p s tx =
      let : DecidablePred (eligible G s) := Classical.decPred _
      ∏ i ∈ Finset.univ.filter (eligible G s), if tx i then p i else 1 - p i := by
  unfold algTxProb; rfl

variable [DecidableEq V]

/-- Transition probability matrix `transMat` accumulated in lines 375–402 of Algorithm 1. -/
def algTransMatrix (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T] :
    Matrix (V → Fin T) (V → Fin T) ℝ :=
  fun s s' ↦
    let : DecidablePred (algValidTx G s) := Classical.decPred _
    ∑ tx : V → Bool,
      if algValidTx G s tx then (if step G s tx = s' then algTxProb G p s tx else 0) else 0

lemma algTransMatrix_apply (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T]
    (s s' : V → Fin T) :
    algTransMatrix G p T s s' =
      let : DecidablePred (algValidTx G s) := Classical.decPred _
      ∑ tx : V → Bool,
        if algValidTx G s tx then (if step G s tx = s' then algTxProb G p s tx else 0) else 0 := by
  unfold algTransMatrix; rfl

/-- Literal pseudocode throughput output of Algorithm 1 (`new_main.tex`, lines 395–399 and 406–411),
which accumulates `succP` whenever `tx i = true` (omitting neighbor silence) and omits the packet
duration factor $T$. -/
def algRawThroughput (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T]
    (π : (V → Fin T) → ℝ) (i : V) : ℝ :=
  ∑ s : V → Fin T,
    (let : DecidablePred (fun tx : V → Bool ↦ algValidTx G s tx ∧ tx i = true) :=
      Classical.decPred _
     ∑ tx : V → Bool,
      if algValidTx G s tx ∧ tx i = true then algTxProb G p s tx else 0) * π s

lemma algRawThroughput_apply (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T]
    (π : (V → Fin T) → ℝ) (i : V) :
    algRawThroughput G p T π i =
      ∑ s : V → Fin T,
        (let : DecidablePred (fun tx : V → Bool ↦ algValidTx G s tx ∧ tx i = true) :=
          Classical.decPred _
         ∑ tx : V → Bool,
          if algValidTx G s tx ∧ tx i = true then algTxProb G p s tx else 0) * π s := by
  unfold algRawThroughput; rfl

/-- Corrected Algorithm 1 throughput output checking collision-free success `succeeds G s tx i`
and multiplying by the packet duration $T$ as in \eqref{eqMarkov}. -/
def algCorrectedThroughput (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T]
    (π : (V → Fin T) → ℝ) (i : V) : ℝ :=
  (T : ℝ) * ∑ s : V → Fin T,
    (let : DecidablePred (fun tx : V → Bool ↦ algValidTx G s tx ∧ succeeds G s tx i) :=
      Classical.decPred _
     ∑ tx : V → Bool,
      if algValidTx G s tx ∧ succeeds G s tx i then algTxProb G p s tx else 0) * π s

lemma algCorrectedThroughput_apply (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T]
    (π : (V → Fin T) → ℝ) (i : V) :
    algCorrectedThroughput G p T π i =
      (T : ℝ) * ∑ s : V → Fin T,
        (let : DecidablePred (fun tx : V → Bool ↦ algValidTx G s tx ∧ succeeds G s tx i) :=
          Classical.decPred _
         ∑ tx : V → Bool,
          if algValidTx G s tx ∧ succeeds G s tx i then algTxProb G p s tx else 0) * π s := by
  unfold algCorrectedThroughput; rfl

/-- Summing full Bernoulli weights `txWeight p tx` over all `tx` whose projection onto the
eligible nodes equals a valid vector `tx₀` recovers `algTxProb G p s tx₀`. -/
private lemma sum_fiber_projValidTx (G : SimpleGraph V) (p : V → ℝ) {T : ℕ} [NeZero T]
    (s : V → Fin T) {tx₀ : V → Bool} (hval : algValidTx G s tx₀) :
    (∑ tx : V → Bool, if projValidTx G s tx = tx₀ then txWeight p tx else 0) =
      algTxProb G p s tx₀ := by
  classical
  let E : Finset V := Finset.univ.filter (eligible G s)
  let A : V → Finset Bool := fun i ↦ if i ∈ E then {tx₀ i} else Finset.univ
  have hfib : ∀ tx : V → Bool, projValidTx G s tx = tx₀ ↔ tx ∈ Fintype.piFinset A := by
    intro tx
    rw [funext_iff, Fintype.mem_piFinset]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · by_cases hiE : i ∈ E
      · have hel : eligible G s i := (Finset.mem_filter.mp hiE).2
        have hi := h i
        simp only [projValidTx, hel, ite_true] at hi
        simp [A, hiE, hi]
      · simp [A, hiE]
    · have hi := h i
      by_cases hiE : i ∈ E
      · have hel : eligible G s i := (Finset.mem_filter.mp hiE).2
        simp only [A, hiE, ite_true, Finset.mem_singleton] at hi
        simp only [projValidTx, hel, ite_true, hi]
      · have hel : ¬ eligible G s i := fun h' ↦ hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h'⟩)
        have htx₀ : tx₀ i = false := by
          cases h0 : tx₀ i
          · rfl
          · exact False.elim (hel (hval i h0))
        simp only [projValidTx, hel, ite_false, htx₀]
  have hsum : (∑ tx : V → Bool, if projValidTx G s tx = tx₀ then txWeight p tx else 0) =
      ∑ tx ∈ Fintype.piFinset A, txWeight p tx := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext tx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hfib tx
  rw [hsum]
  simp_rw [txWeight_apply]
  rw [sum_piFinset_prod A (fun i b ↦ if b = true then p i else 1 - p i)]
  have hcoord : ∀ i : V, (∑ b ∈ A i, if b = true then p i else 1 - p i) =
      if i ∈ E then (if tx₀ i then p i else 1 - p i) else 1 := by
    intro i
    by_cases hiE : i ∈ E
    · simp [A, hiE]
    · simp [A, hiE]
  simp_rw [hcoord, ← Finset.prod_filter]
  rw [algTxProb_apply]
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp [E]

/-- Summing any function of `projValidTx G s tx` weighted by `algTxProb` over valid `tx₀`
equals summing the corresponding `txWeight`-weighted function over all `tx : V → Bool`. -/
private lemma sum_valid_algTxProb_eq_sum_txWeight (G : SimpleGraph V) (p : V → ℝ)
    {T : ℕ} [NeZero T] (s : V → Fin T) (g : (V → Bool) → ℝ) :
    (let : DecidablePred (algValidTx G s) := Classical.decPred _
     ∑ tx₀ : V → Bool, if algValidTx G s tx₀ then algTxProb G p s tx₀ * g tx₀ else 0) =
      ∑ tx : V → Bool, txWeight p tx * g (projValidTx G s tx) := by
  classical
  have h1 : (∑ tx₀ : V → Bool, if algValidTx G s tx₀ then algTxProb G p s tx₀ * g tx₀ else 0) =
      ∑ tx₀ : V → Bool, if algValidTx G s tx₀ then
        (∑ tx : V → Bool, if projValidTx G s tx = tx₀ then txWeight p tx * g tx₀ else 0)
      else 0 := by
    refine Finset.sum_congr rfl fun tx₀ _ ↦ ?_
    split_ifs with hval
    · rw [← sum_fiber_projValidTx G p s hval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun tx _ ↦ ?_
      split_ifs <;> ring
    · rfl
  rw [h1]
  have h2 : ∀ tx₀ : V → Bool,
      (if algValidTx G s tx₀ then
        (∑ tx : V → Bool, if projValidTx G s tx = tx₀ then txWeight p tx * g tx₀ else 0)
      else 0) =
      ∑ tx : V → Bool, if projValidTx G s tx = tx₀ then
        txWeight p tx * g (projValidTx G s tx) else 0 := by
    intro tx₀
    split_ifs with hval
    · refine Finset.sum_congr rfl fun tx _ ↦ ?_
      split_ifs with hfib
      · rw [hfib]
      · rfl
    · symm
      refine Finset.sum_eq_zero fun tx _ ↦ ?_
      split_ifs with hfib
      · exact False.elim (hval (hfib ▸ projValidTx_valid G s tx))
      · rfl
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tx _ ↦ ?_
  simp

/-- **Algorithm 1 transition matrix equivalence**: `algTransMatrix G p T` equals the exact
Markov transition matrix `transMatrix G p T`. -/
theorem algTransMatrix_eq_transMatrix (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T] :
    algTransMatrix G p T = transMatrix G p T := by
  ext s s'
  classical
  rw [algTransMatrix_apply, transMatrix_apply]
  have hrewrite : (∑ tx₀ : V → Bool,
      if algValidTx G s tx₀ then (if step G s tx₀ = s' then algTxProb G p s tx₀ else 0) else 0) =
      ∑ tx₀ : V → Bool,
        if algValidTx G s tx₀ then
          algTxProb G p s tx₀ * (if step G s tx₀ = s' then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun tx₀ _ ↦ ?_
    split_ifs <;> ring
  rw [hrewrite, sum_valid_algTxProb_eq_sum_txWeight]
  refine Finset.sum_congr rfl fun tx _ ↦ ?_
  rw [step_projValidTx]
  split_ifs <;> ring

/-- **Algorithm 1 corrected throughput equivalence**: restoring the neighbor-silence collision
check and the packet-duration multiplier $T$ makes Algorithm 1 agree identically with
`saturationThroughput G p T π i`. -/
theorem algCorrectedThroughput_eq_saturationThroughput
    (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T]
    (π : (V → Fin T) → ℝ) (i : V) :
    algCorrectedThroughput G p T π i = saturationThroughput G p T π i := by
  classical
  rw [algCorrectedThroughput_apply, saturationThroughput_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_comm _ (π s)]
  congr 1
  have hlhs : (let : DecidablePred (fun tx : V → Bool ↦ algValidTx G s tx ∧ succeeds G s tx i) :=
      Classical.decPred _
    ∑ tx₀ : V → Bool,
      if algValidTx G s tx₀ ∧ succeeds G s tx₀ i then algTxProb G p s tx₀ else 0) =
      ∑ tx₀ : V → Bool,
        if algValidTx G s tx₀ then
          algTxProb G p s tx₀ * (if succeeds G s tx₀ i then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun tx₀ _ ↦ ?_
    simp only [mul_ite, mul_one, mul_zero]
    by_cases hv : algValidTx G s tx₀
    · by_cases hs : succeeds G s tx₀ i
      · simp only [hv, hs, and_self, ite_true]
      · simp only [hv, hs, and_false, ite_true, ite_false]
    · simp only [hv, false_and, ite_false]
  rw [hlhs, sum_valid_algTxProb_eq_sum_txWeight, succProb_apply]
  refine Finset.sum_congr rfl fun tx _ ↦ ?_
  rw [succeeds_projValidTx]
  split_ifs <;> ring

private theorem algTxProb_k2_zero (T : ℕ) [NeZero T] (tx : Fin 2 → Bool) :
    algTxProb (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ (1 / 2 : ℝ)) (0 : Fin 2 → Fin T) tx = 1 / 4 := by
  rw [algTxProb_apply]
  convert (Fin.prod_univ_two
    (fun j ↦ if tx j = true then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ))).trans _
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact eligible_zero (⊤ : SimpleGraph (Fin 2)) j
  · cases tx 0 <;> cases tx 1 <;> norm_num

private theorem algRaw_inner_k2_zero (T : ℕ) [NeZero T] :
    (let : DecidablePred (fun tx : Fin 2 → Bool ↦
        algValidTx (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2 → Fin T) tx ∧ tx 0 = true) :=
      Classical.decPred _
     ∑ tx : Fin 2 → Bool,
      if algValidTx (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2 → Fin T) tx ∧ tx 0 = true then
        algTxProb (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ (1 / 2 : ℝ)) (0 : Fin 2 → Fin T) tx
      else 0) = 1 / 2 := by
  have hterm : ∀ tx : Fin 2 → Bool,
      (let : DecidablePred (fun tx' : Fin 2 → Bool ↦
          algValidTx (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2 → Fin T) tx' ∧ tx' 0 = true) :=
        Classical.decPred _
       if algValidTx (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2 → Fin T) tx ∧ tx 0 = true then
         algTxProb (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ (1 / 2 : ℝ)) (0 : Fin 2 → Fin T) tx
       else 0) =
      if tx 0 = true then (1 / 4 : ℝ) else 0 := by
    intro tx
    have hval : algValidTx (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2 → Fin T) tx :=
      fun j _ ↦ eligible_zero (⊤ : SimpleGraph (Fin 2)) j
    by_cases h0 : tx 0 = true
    · simp only [hval, h0, and_self, ite_true, algTxProb_k2_zero T tx]
    · split_ifs with h1
      · exact False.elim (h0 h1.2)
      · rfl
  simp_rw [hterm]
  rw [Fintype.sum_equiv (finTwoArrowEquiv Bool)
    (fun tx : Fin 2 → Bool ↦ if tx 0 = true then (1 / 4 : ℝ) else 0)
    (fun q : Bool × Bool ↦ if q.1 = true then (1 / 4 : ℝ) else 0) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  norm_num

private theorem succProb_k2_zero (T : ℕ) [NeZero T] :
    succProb (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ (1 / 2 : ℝ)) (0 : Fin 2 → Fin T) 0 = 1 / 4 := by
  rw [succProb_of_eligible (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ (1 / 2 : ℝ))
    (eligible_zero (⊤ : SimpleGraph (Fin 2)) 0)]
  dsimp only
  have hnbr : ∀ inst : DecidablePred (eligible (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2 → Fin T)),
      @Finset.filter _ (eligible (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2 → Fin T)) inst
        ((⊤ : SimpleGraph (Fin 2)).neighborFinset (0 : Fin 2)) = {1} := by
    intro inst
    ext j
    fin_cases j
    · simp
    · simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton,
        ne_eq, SimpleGraph.top_adj, Fin.mk_one, zero_ne_one, not_false_eq_true, iff_true]
      exact ⟨trivial, eligible_zero (⊤ : SimpleGraph (Fin 2)) 1⟩
  rw [hnbr, Finset.prod_singleton]
  norm_num

/-- **Counterexample 1 on $K_2$ (`T = 3`, `p ≡ 1/2`) under point mass $\delta_0$**: at the idle
state $s = (0, 0)$ of $K_2$, the unguarded Algorithm 1 inner sum counts both `tx = (true, false)`
and `tx = (true, true)` (yielding `1 / 2` without multiplying by $T = 3$), whereas
`saturationThroughput` equals $3 \cdot (1 / 4) = 3 / 4$. -/
theorem algRawThroughput_k2_T3_dirac_ne :
    let G : SimpleGraph (Fin 2) := ⊤
    let p : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let π : (Fin 2 → Fin 3) → ℝ := fun s ↦ if s = 0 then 1 else 0
    algRawThroughput G p 3 π 0 = 1 / 2 ∧
      saturationThroughput G p 3 π 0 = 3 / 4 ∧
      algRawThroughput G p 3 π 0 ≠ saturationThroughput G p 3 π 0 := by
  classical
  intro G p π
  have hraw : algRawThroughput G p 3 π 0 = 1 / 2 := by
    rw [algRawThroughput_apply, Finset.sum_eq_single (0 : Fin 2 → Fin 3)]
    · have hπ0 : π (0 : Fin 2 → Fin 3) = 1 := by simp [π]
      rw [hπ0, mul_one]
      exact algRaw_inner_k2_zero 3
    · intro s _ hs
      simp [π, hs]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ _))
  have hsat : saturationThroughput G p 3 π 0 = 3 / 4 := by
    rw [saturationThroughput_apply, Finset.sum_eq_single (0 : Fin 2 → Fin 3)]
    · have hπ0 : π (0 : Fin 2 → Fin 3) = 1 := by simp [π]
      rw [hπ0, one_mul, succProb_k2_zero 3]
      norm_num
    · intro s _ hs
      simp [π, hs]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ _))
  refine ⟨hraw, hsat, ?_⟩
  rw [hraw, hsat]
  norm_num

/-- **Counterexample 2 on $K_2$ (`T = 3`, `p ≡ 1/2`) with exact stationary distribution**: for
$G = K_2$, $T = 3$, and $p \equiv 1/2$, the unique stationary distribution $\pi$ of
`algTransMatrix G p 3` yields `algRawThroughput G p 3 π 0 = 1 / 5` whereas the true saturation
throughput is `saturationThroughput G p 3 π 0 = 3 / 10`. -/
theorem algRawThroughput_k2_T3_stationary_ne :
    let G : SimpleGraph (Fin 2) := ⊤
    let p : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let π : (Fin 2 → Fin 3) → ℝ := fun s ↦
      if s 0 = 0 ∧ s 1 = 0 then 2 / 5
      else if (s 0 = 1 ∧ s 1 = 2) ∨ (s 0 = 2 ∧ s 1 = 1) then 0
      else 1 / 10
    (∀ s, 0 ≤ π s) ∧
      (∑ s, π s = 1) ∧
      (∀ s', ∑ s, π s * algTransMatrix G p 3 s s' = π s') ∧
      algRawThroughput G p 3 π 0 = 1 / 5 ∧
      saturationThroughput G p 3 π 0 = 3 / 10 ∧
      algRawThroughput G p 3 π 0 ≠ saturationThroughput G p 3 π 0 := by
  classical
  intro G p π
  have hnonneg : ∀ s, 0 ≤ π s := by
    intro s
    simp only [π]
    split_ifs <;> norm_num
  have hsum1 : ∑ s, π s = 1 := by
    rw [← Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, finTwoArrowEquiv_symm_apply]
    norm_num [π]
  have hstat : ∀ s', ∑ s, π s * algTransMatrix G p 3 s s' = π s' := by
    rw [algTransMatrix_eq_transMatrix]
    intro s'
    simp_rw [transMatrix_apply, txWeight_apply, Fin.prod_univ_two]
    rw [← Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, finTwoArrowEquiv_symm_apply]
    have htx_sum : ∀ s : Fin 2 → Fin 3,
        (∑ tx : Fin 2 → Bool,
          if step G s tx = s' then
            (if tx 0 = true then p 0 else 1 - p 0) *
              (if tx 1 = true then p 1 else 1 - p 1)
          else 0) =
        ∑ b0 : Bool, ∑ b1 : Bool,
          if step G s ![b0, b1] = s' then
            (if b0 = true then p 0 else 1 - p 0) *
              (if b1 = true then p 1 else 1 - p 1)
          else 0 := by
      intro s
      rw [← Fintype.sum_equiv (finTwoArrowEquiv Bool).symm _ _ (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      simp [finTwoArrowEquiv_symm_apply]
    simp_rw [htx_sum]
    have hstep : ∀ (a b : Fin 3) (b0 b1 : Bool),
        step G ![a, b] ![b0, b1] =
          ![if a = 0 ∧ b = 0 ∧ b0 = true then (2 : Fin 3) else ⟨a.1 - 1, by omega⟩,
            if a = 0 ∧ b = 0 ∧ b1 = true then (2 : Fin 3) else ⟨b.1 - 1, by omega⟩] := by
      intro a b b0 b1
      funext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · by_cases h : a = 0 ∧ b = 0 ∧ b0 = true
        · have htr : transmits G ![a, b] ![b0, b1] 0 := by
            rw [transmits_iff, eligible_iff]
            refine ⟨⟨by simp [h.1], fun j hj ↦ ?_⟩, by simp [h.2.2]⟩
            fin_cases j
            · exact False.elim (G.loopless.irrefl 0 hj)
            · simp [h.2.1]
          rw [step_apply_of_transmits G htr]
          simp [h]
        · have hntr : ¬ transmits G ![a, b] ![b0, b1] 0 := by
            rw [transmits_iff, eligible_iff]
            rintro ⟨⟨ha, hb⟩, hb0⟩
            have hb' := hb 1 (by simp [G])
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at ha hb' hb0
            exact h ⟨ha, hb', hb0⟩
          rw [step_apply_of_not_transmits G hntr]
          simp [h]
      · by_cases h : a = 0 ∧ b = 0 ∧ b1 = true
        · have htr : transmits G ![a, b] ![b0, b1] 1 := by
            rw [transmits_iff, eligible_iff]
            refine ⟨⟨by simp [h.2.1], fun j hj ↦ ?_⟩, by simp [h.2.2]⟩
            fin_cases j
            · simp [h.1]
            · exact False.elim (G.loopless.irrefl 1 hj)
          rw [step_apply_of_transmits G htr]
          simp [h]
        · have hntr : ¬ transmits G ![a, b] ![b0, b1] 1 := by
            rw [transmits_iff, eligible_iff]
            rintro ⟨⟨hb, ha⟩, hb1⟩
            have ha' := ha 0 (by simp [G])
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at ha' hb hb1
            exact h ⟨ha', hb, hb1⟩
          rw [step_apply_of_not_transmits G hntr]
          simp [h]
    have hvec2 : ∀ x₀ x₁ y₀ y₁ : Fin 3,
        (![x₀, x₁] = ![y₀, y₁]) ↔ x₀ = y₀ ∧ x₁ = y₁ := fun x₀ x₁ y₀ y₁ ↦
      ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩, fun ⟨h0, h1⟩ ↦ by subst h0 h1; rfl⟩
    generalize hs'0 : s' 0 = c0
    generalize hs'1 : s' 1 = c1
    have hs'_eq : s' = ![c0, c1] := by
      funext i
      fin_cases i <;> simp [hs'0, hs'1]
    rw [hs'_eq]
    rcases c0 with ⟨_ | _ | _ | _, hlt0⟩ <;> rcases c1 with ⟨_ | _ | _ | _, hlt1⟩ <;>
      try omega
    all_goals
      simp only [hstep, hvec2, π, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Fin.zero_eta, Fin.reduceFinMk, Fin.reduceEq,
        Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.zero_add, Nat.reduceAdd, Nat.zero_sub, Nat.sub_self, Nat.reduceSub,
        and_self, and_false, false_and, true_and, and_true,
        or_false, or_true,
        ite_true, ite_false]
      norm_num
  have hraw : algRawThroughput G p 3 π 0 = 1 / 5 := by
    rw [algRawThroughput_apply]
    have hinner : ∀ s : Fin 2 → Fin 3,
        (let : DecidablePred (fun tx : Fin 2 → Bool ↦ algValidTx G s tx ∧ tx 0 = true) :=
          Classical.decPred _
         ∑ tx : Fin 2 → Bool,
          if algValidTx G s tx ∧ tx 0 = true then algTxProb G p s tx else 0) =
        if s 0 = 0 ∧ s 1 = 0 then 1 / 2 else 0 := by
      intro s
      by_cases hs : s 0 = 0 ∧ s 1 = 0
      · have hs0 : s = 0 := by
          funext i; fin_cases i <;> simp [hs.1, hs.2]
        subst hs0
        simp only [Pi.zero_apply, and_self, ite_true]
        exact algRaw_inner_k2_zero 3
      · simp only [hs, ite_false]
        refine Finset.sum_eq_zero fun tx _ ↦ ?_
        split_ifs with h
        · obtain ⟨hval, htx0⟩ := h
          have hel := hval 0 htx0
          rw [eligible_iff] at hel
          exact False.elim (hs ⟨hel.1, hel.2 1 (by simp [G])⟩)
        · rfl
    simp_rw [hinner]
    rw [← Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num [π]
  have hsat : saturationThroughput G p 3 π 0 = 3 / 10 := by
    rw [saturationThroughput_apply]
    have hsucc : ∀ s : Fin 2 → Fin 3,
        succProb G p s 0 = if s 0 = 0 ∧ s 1 = 0 then 1 / 4 else 0 := by
      intro s
      by_cases hs : s 0 = 0 ∧ s 1 = 0
      · have hs0 : s = 0 := by
          funext i; fin_cases i <;> simp [hs.1, hs.2]
        subst hs0
        simp only [Pi.zero_apply, and_self, ite_true]
        exact succProb_k2_zero 3
      · simp only [hs, ite_false]
        refine succProb_of_not_eligible G p fun hel ↦ ?_
        rw [eligible_iff] at hel
        exact hs ⟨hel.1, hel.2 1 (by simp [G])⟩
    simp_rw [hsucc]
    rw [← Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num [π]
  refine ⟨hnonneg, hsum1, hstat, hraw, hsat, ?_⟩
  rw [hraw, hsat]
  norm_num

end AlgFinite

end Algorithm1

end

end Papers.arxiv_2503_09869
