module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18632.Defs
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Product Noise Measures, Markov Chain Law Equality, and Weak Convergence

Product probability measures `noiseLayerMeasure` and `noiseGridMeasure` on space-time noise grids,
shift and mirror symmetries, equality in law between the graphical couplings (`graphicalEnv`,
`graphicalHardCore`) and the Markov chains (`envelopeKernel`, `hardCoreKernel`), immediate 1-step
ergodicity when $r = 1 - \varepsilon_0 - \varepsilon_1 = 0$, and weak convergence of both
$\tilde{H}_n$ and $H_n$ whenever $\mathbb{P}(X_0^{?^\mathbb{Z}}(t) = ?) \to 0$. Standard Lean
axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction

/-! ### Product Noise Laws and Spatial/Mirror Symmetries -/

section NoiseMeasures

/-- Product probability measure on a single spatial noise slice `NoiseLayer = ℤ → LocalNoise`. -/
noncomputable def noiseLayerMeasure (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    Measure NoiseLayer :=
  Measure.infinitePi fun _ : ℤ ↦ (noisePMF ε₀ ε₁ h).toMeasure

theorem noiseLayerMeasure_def (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    noiseLayerMeasure ε₀ ε₁ h = Measure.infinitePi fun _ : ℤ ↦ (noisePMF ε₀ ε₁ h).toMeasure := by
  exact rfl

instance instIsProbabilityMeasureNoiseLayerMeasure (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    IsProbabilityMeasure (noiseLayerMeasure ε₀ ε₁ h) := by
  rw [noiseLayerMeasure_def]; infer_instance

/-- Space-time i.i.d. product measure on `NoiseGrid = ℕ → NoiseLayer`. -/
noncomputable def noiseGridMeasure (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    Measure NoiseGrid :=
  Measure.infinitePi fun _ : ℕ ↦ noiseLayerMeasure ε₀ ε₁ h

theorem noiseGridMeasure_def (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    noiseGridMeasure ε₀ ε₁ h = Measure.infinitePi fun _ : ℕ ↦ noiseLayerMeasure ε₀ ε₁ h := by
  exact rfl

instance instIsProbabilityMeasureNoiseGridMeasure (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    IsProbabilityMeasure (noiseGridMeasure ε₀ ε₁ h) := by
  rw [noiseGridMeasure_def]; infer_instance

/-- Single-site marginal of `noiseLayerMeasure` at any site `i : ℤ`. -/
theorem noiseLayerMeasure_map_eval (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (i : ℤ) :
    (noiseLayerMeasure ε₀ ε₁ h).map (fun u : NoiseLayer ↦ u i) =
      (noisePMF ε₀ ε₁ h).toMeasure := by
  rw [noiseLayerMeasure_def, Measure.infinitePi_map_eval]

/-- Spatial translation invariance of `noiseLayerMeasure`. -/
theorem noiseLayerMeasure_map_shift (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (c : ℤ) :
    (noiseLayerMeasure ε₀ ε₁ h).map (fun u : NoiseLayer ↦ fun i ↦ u (i + c)) =
      noiseLayerMeasure ε₀ ε₁ h := by
  rw [noiseLayerMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (by fun_prop) (.pi s.countable_toSet fun _ _ ↦ ht _)]
  let emb : ℤ ↪ ℤ := addRightEmbedding c
  have hpre : ((fun u : NoiseLayer ↦ fun i ↦ u (i + c)) ⁻¹' ((s : Set ℤ).pi t)) =
      ((s.map emb : Finset ℤ) : Set ℤ).pi (fun j ↦ t (j - c)) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, emb,
      addRightEmbedding_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      add_sub_cancel_right]
  rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ ht _), Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [emb, addRightEmbedding_apply]

/-- Spatial mirror invariance of `noiseLayerMeasure` at time `t : ℕ`. -/
theorem noiseLayerMeasure_map_mirrorConfig (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (n t : ℕ) :
    (noiseLayerMeasure ε₀ ε₁ h).map (fun u : NoiseLayer ↦ mirrorConfig n t u) =
      noiseLayerMeasure ε₀ ε₁ h := by
  rw [noiseLayerMeasure_def]
  refine Measure.eq_infinitePi _ fun s t' ht' ↦ ?_
  rw [Measure.map_apply (measurable_mirrorConfig n t) (.pi s.countable_toSet fun _ _ ↦ ht' _)]
  let emb : ℤ ↪ ℤ := (mirrorEquiv n t).toEmbedding
  have hpre : ((fun u : NoiseLayer ↦ mirrorConfig n t u) ⁻¹' ((s : Set ℤ).pi t')) =
      ((s.map emb : Finset ℤ) : Set ℤ).pi (fun j ↦ t' (mirrorIdx n t j)) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, emb,
      Equiv.coe_toEmbedding, mirrorEquiv_apply, mirrorConfig_apply, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, mirrorIdx_mirrorIdx]
  rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ ht' _), Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [emb]

/-- Single-slice marginal of `noiseGridMeasure` at any time `t : ℕ`. -/
theorem noiseGridMeasure_map_eval (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (t : ℕ) :
    (noiseGridMeasure ε₀ ε₁ h).map (fun ω : NoiseGrid ↦ ω t) = noiseLayerMeasure ε₀ ε₁ h := by
  rw [noiseGridMeasure_def, Measure.infinitePi_map_eval]

/-- Spatial translation invariance of `noiseGridMeasure` under `shiftNoise c`. -/
theorem noiseGridMeasure_shiftNoise (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (c : ℤ) :
    (noiseGridMeasure ε₀ ε₁ h).map (shiftNoise c) = noiseGridMeasure ε₀ ε₁ h := by
  have hshift : shiftNoise c =
      fun ω : NoiseGrid ↦ fun t ↦ (fun u : NoiseLayer ↦ fun i ↦ u (i + c)) (ω t) := by
    funext ω t i; exact shiftNoise_apply c ω t i
  have hmeas : ∀ _ : ℕ, Measurable (fun u : NoiseLayer ↦ fun i ↦ u (i + c)) := fun _ ↦
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + c)
  rw [hshift, noiseGridMeasure_def, Measure.infinitePi_map_pi _ hmeas]
  simp only [noiseLayerMeasure_map_shift]

/-- Space-time mirror invariance of `noiseGridMeasure` under `mirrorNoise n`. -/
theorem noiseGridMeasure_mirrorNoise (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (n : ℕ) :
    (noiseGridMeasure ε₀ ε₁ h).map (mirrorNoise n) = noiseGridMeasure ε₀ ε₁ h := by
  have hmir : mirrorNoise n = fun ω : NoiseGrid ↦ fun t ↦ mirrorConfig n (t + 1) (ω t) := by
    funext ω t; exact congrFun (mirrorNoise_def n ω) t
  rw [hmir, noiseGridMeasure_def,
    Measure.infinitePi_map_pi _ (fun t ↦ measurable_mirrorConfig n (t + 1))]
  simp only [noiseLayerMeasure_map_mirrorConfig]

end NoiseMeasures

/-! ### Equality in Law Between Graphical Couplings and Markov Chains -/

section MarkovLaw

/-- Pushing forward `noiseLayerMeasure` along `graphicalStep n x` yields `envelopeKernel n x`. -/
theorem noiseLayerMeasure_map_graphicalStep (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (x : ℤ → EnvelopeState) :
    (noiseLayerMeasure ε₀ ε₁ h).map (graphicalStep n x) = envelopeKernel n ε₀ ε₁ h x := by
  have hstep : graphicalStep n x = fun u : NoiseLayer ↦ fun i ↦
      envelopeLocalFn n (windowAt n x i) (u i) := by
    funext u i; exact graphicalStep_apply n x u i
  rw [hstep, noiseLayerMeasure_def, envelopeKernel_apply,
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable _)]
  congr 1; funext i
  rw [PMF.toMeasure_map _ (noisePMF ε₀ ε₁ h) (measurable_of_countable _), envelopeLocalPMF_def]

/-- Pushing forward `noiseLayerMeasure` along `graphicalHardCoreStep n x` yields
`hardCoreKernel n x`. -/
theorem noiseLayerMeasure_map_graphicalHardCoreStep (n : ℕ) (ε₀ ε₁ : ℝ)
    (h : ValidNoiseParams ε₀ ε₁) (x : ℤ → Bool) :
    (noiseLayerMeasure ε₀ ε₁ h).map (graphicalHardCoreStep n x) =
      hardCoreKernel n ε₀ ε₁ h x := by
  have hstep : graphicalHardCoreStep n x = fun u : NoiseLayer ↦ fun i ↦
      hardCoreLocalFn n (windowAt n x i) (u i) := by
    funext u i; exact graphicalHardCoreStep_apply n x u i
  rw [hstep, noiseLayerMeasure_def, hardCoreKernel_apply,
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable _)]
  congr 1; funext i
  rw [PMF.toMeasure_map _ (noisePMF ε₀ ε₁ h) (measurable_of_countable _), hardCoreLocalPMF_def]

private def graphicalEnvPrefixTrunc (n : ℕ) (x₀ : ℤ → EnvelopeState) (t : ℕ) :
    (Finset.range t → NoiseLayer) → Fin (t + 1) → (ℤ → EnvelopeState) :=
  fun u i ↦ Nat.rec x₀
    (fun s acc ↦ if hs : s < t then graphicalStep n acc (u ⟨s, Finset.mem_range.mpr hs⟩) else acc)
    i.1

private lemma graphicalEnvPrefixTrunc_eq (n : ℕ) (x₀ : ℤ → EnvelopeState) (t : ℕ)
    (ω : NoiseGrid) (i : Fin (t + 1)) :
    graphicalEnvPrefixTrunc n x₀ t (fun s : Finset.range t ↦ ω s.1) i =
      graphicalEnv n x₀ ω i.1 := by
  rcases i with ⟨m, hm⟩
  dsimp only [graphicalEnvPrefixTrunc]
  induction m with
  | zero => exact (graphicalEnv_zero n x₀ ω).symm
  | succ m ih =>
    have hmt : m < t := Nat.lt_of_succ_lt_succ hm
    rw [graphicalEnv_succ]
    simp only [hmt, ↓reduceDIte]
    rw [ih (Nat.lt_of_succ_lt hm)]

private lemma measurable_graphicalEnvPrefixTrunc (n : ℕ) (x₀ : ℤ → EnvelopeState) (t : ℕ) :
    Measurable (graphicalEnvPrefixTrunc n x₀ t) := by
  refine measurable_pi_iff.mpr fun ⟨m, hm⟩ ↦ ?_
  dsimp only [graphicalEnvPrefixTrunc]
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hmt : m < t := Nat.lt_of_succ_lt_succ hm
    simp only [hmt, ↓reduceDIte]
    exact (measurable_graphicalStep n).comp
      ((ih (Nat.lt_of_succ_lt hm)).prodMk (measurable_pi_apply _))

private lemma indepFun_prefix_eval_noiseGrid (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (x₀ : ℤ → EnvelopeState) (t : ℕ) :
    IndepFun (fun ω : NoiseGrid ↦ fun i : Fin (t + 1) ↦ graphicalEnv n x₀ ω i.1)
      (fun ω : NoiseGrid ↦ ω t) (noiseGridMeasure ε₀ ε₁ h) := by
  have hind : iIndepFun (fun s (ω : NoiseGrid) ↦ ω s) (noiseGridMeasure ε₀ ε₁ h) := by
    rw [noiseGridMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (u : NoiseLayer) ↦ u) (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) :=
    Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have hfin : IndepFun (fun ω (s : Finset.range t) ↦ ω s.1)
      (fun ω (s : ({t} : Finset ℕ)) ↦ ω s.1) (noiseGridMeasure ε₀ ε₁ h) :=
    hind.indepFun_finset (Finset.range t) {t} hdisj (fun s ↦ measurable_pi_apply s)
  have hpref : (fun ω : NoiseGrid ↦ fun i : Fin (t + 1) ↦ graphicalEnv n x₀ ω i.1) =
      graphicalEnvPrefixTrunc n x₀ t ∘ (fun ω (s : Finset.range t) ↦ ω s.1) := by
    funext ω i; exact (graphicalEnvPrefixTrunc_eq n x₀ t ω i).symm
  have heval : (fun ω : NoiseGrid ↦ ω t) =
      (fun u : ({t} : Finset ℕ) → NoiseLayer ↦ u ⟨t, Finset.mem_singleton_self t⟩) ∘
        (fun ω (s : ({t} : Finset ℕ)) ↦ ω s.1) := rfl
  rw [hpref, heval]
  exact hfin.comp (measurable_graphicalEnvPrefixTrunc n x₀ t) (measurable_pi_apply _)

/-- Under `noiseGridMeasure ε₀ ε₁ h`, the graphical envelope process `graphicalEnv n x₀` has the
law of `TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (envelopeKernel n ε₀ ε₁ h)`. -/
theorem graphicalEnv_hasLaw_markovChainLaw (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (x₀ : ℤ → EnvelopeState) :
    HasLaw (fun ω t ↦ graphicalEnv n x₀ ω t)
      (TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (envelopeKernel n ε₀ ε₁ h))
      (noiseGridMeasure ε₀ ε₁ h) := by
  let P := noiseGridMeasure ε₀ ε₁ h
  let κ := envelopeKernel n ε₀ ε₁ h
  refine (TauCeti.Probability.hasLaw_markovChainLaw_iff (Measure.dirac x₀) κ
    (fun t ↦ (measurable_graphicalEnv n x₀ t).aemeasurable)).mpr ⟨?_, ?_⟩
  · have h0 : (fun ω : NoiseGrid ↦ graphicalEnv n x₀ ω 0) = fun _ ↦ x₀ :=
      funext (graphicalEnv_zero n x₀)
    rw [h0, Measure.map_const, measure_univ, one_smul]
  · intro t
    let pref : NoiseGrid → Fin (t + 1) → (ℤ → EnvelopeState) :=
      fun ω i ↦ graphicalEnv n x₀ ω i.1
    have hpref_meas : Measurable pref :=
      measurable_pi_iff.mpr fun i ↦ measurable_graphicalEnv n x₀ i.1
    have hjoint : (fun ω : NoiseGrid ↦ (pref ω, graphicalEnv n x₀ ω (t + 1))) =
        (fun p : (Fin (t + 1) → (ℤ → EnvelopeState)) × NoiseLayer ↦
          (p.1, graphicalStep n (p.1 (Fin.last t)) p.2)) ∘ (fun ω ↦ (pref ω, ω t)) := by
      funext ω; simp [pref, graphicalEnv_succ]
    have hind := indepFun_prefix_eval_noiseGrid n ε₀ ε₁ h x₀ t
    have hprod : P.map (fun ω ↦ (pref ω, ω t)) =
        (TauCeti.Probability.prefixLaw P (fun s ω ↦ graphicalEnv n x₀ ω s) (t + 1)).prod
          (noiseLayerMeasure ε₀ ε₁ h) := by
      rw [hind.map_prod_eq_prod_map_map hpref_meas.aemeasurable
          (measurable_pi_apply t).aemeasurable,
        noiseGridMeasure_map_eval,
        TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    have hfn : (fun p : (Fin (t + 1) → (ℤ → EnvelopeState)) × NoiseLayer ↦
        graphicalStep n (p.1 (Fin.last t)) p.2) =
        (fun q : (ℤ → EnvelopeState) × NoiseLayer ↦ graphicalStep n q.1 q.2) ∘
          fun p ↦ (p.1 (Fin.last t), p.2) := rfl
    have hstep_meas : Measurable (fun p : (Fin (t + 1) → (ℤ → EnvelopeState)) × NoiseLayer ↦
        (p.1, graphicalStep n (p.1 (Fin.last t)) p.2)) := by
      refine measurable_fst.prodMk ?_
      rw [hfn]
      exact (measurable_graphicalStep n).comp
        (((measurable_pi_apply (Fin.last t)).comp measurable_fst).prodMk measurable_snd)
    rw [hjoint, ← Measure.map_map hstep_meas (hpref_meas.prodMk (measurable_pi_apply t)), hprod]
    have : SFinite (TauCeti.Probability.prefixLaw P (fun s ω ↦ graphicalEnv n x₀ ω s) (t + 1)) := by
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]; infer_instance
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.map_apply hstep_meas (hA.prod hB),
      TauCeti.Probability.prefixLaw_compProd_apply_prod κ
        (fun s ↦ measurable_graphicalEnv n x₀ s) t hA hB,
      Measure.prod_apply (hstep_meas (hA.prod hB)),
      TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    have hsec : ∀ w : Fin (t + 1) → (ℤ → EnvelopeState),
        noiseLayerMeasure ε₀ ε₁ h
          (Prod.mk w ⁻¹' ((fun p : (Fin (t + 1) → (ℤ → EnvelopeState)) × NoiseLayer ↦
            (p.1, graphicalStep n (p.1 (Fin.last t)) p.2)) ⁻¹' (A ×ˢ B))) =
        A.indicator (fun w ↦ κ (w (Fin.last t)) B) w := by
      intro w
      by_cases hw : w ∈ A
      · have hpre_w : (Prod.mk w ⁻¹' ((fun p : (Fin (t + 1) → (ℤ → EnvelopeState)) × NoiseLayer ↦
            (p.1, graphicalStep n (p.1 (Fin.last t)) p.2)) ⁻¹' (A ×ˢ B))) =
            graphicalStep n (w (Fin.last t)) ⁻¹' B := by
          ext u; simp [hw]
        have hfn_w : (fun u : NoiseLayer ↦ graphicalStep n (w (Fin.last t)) u) =
            (fun q : (ℤ → EnvelopeState) × NoiseLayer ↦ graphicalStep n q.1 q.2) ∘
              fun u ↦ (w (Fin.last t), u) := rfl
        have hmeas_w : Measurable (fun u : NoiseLayer ↦ graphicalStep n (w (Fin.last t)) u) := by
          rw [hfn_w]
          exact (measurable_graphicalStep n).comp (measurable_const.prodMk measurable_id)
        rw [hpre_w, Set.indicator_of_mem hw, ← Measure.map_apply hmeas_w hB,
          noiseLayerMeasure_map_graphicalStep]
      · have hpre_w : (Prod.mk w ⁻¹' ((fun p : (Fin (t + 1) → (ℤ → EnvelopeState)) × NoiseLayer ↦
            (p.1, graphicalStep n (p.1 (Fin.last t)) p.2)) ⁻¹' (A ×ˢ B))) = ∅ := by
          ext u; simp [hw]
        rw [hpre_w, measure_empty, Set.indicator_of_notMem hw]
    simp_rw [hsec]
    rw [lintegral_indicator hA]
    exact setLIntegral_map hA ((κ.measurable_coe hB).comp (measurable_pi_apply (Fin.last t)))
      hpref_meas

/-- Marginal distribution of `graphicalEnv n x₀ ω t` equals `(envelopeKernel ^ t) ∘ₘ dirac x₀`. -/
theorem graphicalEnv_map_eq_pow_dirac (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (x₀ : ℤ → EnvelopeState) (t : ℕ) :
    (noiseGridMeasure ε₀ ε₁ h).map (fun ω ↦ graphicalEnv n x₀ ω t) =
      (envelopeKernel n ε₀ ε₁ h ^ t : Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) ∘ₘ
        Measure.dirac x₀ :=
  ((graphicalEnv_hasLaw_markovChainLaw n ε₀ ε₁ h x₀).eval_markovChainLaw
    (Measure.dirac x₀) (envelopeKernel n ε₀ ε₁ h) t).map_eq

end MarkovLaw

/-! ### Degenerate Regime `r = 0` (`ε₀ + ε₁ = 1`): Immediate 1-Step Absorption -/

section DegenerateRZero

/-- On any noise slice with no `.openSite`, `graphicalStep` is independent of the configuration. -/
theorem graphicalStep_eq_of_ne_openSite (n : ℕ) (x y : ℤ → EnvelopeState) {u : NoiseLayer}
    (hu : ∀ i, u i ≠ .openSite) :
    graphicalStep n x u = graphicalStep n y u := by
  funext i
  simp only [graphicalStep_apply]
  cases hui : u i with
  | forceZero => simp only [envelopeLocalFn_forceZero]
  | forceOne => simp only [envelopeLocalFn_forceOne]
  | openSite => exact absurd hui (hu i)

/-- When `rParam ε₀ ε₁ = 0`, almost every noise slice under `noiseLayerMeasure` avoids
`.openSite`. -/
theorem ae_ne_openSite_noiseLayerMeasure {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : rParam ε₀ ε₁ = 0) :
    ∀ᵐ u ∂noiseLayerMeasure ε₀ ε₁ h, ∀ i : ℤ, u i ≠ .openSite := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have heq : {u : NoiseLayer | ¬ u i ≠ .openSite} = (fun u : NoiseLayer ↦ u i) ⁻¹' {.openSite} := by
    ext u; simp
  rw [heq, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),
    noiseLayerMeasure_map_eval, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    noisePMF_openSite, hr, ENNReal.ofReal_zero]

/-- When `rParam ε₀ ε₁ = 0`, `envelopeKernel n ε₀ ε₁ h x` is independent of `x`. -/
theorem envelopeKernel_eq_of_rParam_eq_zero (n : ℕ) {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : rParam ε₀ ε₁ = 0) (x : ℤ → EnvelopeState) :
    envelopeKernel n ε₀ ε₁ h x = envelopeKernel n ε₀ ε₁ h (fun _ ↦ .unknown) := by
  rw [← noiseLayerMeasure_map_graphicalStep n ε₀ ε₁ h x,
    ← noiseLayerMeasure_map_graphicalStep n ε₀ ε₁ h (fun _ ↦ .unknown)]
  refine Measure.map_congr ?_
  filter_upwards [ae_ne_openSite_noiseLayerMeasure h hr] with u hu
  exact graphicalStep_eq_of_ne_openSite n x (fun _ ↦ .unknown) hu

/-- When `rParam ε₀ ε₁ = 0`, every positive power `(envelopeKernel ^ (t + 1)) ∘ₘ μ₀` collapses in
one step to `envelopeKernel (fun _ ↦ .unknown)`. -/
theorem envelopeKernel_pow_comp_eq_of_rParam_eq_zero (n : ℕ) {ε₀ ε₁ : ℝ}
    (h : ValidNoiseParams ε₀ ε₁) (hr : rParam ε₀ ε₁ = 0)
    (μ₀ : ProbabilityMeasure (ℤ → EnvelopeState)) (t : ℕ) :
    ((envelopeKernel n ε₀ ε₁ h ^ (t + 1) : Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) ∘ₘ
      (μ₀ : Measure (ℤ → EnvelopeState))) =
      envelopeKernel n ε₀ ε₁ h (fun _ ↦ .unknown) := by
  let κ := envelopeKernel n ε₀ ε₁ h
  have h1 : ∀ ν : Measure (ℤ → EnvelopeState), IsProbabilityMeasure ν →
      κ ∘ₘ ν = κ (fun _ ↦ .unknown) := by
    intro ν hν
    change ν.bind ⇑κ = κ (fun _ ↦ .unknown)
    have hcongr : (⇑κ : (ℤ → EnvelopeState) → Measure (ℤ → EnvelopeState)) =ᵐ[ν]
        fun _ ↦ κ (fun _ ↦ .unknown) :=
      Filter.Eventually.of_forall (envelopeKernel_eq_of_rParam_eq_zero n h hr)
    rw [Measure.bind_congr_right hcongr, Measure.bind_const, measure_univ, one_smul]
  induction t with
  | zero =>
    rw [pow_one]
    exact h1 (μ₀ : Measure _) inferInstance
  | succ t ih =>
    have hpow : κ ^ (t + 2) = κ ∘ₖ (κ ^ (t + 1)) := by
      have hcomm : t + 2 = 1 + (t + 1) := by omega
      rw [hcomm, Kernel.pow_add, pow_one]
    rw [hpow]
    change (μ₀ : Measure (ℤ → EnvelopeState)).bind ⇑(κ.comp (κ ^ (t + 1))) = _
    rw [← Measure.comp_assoc, ih]
    exact h1 _ inferInstance

/-- In the boundary regime `r = 0` (`ε₀ + ε₁ = 1`), the envelope PCA $\tilde{H}_n$ is ergodic. -/
theorem isErgodicPCA_of_rParam_eq_zero (n : ℕ) {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : rParam ε₀ ε₁ = 0) :
    IsErgodicPCA (envelopeKernel n ε₀ ε₁ h) := by
  let μ_inf : ProbabilityMeasure (ℤ → EnvelopeState) :=
    (envelopeKernel n ε₀ ε₁ h (fun _ ↦ .unknown)).toProbabilityMeasure
  refine isErgodicPCA_of_limit_eq (μ_inf := μ_inf) fun μ₀ ↦ ?_
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht ↦ ?_
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨k, rfl⟩
  apply Subtype.ext
  change (((envelopeKernel n ε₀ ε₁ h ^ (k + 1)) ∘ₘ (μ₀ : Measure _)).toProbabilityMeasure :
    Measure (ℤ → EnvelopeState)) = (μ_inf : Measure (ℤ → EnvelopeState))
  rw [Measure.coe_toProbabilityMeasure, envelopeKernel_pow_comp_eq_of_rParam_eq_zero n h hr μ₀ k]
  rfl

end DegenerateRZero

/-! ### Weak Convergence and Ergodicity Criterion from `P(X_0^{?^ℤ}(t) = ?) → 0` -/

section WeakConvergenceCriterion

/-- Spatial shift invariance of the unknown probability `P(X_i^{?^ℤ}(t) = ?)`. -/
theorem prob_graphicalEnv_allUnknown_eq_zero (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (t : ℕ) (i : ℤ) :
    (noiseGridMeasure ε₀ ε₁ h).real
      {ω | graphicalEnv n (fun _ ↦ .unknown) ω t i = .unknown} =
    (noiseGridMeasure ε₀ ε₁ h).real
      {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown} := by
  have hev : {ω : NoiseGrid | graphicalEnv n (fun _ ↦ .unknown) ω t i = .unknown} =
      shiftNoise i ⁻¹' {ω : NoiseGrid | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hsh := graphicalEnv_shiftNoise n i (fun _ ↦ .unknown) ω t 0
    simp only [zero_add] at hsh
    rw [hsh]
  have hshift_meas : Measurable (shiftNoise i) := by
    have hdef : shiftNoise i = fun ω : NoiseGrid ↦ fun s j ↦ ω s (j + i) :=
      funext (shiftNoise_def i)
    rw [hdef]
    exact measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (j + i)).comp (measurable_pi_apply s)
  have hmap : ((noiseGridMeasure ε₀ ε₁ h).map (shiftNoise i))
      {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown} =
      (noiseGridMeasure ε₀ ε₁ h)
        (shiftNoise i ⁻¹' {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown}) :=
    Measure.map_apply hshift_meas
      ((measurableSet_singleton (.unknown : EnvelopeState)).preimage
        ((measurable_pi_apply 0).comp (measurable_graphicalEnv n (fun _ ↦ .unknown) t)))
  rw [hev, Measure.real_def, ← hmap, noiseGridMeasure_shiftNoise, ← Measure.real_def]

/-- Every continuous real-valued function on the compact product space `ℤ → EnvelopeState` is
determined up to `ε` by a finite coordinate set `S : Finset ℤ`. -/
theorem exists_finset_oscillation_le (f : C(ℤ → EnvelopeState, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℤ, ∀ x y : ℤ → EnvelopeState, (∀ i ∈ S, x i = y i) → |f x - f y| ≤ ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hopen : ∀ x : ℤ → EnvelopeState,
      ∃ Sx : Finset ℤ, ∀ y : ℤ → EnvelopeState, (∀ i ∈ Sx, y i = x i) → |f y - f x| < ε / 2 := by
    intro x
    have hnhds : {y : ℤ → EnvelopeState | |f y - f x| < ε / 2} ∈ 𝓝 x :=
      (continuous_abs.comp (f.continuous.sub continuous_const)).isOpen_preimage
        (Set.Iio (ε / 2)) isOpen_Iio |>.mem_nhds (by simp [hε2])
    rw [nhds_pi, Filter.mem_pi] at hnhds
    rcases hnhds with ⟨I, hIfin, t, ht, hsub⟩
    refine ⟨hIfin.toFinset, fun y hy ↦ ?_⟩
    apply hsub
    intro i hi
    have hyi : y i = x i := hy i (hIfin.mem_toFinset.mpr hi)
    rw [hyi]
    exact mem_of_mem_nhds (ht i)
  choose Sx hSx using hopen
  let U : (ℤ → EnvelopeState) → Set (ℤ → EnvelopeState) := fun x ↦ {y | ∀ i ∈ Sx x, y i = x i}
  have hUopen : ∀ x, IsOpen (U x) := fun x ↦ by
    have heq : U x = ((Sx x : Set ℤ)).pi (fun i ↦ {x i}) := by ext y; simp [U]
    rw [heq]
    exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
  have hUcov : Set.univ ⊆ ⋃ x, U x := fun x _ ↦ Set.mem_iUnion.mpr ⟨x, fun _ _ ↦ rfl⟩
  rcases isCompact_univ.elim_finite_subcover U hUopen hUcov with ⟨F, hF⟩
  refine ⟨F.biUnion Sx, fun y z hyz ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ z)) with ⟨x, hxF, hzx⟩
  have hyx : y ∈ U x := fun i hi ↦
    (hyz i (Finset.mem_biUnion.mpr ⟨x, hxF, hi⟩)).trans (hzx i hi)
  have h1 : |f y - f x| < ε / 2 := hSx x y hyx
  have h2 : |f z - f x| < ε / 2 := hSx x z hzx
  calc |f y - f z| = |(f y - f x) - (f z - f x)| := by ring_nf
    _ ≤ |f y - f x| + |f z - f x| := abs_sub _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2.le
    _ = ε := add_halves ε

/-- Event in `NoiseGrid` that at least one site `i ∈ S` remains `.unknown` at time `t`
when started from `?^ℤ`. -/
def badUnknownSet (n : ℕ) (S : Finset ℤ) (t : ℕ) : Set NoiseGrid :=
  {ω | ∃ i ∈ S, graphicalEnv n (fun _ ↦ .unknown) ω t i = .unknown}

theorem badUnknownSet_def (n : ℕ) (S : Finset ℤ) (t : ℕ) :
    badUnknownSet n S t =
      {ω | ∃ i ∈ S, graphicalEnv n (fun _ ↦ .unknown) ω t i = .unknown} := by
  exact rfl

private lemma measurableSet_badUnknownSet (n : ℕ) (S : Finset ℤ) (t : ℕ) :
    MeasurableSet (badUnknownSet n S t) := by
  have heq : badUnknownSet n S t =
      ⋃ i ∈ S, {ω : NoiseGrid | graphicalEnv n (fun _ ↦ .unknown) ω t i = .unknown} := by
    ext ω; simp [badUnknownSet]
  rw [heq]
  exact Finset.measurableSet_biUnion S fun i _ ↦
    (measurableSet_singleton (.unknown : EnvelopeState)).preimage
      ((measurable_pi_apply i).comp (measurable_graphicalEnv n (fun _ ↦ .unknown) t))

private lemma measureReal_badUnknownSet_le (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (S : Finset ℤ) (t : ℕ) :
    (noiseGridMeasure ε₀ ε₁ h).real (badUnknownSet n S t) ≤
      (S.card : ℝ) * (noiseGridMeasure ε₀ ε₁ h).real
        {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown} := by
  have heq : badUnknownSet n S t =
      ⋃ i ∈ S, {ω : NoiseGrid | graphicalEnv n (fun _ ↦ .unknown) ω t i = .unknown} := by
    ext ω; simp [badUnknownSet]
  rw [heq]
  calc (noiseGridMeasure ε₀ ε₁ h).real
        (⋃ i ∈ S, {ω | graphicalEnv n (fun _ ↦ .unknown) ω t i = .unknown})
      ≤ ∑ i ∈ S, (noiseGridMeasure ε₀ ε₁ h).real
          {ω | graphicalEnv n (fun _ ↦ .unknown) ω t i = .unknown} :=
        measureReal_biUnion_finset_le S _
    _ = ∑ _i ∈ S, (noiseGridMeasure ε₀ ε₁ h).real
          {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown} :=
        Finset.sum_congr rfl fun i _ ↦ prob_graphicalEnv_allUnknown_eq_zero n ε₀ ε₁ h t i
    _ = (S.card : ℝ) * (noiseGridMeasure ε₀ ε₁ h).real
          {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown} := by
        simp [nsmul_eq_mul]

/-- Uniform finite-cylinder coupling bound between `((κ ^ t) ∘ₘ μ₀)` and
`((κ ^ t) ∘ₘ dirac ?^ℤ)`. -/
theorem abs_integral_pow_sub_allUnknown_le (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (μ₀ : ProbabilityMeasure (ℤ → EnvelopeState)) (f : (ℤ → EnvelopeState) →ᵇ ℝ)
    {ε : ℝ} {S : Finset ℤ}
    (hS : ∀ x y : ℤ → EnvelopeState, (∀ i ∈ S, x i = y i) → |f x - f y| ≤ ε) (t : ℕ) :
    |∫ y, f y ∂((envelopeKernel n ε₀ ε₁ h ^ t :
        Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) ∘ₘ (μ₀ : Measure (ℤ → EnvelopeState))) -
      ∫ y, f y ∂((envelopeKernel n ε₀ ε₁ h ^ t :
        Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) ∘ₘ
          Measure.dirac (fun _ ↦ .unknown))| ≤
      ε + 2 * ‖f‖ * (noiseGridMeasure ε₀ ε₁ h).real (badUnknownSet n S t) := by
  let κ := envelopeKernel n ε₀ ε₁ h
  let P := noiseGridMeasure ε₀ ε₁ h
  let x_unk : ℤ → EnvelopeState := fun _ ↦ .unknown
  have hpoint : ∀ x₀ : ℤ → EnvelopeState,
      |∫ y, f y ∂((κ ^ t) ∘ₘ Measure.dirac x₀) -
        ∫ y, f y ∂((κ ^ t) ∘ₘ Measure.dirac x_unk)| ≤
        ε + 2 * ‖f‖ * P.real (badUnknownSet n S t) := by
    intro x₀
    rw [← graphicalEnv_map_eq_pow_dirac n ε₀ ε₁ h x₀ t,
      ← graphicalEnv_map_eq_pow_dirac n ε₀ ε₁ h x_unk t,
      integral_map (measurable_graphicalEnv n x₀ t).aemeasurable f.continuous.aestronglyMeasurable,
      integral_map (measurable_graphicalEnv n x_unk t).aemeasurable
        f.continuous.aestronglyMeasurable]
    have hint1 : Integrable (fun ω ↦ f (graphicalEnv n x₀ ω t)) P :=
      (f.integrable _).comp_measurable (measurable_graphicalEnv n x₀ t)
    have hint2 : Integrable (fun ω ↦ f (graphicalEnv n x_unk ω t)) P :=
      (f.integrable _).comp_measurable (measurable_graphicalEnv n x_unk t)
    rw [← integral_sub hint1 hint2]
    let bound : NoiseGrid → ℝ :=
      (badUnknownSet n S t).indicator (fun _ ↦ 2 * ‖f‖) + fun _ ↦ ε
    have hdom : ∀ ω : NoiseGrid,
        ‖f (graphicalEnv n x₀ ω t) - f (graphicalEnv n x_unk ω t)‖ ≤ bound ω := by
      intro ω
      rw [Real.norm_eq_abs]
      dsimp only [bound, Pi.add_apply]
      by_cases hbad : ω ∈ badUnknownSet n S t
      · rw [Set.indicator_of_mem hbad]
        have h1 : |f (graphicalEnv n x₀ ω t)| ≤ ‖f‖ := f.norm_coe_le_norm _
        have h2 : |f (graphicalEnv n x_unk ω t)| ≤ ‖f‖ := f.norm_coe_le_norm _
        have hε_nn : 0 ≤ ε := by
          have := hS x_unk x_unk (fun _ _ ↦ rfl); simpa using this
        calc |f (graphicalEnv n x₀ ω t) - f (graphicalEnv n x_unk ω t)|
            ≤ |f (graphicalEnv n x₀ ω t)| + |f (graphicalEnv n x_unk ω t)| := abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add h1 h2
          _ ≤ 2 * ‖f‖ + ε := by linarith
      · rw [Set.indicator_of_notMem hbad, zero_add]
        refine hS _ _ fun i hi ↦ ?_
        have hnotunk : graphicalEnv n x_unk ω t i ≠ .unknown := fun heq ↦ hbad ⟨i, hi, heq⟩
        exact envelopeLe_ne_unknown_eq (graphicalEnv_le_allUnknown n x₀ ω t i) hnotunk
    have hbound_int : Integrable bound P :=
      ((integrable_const (2 * ‖f‖)).indicator (measurableSet_badUnknownSet n S t)).add
        (integrable_const ε)
    calc |∫ ω, (f (graphicalEnv n x₀ ω t) - f (graphicalEnv n x_unk ω t)) ∂P|
        ≤ ∫ ω, ‖f (graphicalEnv n x₀ ω t) - f (graphicalEnv n x_unk ω t)‖ ∂P := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ ω, bound ω ∂P :=
          integral_mono (hint1.sub hint2).norm hbound_int hdom
      _ = (∫ ω, (badUnknownSet n S t).indicator (fun _ ↦ 2 * ‖f‖) ω ∂P) + ∫ _ω : NoiseGrid, ε ∂P :=
          integral_add ((integrable_const (2 * ‖f‖)).indicator (measurableSet_badUnknownSet n S t))
            (integrable_const ε)
      _ = 2 * ‖f‖ * P.real (badUnknownSet n S t) + ε := by
          rw [integral_indicator (measurableSet_badUnknownSet n S t), integral_const,
            integral_const]
          simp [Measure.real_def, mul_comm]
      _ = ε + 2 * ‖f‖ * P.real (badUnknownSet n S t) := add_comm _ _
  have hbind : ∫ y, f y ∂((κ ^ t) ∘ₘ (μ₀ : Measure (ℤ → EnvelopeState))) =
      ∫ x₀, (∫ y, f y ∂((κ ^ t) ∘ₘ Measure.dirac x₀)) ∂(μ₀ : Measure (ℤ → EnvelopeState)) := by
    rw [Measure.integral_bind (κ ^ t).aemeasurable (f.integrable _)]
    congr 1; funext x₀
    change ∫ y, f y ∂((κ ^ t) x₀) = ∫ y, f y ∂((Measure.dirac x₀).bind ⇑(κ ^ t))
    rw [Measure.dirac_bind (κ ^ t).measurable]
  have hint_x₀ : Integrable (fun x₀ ↦ ∫ y, f y ∂((κ ^ t) ∘ₘ Measure.dirac x₀))
      (μ₀ : Measure (ℤ → EnvelopeState)) := by
    refine Integrable.of_bound ?_ ‖f‖ (Filter.Eventually.of_forall fun x₀ ↦ ?_)
    · exact (StronglyMeasurable.integral_kernel_prod_right'
          (κ := κ ^ t) (f.continuous.comp continuous_snd).stronglyMeasurable)
        |>.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun x₀ ↦ by
          change ∫ y, f y ∂((κ ^ t) x₀) = ∫ y, f y ∂((Measure.dirac x₀).bind ⇑(κ ^ t))
          rw [Measure.dirac_bind (κ ^ t).measurable])
    · rw [Real.norm_eq_abs]
      calc |∫ y, f y ∂((κ ^ t) ∘ₘ Measure.dirac x₀)|
          ≤ ∫ y, ‖f y‖ ∂((κ ^ t) ∘ₘ Measure.dirac x₀) := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _y : ℤ → EnvelopeState, ‖f‖ ∂((κ ^ t) ∘ₘ Measure.dirac x₀) :=
            integral_mono (f.integrable _).norm (integrable_const _) fun y ↦ f.norm_coe_le_norm y
        _ = ‖f‖ := by simp [probReal_univ]
  rw [hbind]
  have hconst_int :
      ∫ y, f y ∂((κ ^ t) ∘ₘ Measure.dirac x_unk) =
        ∫ _x₀ : ℤ → EnvelopeState, (∫ y, f y ∂((κ ^ t) ∘ₘ Measure.dirac x_unk))
          ∂(μ₀ : Measure (ℤ → EnvelopeState)) := by
    simp [probReal_univ]
  rw [hconst_int, ← integral_sub hint_x₀ (integrable_const _)]
  calc |∫ x₀, (∫ y, f y ∂((κ ^ t) ∘ₘ Measure.dirac x₀) -
          ∫ y, f y ∂((κ ^ t) ∘ₘ Measure.dirac x_unk)) ∂(μ₀ : Measure (ℤ → EnvelopeState))|
      ≤ ∫ x₀, ‖∫ y, f y ∂((κ ^ t) ∘ₘ Measure.dirac x₀) -
          ∫ y, f y ∂((κ ^ t) ∘ₘ Measure.dirac x_unk)‖ ∂(μ₀ : Measure (ℤ → EnvelopeState)) := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ _x₀ : ℤ → EnvelopeState, (ε + 2 * ‖f‖ * P.real (badUnknownSet n S t))
          ∂(μ₀ : Measure (ℤ → EnvelopeState)) :=
        integral_mono (hint_x₀.sub (integrable_const _)).norm (integrable_const _) fun x₀ ↦ by
          rw [Real.norm_eq_abs]; exact hpoint x₀
    _ = ε + 2 * ‖f‖ * P.real (badUnknownSet n S t) := by simp [probReal_univ]

/-- If $\mathbb{P}(X_0^{?^\mathbb{Z}}(t) = ?) \to 0$, then $\tilde{H}_n$ has a unique weak limit
`μ_inf` starting from every initial distribution, and `μ_inf` assigns measure zero to having any
`?` coordinate. -/
theorem exists_unique_limit_envelope_of_tendsto_unknown_zero (n : ℕ) (ε₀ ε₁ : ℝ)
    (h : ValidNoiseParams ε₀ ε₁)
    (hunk : Tendsto (fun t : ℕ ↦ (noiseGridMeasure ε₀ ε₁ h).real
      {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown}) atTop (𝓝 0)) :
    ∃! μ_inf : ProbabilityMeasure (ℤ → EnvelopeState),
      (∀ μ₀ : ProbabilityMeasure (ℤ → EnvelopeState),
        Tendsto (fun t : ℕ ↦
          ((envelopeKernel n ε₀ ε₁ h ^ t :
            Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) ∘ₘ
              (μ₀ : Measure (ℤ → EnvelopeState))).toProbabilityMeasure)
          atTop (𝓝 μ_inf)) ∧
      (μ_inf : Measure (ℤ → EnvelopeState)) {x | ∃ i : ℤ, x i = .unknown} = 0 := by
  let κ := envelopeKernel n ε₀ ε₁ h
  let P := noiseGridMeasure ε₀ ε₁ h
  let x_unk : ℤ → EnvelopeState := fun _ ↦ .unknown
  let u : ℕ → ProbabilityMeasure (ℤ → EnvelopeState) :=
    fun t ↦ ((κ ^ t) ∘ₘ Measure.dirac x_unk).toProbabilityMeasure
  have hseq : IsSeqCompact (Set.univ : Set (ProbabilityMeasure (ℤ → EnvelopeState))) :=
    @Dynamics.isSeqCompact_of_isCompact_probabilityMeasure
      (ℤ → EnvelopeState) _
      (TopologicalSpace.metrizableSpaceMetric (ℤ → EnvelopeState)) _ _
      Set.univ Dynamics.isCompact_probabilityMeasure_univ
  rcases hseq (fun _ ↦ Set.mem_univ _) with ⟨μ_inf, _, φ, hφ_mono, hφ_lim⟩
  have hu_lim : Tendsto u atTop (𝓝 μ_inf) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_finset_oscillation_le f.toContinuousMap (ε := ε / 3) (by linarith) with
      ⟨S, hS⟩
    have hbad_lim : Tendsto (fun t ↦ 2 * ‖f‖ * P.real (badUnknownSet n S t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ 2 * ‖f‖ * ((S.card : ℝ) *
          P.real {ω | graphicalEnv n x_unk ω t 0 = .unknown})) atTop (𝓝 0) := by
        simpa using (hunk.const_mul (S.card : ℝ)).const_mul (2 * ‖f‖)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun t ↦ ?_) (fun t ↦ ?_)
      · exact mul_nonneg (by positivity) measureReal_nonneg
      · exact mul_le_mul_of_nonneg_left (measureReal_badUnknownSet_le n ε₀ ε₁ h S t) (by positivity)
    rcases (Metric.tendsto_atTop.mp hbad_lim) (ε / 3) (by linarith) with ⟨T₁, hT₁⟩
    have hφ_int := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) f
    rcases (Metric.tendsto_atTop.mp hφ_int) (ε / 3) (by linarith) with ⟨K₁, hK₁⟩
    refine ⟨T₁, fun t ht ↦ ?_⟩
    let k := max K₁ t
    have hk_ge_t : t ≤ φ k := le_trans (le_max_right K₁ t) (hφ_mono.id_le k)
    rcases Nat.exists_eq_add_of_le hk_ge_t with ⟨m, hm⟩
    have hpow_split : (κ ^ φ k) ∘ₘ Measure.dirac x_unk =
        (κ ^ t) ∘ₘ ((κ ^ m) ∘ₘ Measure.dirac x_unk) := by
      rw [hm, Kernel.pow_add, ← Measure.comp_assoc]
    let μ_m : ProbabilityMeasure (ℤ → EnvelopeState) :=
      ((κ ^ m) ∘ₘ Measure.dirac x_unk).toProbabilityMeasure
    have hdiff1 : |∫ y, f y ∂(u (φ k) : Measure _) - ∫ y, f y ∂(u t : Measure _)| ≤
        ε / 3 + 2 * ‖f‖ * P.real (badUnknownSet n S t) := by
      have hrew : (u (φ k) : Measure (ℤ → EnvelopeState)) = (κ ^ t) ∘ₘ (μ_m : Measure _) := by
        simp only [u, μ_m, Measure.coe_toProbabilityMeasure, hpow_split]
      have hrew_t : (u t : Measure (ℤ → EnvelopeState)) = (κ ^ t) ∘ₘ Measure.dirac x_unk := by
        simp only [u, Measure.coe_toProbabilityMeasure]
      rw [hrew, hrew_t]
      exact abs_integral_pow_sub_allUnknown_le n ε₀ ε₁ h μ_m f hS t
    have hbad_lt : 2 * ‖f‖ * P.real (badUnknownSet n S t) < ε / 3 := by
      have := hT₁ t ht
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)] at this
      exact this
    have hφ_lt : |∫ y, f y ∂(u (φ k) : Measure _) - ∫ y, f y ∂(μ_inf : Measure _)| < ε / 3 := by
      simpa [Real.dist_eq] using hK₁ k (le_max_left K₁ t)
    rw [Real.dist_eq]
    calc |∫ y, f y ∂(u t : Measure _) - ∫ y, f y ∂(μ_inf : Measure _)|
        ≤ |∫ y, f y ∂(u t : Measure _) - ∫ y, f y ∂(u (φ k) : Measure _)| +
          |∫ y, f y ∂(u (φ k) : Measure _) - ∫ y, f y ∂(μ_inf : Measure _)| :=
          abs_sub_le _ _ _
      _ = |∫ y, f y ∂(u (φ k) : Measure _) - ∫ y, f y ∂(u t : Measure _)| +
          |∫ y, f y ∂(u (φ k) : Measure _) - ∫ y, f y ∂(μ_inf : Measure _)| := by
          rw [abs_sub_comm]
      _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
      _ = ε := by ring
  have hall_lim : ∀ μ₀ : ProbabilityMeasure (ℤ → EnvelopeState),
      Tendsto (fun t : ℕ ↦ ((κ ^ t) ∘ₘ (μ₀ : Measure _)).toProbabilityMeasure) atTop (𝓝 μ_inf) := by
    intro μ₀
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_finset_oscillation_le f.toContinuousMap (ε := ε / 3) (by linarith) with
      ⟨S, hS⟩
    have hbad_lim : Tendsto (fun t ↦ 2 * ‖f‖ * P.real (badUnknownSet n S t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ 2 * ‖f‖ * ((S.card : ℝ) *
          P.real {ω | graphicalEnv n x_unk ω t 0 = .unknown})) atTop (𝓝 0) := by
        simpa using (hunk.const_mul (S.card : ℝ)).const_mul (2 * ‖f‖)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ ↦ ?_) (fun t ↦ ?_)
      · exact mul_nonneg (by positivity) measureReal_nonneg
      · exact mul_le_mul_of_nonneg_left (measureReal_badUnknownSet_le n ε₀ ε₁ h S t) (by positivity)
    rcases (Metric.tendsto_atTop.mp hbad_lim) (ε / 3) (by linarith) with ⟨T₁, hT₁⟩
    have hu_int := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu_lim) f
    rcases (Metric.tendsto_atTop.mp hu_int) (ε / 3) (by linarith) with ⟨T₂, hT₂⟩
    refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    have h1 := abs_integral_pow_sub_allUnknown_le n ε₀ ε₁ h μ₀ f hS t
    have hbad_lt : 2 * ‖f‖ * P.real (badUnknownSet n S t) < ε / 3 := by
      have := hT₁ t (le_of_max_le_left ht)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)] at this
      exact this
    have hu_lt : |∫ y, f y ∂(u t : Measure _) - ∫ y, f y ∂(μ_inf : Measure _)| < ε / 3 := by
      simpa [Real.dist_eq] using hT₂ t (le_of_max_le_right ht)
    rw [Real.dist_eq]
    calc |∫ y, f y ∂(((κ ^ t) ∘ₘ (μ₀ : Measure _)).toProbabilityMeasure : Measure _) -
            ∫ y, f y ∂(μ_inf : Measure _)|
        ≤ |∫ y, f y ∂((κ ^ t) ∘ₘ (μ₀ : Measure _)) - ∫ y, f y ∂(u t : Measure _)| +
          |∫ y, f y ∂(u t : Measure _) - ∫ y, f y ∂(μ_inf : Measure _)| := by
          simpa [Measure.coe_toProbabilityMeasure] using
            abs_sub_le (∫ y, f y ∂((κ ^ t) ∘ₘ (μ₀ : Measure _)))
              (∫ y, f y ∂(u t : Measure _)) (∫ y, f y ∂(μ_inf : Measure _))
      _ < (ε / 3 + ε / 3) + ε / 3 := by
          have hu_coe : (u t : Measure _) =
              (κ ^ t) ∘ₘ Measure.dirac (fun _ ↦ .unknown) :=
            Measure.coe_toProbabilityMeasure _
          rw [hu_coe]
          rw [hu_coe] at hu_lt
          linarith
      _ = ε := by ring
  have hnull : (μ_inf : Measure (ℤ → EnvelopeState)) {x | ∃ i : ℤ, x i = .unknown} = 0 := by
    have heq : {x : ℤ → EnvelopeState | ∃ i : ℤ, x i = .unknown} =
        ⋃ i : ℤ, {x : ℤ → EnvelopeState | x i = .unknown} := by
      ext x; simp
    rw [heq, measure_iUnion_null_iff]
    intro i
    let E_i : Set (ℤ → EnvelopeState) := {x | x i = .unknown}
    have hclopen : IsClopen E_i := by
      have hpre : E_i = (fun x : ℤ → EnvelopeState ↦ x i) ⁻¹' {.unknown} := rfl
      rw [hpre]
      exact (isClopen_discrete _).preimage (continuous_apply i)
    have hlim_i : Tendsto (fun t : ℕ ↦ (u t : Measure _) E_i) atTop
        (𝓝 ((μ_inf : Measure _) E_i)) := by
      have hnn := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hu_lim hclopen
      simpa [ProbabilityMeasure.coeFn_def] using ENNReal.tendsto_coe.mpr hnn
    have hzero_i : Tendsto (fun t : ℕ ↦ (u t : Measure _) E_i) atTop (𝓝 0) := by
      have hreal : Tendsto (fun t : ℕ ↦ P.real {ω | graphicalEnv n x_unk ω t i = .unknown})
          atTop (𝓝 0) := by
        have heq_fn : (fun t : ℕ ↦ P.real {ω | graphicalEnv n x_unk ω t i = .unknown}) =
            (fun t : ℕ ↦ (noiseGridMeasure ε₀ ε₁ h).real
              {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown}) :=
          funext fun t ↦ prob_graphicalEnv_allUnknown_eq_zero n ε₀ ε₁ h t i
        rw [heq_fn]
        exact hunk
      have hev_eq : ∀ t : ℕ, (u t : Measure _) E_i =
          ENNReal.ofReal (P.real {ω | graphicalEnv n x_unk ω t i = .unknown}) := by
        intro t
        have hmap_i : (u t : Measure _) E_i =
            P ((fun ω ↦ graphicalEnv n x_unk ω t) ⁻¹' E_i) := by
          calc (u t : Measure _) E_i
              = ((κ ^ t) ∘ₘ Measure.dirac x_unk) E_i := by
                simp only [u, Measure.coe_toProbabilityMeasure]
            _ = (P.map (fun ω ↦ graphicalEnv n x_unk ω t)) E_i := by
                rw [graphicalEnv_map_eq_pow_dirac n ε₀ ε₁ h x_unk t]
            _ = P ((fun ω ↦ graphicalEnv n x_unk ω t) ⁻¹' E_i) :=
                Measure.map_apply (measurable_graphicalEnv n x_unk t) hclopen.isOpen.measurableSet
        have hev_set : ((fun ω ↦ graphicalEnv n x_unk ω t) ⁻¹' E_i) =
            {ω | graphicalEnv n x_unk ω t i = .unknown} := by
          ext ω; simp [E_i]
        rw [hmap_i, hev_set, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      simp_rw [hev_eq]
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    exact tendsto_nhds_unique hlim_i hzero_i
  exact ⟨μ_inf, ⟨hall_lim, hnull⟩, fun ν ⟨hν, _⟩ ↦ tendsto_nhds_unique (hν μ_inf) (hall_lim μ_inf)⟩

/-- Main ergodicity criterion for $\tilde{H}_n$: if $\mathbb{P}(X_0^{?^\mathbb{Z}}(t) = ?) \to 0$,
then `IsErgodicPCA (envelopeKernel n ε₀ ε₁ h)`. -/
theorem isErgodicPCA_envelope_of_tendsto_unknown_zero (n : ℕ) (ε₀ ε₁ : ℝ)
    (h : ValidNoiseParams ε₀ ε₁)
    (hunk : Tendsto (fun t : ℕ ↦ (noiseGridMeasure ε₀ ε₁ h).real
      {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown}) atTop (𝓝 0)) :
    IsErgodicPCA (envelopeKernel n ε₀ ε₁ h) := by
  rcases exists_unique_limit_envelope_of_tendsto_unknown_zero n ε₀ ε₁ h hunk with
    ⟨μ_inf, ⟨hall, _⟩, _⟩
  exact isErgodicPCA_of_limit_eq hall

/-- Coordinatewise embedding `toEnvelopePi : (ℤ → Bool) → (ℤ → EnvelopeState)` is a
topological closed embedding. -/
theorem isClosedEmbedding_toEnvelopePi :
    Topology.IsClosedEmbedding (fun x : ℤ → Bool ↦ fun i ↦ toEnvelope (x i)) := by
  refine Continuous.isClosedEmbedding ?_ ?_
  · exact continuous_pi fun i ↦ continuous_of_discreteTopology.comp (continuous_apply i)
  · intro x y hxy
    funext i
    exact toEnvelope_injective (congrFun hxy i)

/-- Pushing forward `((hardCoreKernel ^ t) ∘ₘ ν₀)` along coordinatewise `toEnvelope` equals
`((envelopeKernel ^ t) ∘ₘ (ν₀.map (fun x i ↦ toEnvelope (x i))))`. -/
theorem hardCoreKernel_pow_comp_map_toEnvelope (n : ℕ) (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (ν₀ : Measure (ℤ → Bool)) [IsProbabilityMeasure ν₀] (t : ℕ) :
    ((hardCoreKernel n ε₀ ε₁ h ^ t :
        Kernel (ℤ → Bool) (ℤ → Bool)) ∘ₘ ν₀).map
      (fun x i ↦ toEnvelope (x i)) =
    (envelopeKernel n ε₀ ε₁ h ^ t :
      Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) ∘ₘ
      (ν₀.map (fun x i ↦ toEnvelope (x i))) := by
  let ι : (ℤ → Bool) → (ℤ → EnvelopeState) := fun x i ↦ toEnvelope (x i)
  have hι_meas : Measurable ι := measurable_pi_iff.mpr fun i ↦
    measurable_toEnvelope.comp (measurable_pi_apply i)
  have hstep : ∀ ρ : Measure (ℤ → Bool), IsProbabilityMeasure ρ →
      (hardCoreKernel n ε₀ ε₁ h ∘ₘ ρ).map ι = envelopeKernel n ε₀ ε₁ h ∘ₘ (ρ.map ι) := by
    intro ρ hρ
    rw [Measure.map_bind (hardCoreKernel n ε₀ ε₁ h).aemeasurable hι_meas.aemeasurable,
      Measure.bind_map hι_meas.aemeasurable (envelopeKernel n ε₀ ε₁ h).aemeasurable]
    congr 1; funext x
    exact hardCoreKernel_map_toEnvelope n ε₀ ε₁ h x
  induction t with
  | zero =>
    have h0_hc : (hardCoreKernel n ε₀ ε₁ h ^ 0 :
        Kernel (ℤ → Bool) (ℤ → Bool)) = Kernel.id := pow_zero _
    have h0_env : (envelopeKernel n ε₀ ε₁ h ^ 0 :
        Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) = Kernel.id := pow_zero _
    rw [h0_hc, h0_env, Measure.id_comp, Measure.id_comp]
  | succ t ih =>
    have hpow_hc : hardCoreKernel n ε₀ ε₁ h ^ (t + 1) =
        hardCoreKernel n ε₀ ε₁ h ∘ₖ (hardCoreKernel n ε₀ ε₁ h ^ t) := by
      have hcomm : t + 1 = 1 + t := Nat.add_comm t 1
      rw [hcomm, Kernel.pow_add, pow_one]
    have hpow_env : envelopeKernel n ε₀ ε₁ h ^ (t + 1) =
        envelopeKernel n ε₀ ε₁ h ∘ₖ (envelopeKernel n ε₀ ε₁ h ^ t) := by
      have hcomm : t + 1 = 1 + t := Nat.add_comm t 1
      rw [hcomm, Kernel.pow_add, pow_one]
    rw [hpow_hc, hpow_env]
    change Measure.map ι
        (ν₀.bind ⇑((hardCoreKernel n ε₀ ε₁ h).comp (hardCoreKernel n ε₀ ε₁ h ^ t))) =
      (ν₀.map ι).bind ⇑((envelopeKernel n ε₀ ε₁ h).comp (envelopeKernel n ε₀ ε₁ h ^ t))
    rw [← Measure.comp_assoc, ← Measure.comp_assoc, hstep _ inferInstance, ih]

/-- Transfer of weak-convergence ergodicity from $\tilde{H}_n$ to $H_n$ whenever the stationary
limit `μ_inf` of $\tilde{H}_n$ assigns measure zero to `{x | ∃ i, x i = .unknown}`. -/
theorem isErgodicPCA_hardCore_of_envelope_limit_null_unknown (n : ℕ) (ε₀ ε₁ : ℝ)
    (h : ValidNoiseParams ε₀ ε₁) (μ_inf : ProbabilityMeasure (ℤ → EnvelopeState))
    (hlim : ∀ μ₀ : ProbabilityMeasure (ℤ → EnvelopeState),
      Tendsto (fun t : ℕ ↦
        ((envelopeKernel n ε₀ ε₁ h ^ t :
          Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) ∘ₘ
            (μ₀ : Measure (ℤ → EnvelopeState))).toProbabilityMeasure)
        atTop (𝓝 μ_inf))
    (hnull : (μ_inf : Measure (ℤ → EnvelopeState)) {x | ∃ i : ℤ, x i = .unknown} = 0) :
    IsErgodicPCA (hardCoreKernel n ε₀ ε₁ h) := by
  let ι : (ℤ → Bool) → (ℤ → EnvelopeState) := fun x i ↦ toEnvelope (x i)
  have hι_emb : Topology.IsClosedEmbedding ι := isClosedEmbedding_toEnvelopePi
  have hι_meas : MeasurableEmbedding ι := hι_emb.measurableEmbedding
  have hrange : Set.range ι = {y : ℤ → EnvelopeState | ∀ i : ℤ, y i ≠ .unknown} := by
    ext y
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩ i; exact toEnvelope_ne_unknown (x i)
    · intro hy
      refine ⟨fun i ↦ match y i with | .zero => false | .one => true | .unknown => false, ?_⟩
      funext i
      cases hyi : y i with
      | zero => dsimp only [ι]; rw [hyi]; simp
      | one => dsimp only [ι]; rw [hyi]; simp
      | unknown => exact absurd hyi (hy i)
  have hrange_compl : (Set.range ι)ᶜ = {y : ℤ → EnvelopeState | ∃ i : ℤ, y i = .unknown} := by
    rw [hrange]; ext y; simp
  have hae_range : ∀ᵐ y ∂(μ_inf : Measure (ℤ → EnvelopeState)), y ∈ Set.range ι := by
    have hcompl : {y : ℤ → EnvelopeState | y ∉ Set.range ι} =
        {y : ℤ → EnvelopeState | ∃ i : ℤ, y i = .unknown} := hrange_compl
    rw [ae_iff, hcompl]
    exact hnull
  let ν_inf_meas : Measure (ℤ → Bool) :=
    (μ_inf : Measure (ℤ → EnvelopeState)).comap ι
  have hν_prob : IsProbabilityMeasure ν_inf_meas := by
    refine ⟨?_⟩
    rw [hι_meas.comap_apply, Set.image_univ, ← prob_compl_eq_zero_iff hι_meas.measurableSet_range]
    rw [hrange_compl]
    exact hnull
  let ν_inf : ProbabilityMeasure (ℤ → Bool) := ⟨ν_inf_meas, hν_prob⟩
  have hν_map : ν_inf.map ι = μ_inf := by
    apply Subtype.ext
    change ν_inf_meas.map ι = (μ_inf : Measure (ℤ → EnvelopeState))
    rw [hι_meas.map_comap, Measure.restrict_eq_self_of_ae_mem hae_range]
  refine isErgodicPCA_of_limit_eq (μ_inf := ν_inf) fun ν₀ ↦ ?_
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  rcases ContinuousMap.exists_extension' hι_emb g.toContinuousMap with ⟨f_cont, hf_ext⟩
  let f : (ℤ → EnvelopeState) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f_cont
  have hf_comp : ∀ x : ℤ → Bool, f (ι x) = g x := fun x ↦ congrFun hf_ext x
  have hpush_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hlim (ν₀.map ι))) f
  have hmap_eq : ∀ t : ℕ,
      (((hardCoreKernel n ε₀ ε₁ h ^ t :
          Kernel (ℤ → Bool) (ℤ → Bool)) ∘ₘ
            (ν₀ : Measure (ℤ → Bool))).toProbabilityMeasure :
          Measure (ℤ → Bool)).map ι =
      (((envelopeKernel n ε₀ ε₁ h ^ t :
          Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) ∘ₘ
            ((ν₀.map ι : ProbabilityMeasure (ℤ → EnvelopeState)) :
              Measure (ℤ → EnvelopeState))).toProbabilityMeasure :
          Measure (ℤ → EnvelopeState)) := by
    intro t
    rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
      ProbabilityMeasure.toMeasure_map]
    exact hardCoreKernel_pow_comp_map_toEnvelope n ε₀ ε₁ h (ν₀ : Measure _) t
  have hint_t : ∀ t : ℕ,
      ∫ x, g x ∂(((hardCoreKernel n ε₀ ε₁ h ^ t :
          Kernel (ℤ → Bool) (ℤ → Bool)) ∘ₘ
            (ν₀ : Measure (ℤ → Bool))).toProbabilityMeasure :
          Measure (ℤ → Bool)) =
      ∫ y, f y ∂(((envelopeKernel n ε₀ ε₁ h ^ t :
          Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) ∘ₘ
            ((ν₀.map ι : ProbabilityMeasure (ℤ → EnvelopeState)) :
              Measure (ℤ → EnvelopeState))).toProbabilityMeasure :
          Measure (ℤ → EnvelopeState)) := by
    intro t
    rw [← hmap_eq t, integral_map hι_meas.measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    simp_rw [hf_comp]
  have hint_inf :
      ∫ x, g x ∂(ν_inf : Measure (ℤ → Bool)) =
        ∫ y, f y ∂(μ_inf : Measure (ℤ → EnvelopeState)) := by
    rw [← hν_map, ProbabilityMeasure.toMeasure_map,
      integral_map hι_meas.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    simp_rw [hf_comp]
  simp_rw [hint_t, hint_inf]
  exact hpush_lim

/-- Main ergodicity criterion for $H_n$: if $\mathbb{P}(X_0^{?^\mathbb{Z}}(t) = ?) \to 0$,
then `IsErgodicPCA (hardCoreKernel n ε₀ ε₁ h)`. -/
theorem isErgodicPCA_hardCore_of_tendsto_unknown_zero (n : ℕ) (ε₀ ε₁ : ℝ)
    (h : ValidNoiseParams ε₀ ε₁)
    (hunk : Tendsto (fun t : ℕ ↦ (noiseGridMeasure ε₀ ε₁ h).real
      {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown}) atTop (𝓝 0)) :
    IsErgodicPCA (hardCoreKernel n ε₀ ε₁ h) := by
  rcases exists_unique_limit_envelope_of_tendsto_unknown_zero n ε₀ ε₁ h hunk with
    ⟨μ_inf, ⟨hall, hnull⟩, _⟩
  exact isErgodicPCA_hardCore_of_envelope_limit_null_unknown n ε₀ ε₁ h μ_inf hall hnull

end WeakConvergenceCriterion

end Papers.arxiv_2506_18632
