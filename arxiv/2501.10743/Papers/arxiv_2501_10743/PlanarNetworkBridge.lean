module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songita Das and Gourab Ghatak, "Analysis of Age-Energy Trade-off in IoT Networks Using Stochastic
Geometry", arXiv:2501.10743 (v1), https://arxiv.org/abs/2501.10743. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import TauCeti.Probability.PointProcess.Poisson.Construction
public import Papers.arxiv_2501_10743.DiskFadingBridge

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Whole-$\mathbb{R}^2$ Planar PPP Realization, Sandwich Bridges, and Non-Vacuity

This module constructs an explicit whole-$\mathbb{R}^2$ homogeneous Poisson point process plus
i.i.d. $\mathrm{Exp}(1)$ Rayleigh fading sample space (`PlanarNetworkOmega`,
`planarNetworkMeasure`, `planarNetworkPointProcess`, `planarNetworkState`), proves that it
realizes `IsPoissonRandomMeasure` with intensity `planarIntensity p.lam`, links its disk state
directly to the Theorems 1–3 analytical series (`repairedJspLowerCaseB`, `repairedJspLowerCaseC`,
`repairedJspUpper`), and establishes strict positivity (non-vacuity) on `defaultNetworkParams`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_10743

open Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Whole-$\mathbb{R}^2$ Planar PPP and Rayleigh Fading Sample Space -/

scoped instance instSigmaFinitePlanarIntensity (lam : ℝ) : SigmaFinite (planarIntensity lam) :=
  ⟨⟨{ set := fun n ↦ MeasureTheory.spanningSets (volume : Measure (EuclideanSpace ℝ (Fin 2))) n
      set_mem := fun _ ↦ Set.mem_univ _
      finite := fun n ↦ by
        rw [planarIntensity_def, smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (MeasureTheory.measure_spanningSets_lt_top _ n)
      spanning := MeasureTheory.iUnion_spanningSets _ }⟩⟩

/-- Canonical product sample space carrying the interior disk count $K$, i.i.d. uniform disk
positions, i.i.d. $\mathrm{Exp}(1)$ Rayleigh fading gains, and an independent exterior Poisson
point process outside $\mathcal{B}(s_1, R)$. -/
abbrev PlanarNetworkOmega : Type :=
  ℕ × (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) × Measure (EuclideanSpace ℝ (Fin 2))

/-- Probability measure on `PlanarNetworkOmega` combining `poissonMeasure (diskMeanNNReal λ R)`,
i.i.d. `uniformDiskMeasure s₁ R`, i.i.d. `expMeasure 1`, and the exterior `poissonLaw`. -/
@[expose] def planarNetworkMeasure (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    Measure PlanarNetworkOmega :=
  (poissonMeasure (diskMeanNNReal p.lam p.radius)).prod
    ((Measure.infinitePi fun _ : ℕ ↦ uniformDiskMeasure s₁ p.radius).prod
      ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).prod
        ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ).poissonLaw))

/-- Definitional equation for `planarNetworkMeasure`. -/
lemma planarNetworkMeasure_def (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    planarNetworkMeasure p s₁ =
      (poissonMeasure (diskMeanNNReal p.lam p.radius)).prod
        ((Measure.infinitePi fun _ : ℕ ↦ uniformDiskMeasure s₁ p.radius).prod
          ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).prod
            ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ).poissonLaw)) := rfl

private lemma isPoissonRandomMeasure_poissonLaw {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] :
    IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    (fun _ hf ↦ Measure.laplaceFunctional_poissonLaw Λ hf)

private lemma isProbabilityMeasure_poissonLaw {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] :
    IsProbabilityMeasure Λ.poissonLaw :=
  (isPoissonRandomMeasure_poissonLaw Λ).isProbabilityMeasure

private lemma isProbabilityMeasure_planarDiskInf {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ uniformDiskMeasure s₁ p.radius) := by
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ p.radius) :=
    isProbabilityMeasure_uniformDiskMeasure s₁ hp.2.1
  infer_instance

private lemma isProbabilityMeasure_expInf :
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  infer_instance

/-- `planarNetworkMeasure p s₁` is a probability measure whenever `p.IsPositive`. -/
theorem isProbabilityMeasure_planarNetworkMeasure {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) : IsProbabilityMeasure (planarNetworkMeasure p s₁) := by
  let _ := isProbabilityMeasure_planarDiskInf hp s₁
  let _ := isProbabilityMeasure_expInf
  let _ := isProbabilityMeasure_poissonLaw ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ)
  rw [planarNetworkMeasure]
  infer_instance

/-- Interior disk point process constructed from the first `ω.1` uniform disk coordinates. -/
@[expose] def planarNetworkDiskPP (ω : PlanarNetworkOmega) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ i ∈ Finset.range ω.1, Measure.dirac (ω.2.1 i)

/-- Definitional equation for `planarNetworkDiskPP`. -/
lemma planarNetworkDiskPP_def (ω : PlanarNetworkOmega) :
    planarNetworkDiskPP ω = ∑ i ∈ Finset.range ω.1, Measure.dirac (ω.2.1 i) := rfl

/-- Exterior Poisson point process coordinate on $\mathcal{B}(s_1, R)^c$. -/
@[expose] def planarNetworkExtPP (ω : PlanarNetworkOmega) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ω.2.2.2

/-- Definitional equation for `planarNetworkExtPP`. -/
lemma planarNetworkExtPP_def (ω : PlanarNetworkOmega) :
    planarNetworkExtPP ω = ω.2.2.2 := rfl

/-- Total whole-$\mathbb{R}^2$ point process obtained by superimposing interior and exterior
Poisson point processes on `PlanarNetworkOmega`. -/
@[expose] def planarNetworkPointProcess (ω : PlanarNetworkOmega) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  planarNetworkDiskPP ω + planarNetworkExtPP ω

/-- Definitional equation for `planarNetworkPointProcess`. -/
lemma planarNetworkPointProcess_def (ω : PlanarNetworkOmega) :
    planarNetworkPointProcess ω = planarNetworkDiskPP ω + planarNetworkExtPP ω := rfl

/-- Realized `FadingDiskState` induced by a sample point `ω : PlanarNetworkOmega`. -/
@[expose] def planarNetworkState (s₁ : EuclideanSpace ℝ (Fin 2)) (ω : PlanarNetworkOmega) :
    FadingDiskState where
  count := ω.1
  txPositions := fun i : Fin ω.1 ↦ ω.2.1 i.1
  receiverPos := s₁
  fadingGains := fun i : Fin ω.1 ↦ ω.2.2.1 i.1

/-- Definitional equation for `planarNetworkState`. -/
lemma planarNetworkState_def (s₁ : EuclideanSpace ℝ (Fin 2)) (ω : PlanarNetworkOmega) :
    planarNetworkState s₁ ω =
      { count := ω.1
        txPositions := fun i : Fin ω.1 ↦ ω.2.1 i.1
        receiverPos := s₁
        fadingGains := fun i : Fin ω.1 ↦ ω.2.2.1 i.1 } := rfl

private lemma measurable_sumDirac :
    Measurable (fun nx : ℕ × (ℕ → EuclideanSpace ℝ (Fin 2)) ↦
      ∑ i ∈ Finset.range nx.1, Measure.dirac (nx.2 i)) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  dsimp only
  exact Finset.measurable_sum _ fun i _ ↦ Measure.measurable_dirac.comp (measurable_pi_apply i)

private lemma measurable_planarNetworkDiskPP : Measurable planarNetworkDiskPP := by
  have hcomp : planarNetworkDiskPP =
      (fun nx : ℕ × (ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        ∑ i ∈ Finset.range nx.1, Measure.dirac (nx.2 i)) ∘
      fun ω : PlanarNetworkOmega ↦ (ω.1, ω.2.1) := rfl
  rw [hcomp]
  exact measurable_sumDirac.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

private lemma isPoissonRandomMeasure_add {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N M : Ω → Measure X} {Λ₁ Λ₂ : Measure X}
    (hN : IsPoissonRandomMeasure P N Λ₁) (hM : IsPoissonRandomMeasure P M Λ₂)
    (hind : IndepFun N M P) :
    IsPoissonRandomMeasure P (fun ω ↦ N ω + M ω) (Λ₁ + Λ₂) := by
  refine isPoissonRandomMeasure_of_laplaceFunctional (hN.measurable.add hM.measurable)
    fun f hf ↦ ?_
  rw [hind.laplaceFunctional_add hN.measurable hM.measurable hf,
    hN.laplaceFunctional_eq_expNeg hf, hM.laplaceFunctional_eq_expNeg hf,
    ← ENNReal.coe_mul, ← ENNReal.expNeg_add, lintegral_add_measure]

private lemma diskMean_smul_uniformDiskMeasure {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 < R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ((diskMeanNNReal lam R : ℝ≥0∞) • uniformDiskMeasure s₁ R) =
      (planarIntensity lam).restrict (diskSet s₁ R) := by
  rw [uniformDiskMeasure_eq_smul_closedBall hR s₁, smul_smul, planarIntensity_def,
    Measure.restrict_smul]
  have hcoe : (diskMeanNNReal lam R : ℝ≥0∞) = ENNReal.ofReal (lam * Real.pi * R ^ 2) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    exact ENNReal.coe_inj.mpr (Subtype.ext (coe_diskMeanNNReal hlam R))
  rw [hcoe, mul_assoc lam Real.pi (R ^ 2), ENNReal.ofReal_mul hlam, mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    mul_one]

private lemma map_planarNetworkExtPP {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    (planarNetworkMeasure p s₁).map planarNetworkExtPP =
      ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ).poissonLaw := by
  let _ := isProbabilityMeasure_planarDiskInf hp s₁
  let _ := isProbabilityMeasure_expInf
  let _ := isProbabilityMeasure_poissonLaw ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ)
  have hext_meas : Measurable planarNetworkExtPP :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  ext S hS
  rw [Measure.map_apply hext_meas hS]
  have hpre : planarNetworkExtPP ⁻¹' S = Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ S)) := by
    ext ω; simp [planarNetworkExtPP]
  rw [hpre, planarNetworkMeasure, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, measure_univ, one_mul, one_mul, one_mul]

private lemma isPoissonRandomMeasure_planarNetworkExtPP {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    IsPoissonRandomMeasure (planarNetworkMeasure p s₁) planarNetworkExtPP
      ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ) := by
  let _ : IsProbabilityMeasure (planarNetworkMeasure p s₁) :=
    isProbabilityMeasure_planarNetworkMeasure hp s₁
  let _ : IsProbabilityMeasure
      ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ).poissonLaw :=
    isProbabilityMeasure_poissonLaw _
  have hext_meas : Measurable planarNetworkExtPP :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact (isPoissonRandomMeasure_poissonLaw _).of_identDistrib hext_meas
    ⟨aemeasurable_id, hext_meas.aemeasurable, by simpa using (map_planarNetworkExtPP hp s₁).symm⟩

/-- The point process `planarNetworkPointProcess` under `planarNetworkMeasure p s₁` is a
homogeneous planar Poisson point process on all of $\mathbb{R}^2$ with intensity
`planarIntensity p.lam`. -/
theorem isPoissonRandomMeasure_planarNetworkPointProcess {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    IsPoissonRandomMeasure (planarNetworkMeasure p s₁) planarNetworkPointProcess
      (planarIntensity p.lam) := by
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ p.radius) :=
    isProbabilityMeasure_uniformDiskMeasure s₁ hp.2.1
  let _ := isProbabilityMeasure_planarDiskInf hp s₁
  let _ := isProbabilityMeasure_expInf
  let _ := isProbabilityMeasure_poissonLaw ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ)
  let _ := isProbabilityMeasure_planarNetworkMeasure hp s₁
  let P₁ : Measure ℕ := poissonMeasure (diskMeanNNReal p.lam p.radius)
  let P₂ : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) :=
    Measure.infinitePi fun _ : ℕ ↦ uniformDiskMeasure s₁ p.radius
  let P₃ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let P₄ : Measure (Measure (EuclideanSpace ℝ (Fin 2))) :=
    ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ).poissonLaw
  have hm₁₂ : Measurable (fun ω : PlanarNetworkOmega ↦ (ω.1, ω.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hP₁₂ : (planarNetworkMeasure p s₁).map (fun ω ↦ (ω.1, ω.2.1)) = P₁.prod P₂ := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.map_apply hm₁₂ (hA.prod hB), Measure.prod_prod]
    have hpre : (fun ω : PlanarNetworkOmega ↦ (ω.1, ω.2.1)) ⁻¹' (A ×ˢ B) =
        A ×ˢ (B ×ˢ Set.univ) := by
      ext ω; simp
    rw [hpre, planarNetworkMeasure, Measure.prod_prod, Measure.prod_prod]
    simp [P₁, P₂]
  let sumDirac : ℕ × (ℕ → EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun nx ↦ ∑ i ∈ Finset.range nx.1, Measure.dirac (nx.2 i)
  have hsum_meas : Measurable sumDirac := measurable_sumDirac
  have hdisk_law : (planarNetworkMeasure p s₁).map planarNetworkDiskPP =
      finitePoissonLaw (diskMeanNNReal p.lam p.radius) (uniformDiskMeasure s₁ p.radius) := by
    have hcomp : planarNetworkDiskPP = sumDirac ∘ fun ω : PlanarNetworkOmega ↦ (ω.1, ω.2.1) := rfl
    rw [hcomp, ← Measure.map_map hsum_meas hm₁₂, hP₁₂, ← finitePoissonLaw_eq_map_prod_infinitePi]
  have hdisk_prm : IsPoissonRandomMeasure (planarNetworkMeasure p s₁) planarNetworkDiskPP
      ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)) := by
    rw [← diskMean_smul_uniformDiskMeasure hp.1.le hp.2.1 s₁]
    exact (isPoissonRandomMeasure_finitePoissonLaw (diskMeanNNReal p.lam p.radius)
      (uniformDiskMeasure s₁ p.radius)).of_identDistrib measurable_planarNetworkDiskPP
      ⟨aemeasurable_id, measurable_planarNetworkDiskPP.aemeasurable,
        by simpa using hdisk_law.symm⟩
  have hext_meas : Measurable planarNetworkExtPP :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hext_law : (planarNetworkMeasure p s₁).map planarNetworkExtPP = P₄ :=
    map_planarNetworkExtPP hp s₁
  have hext_prm := isPoissonRandomMeasure_planarNetworkExtPP hp s₁
  have hind : IndepFun planarNetworkDiskPP planarNetworkExtPP (planarNetworkMeasure p s₁) := by
    let hm_pair : Measurable (fun ω : PlanarNetworkOmega ↦ ((ω.1, ω.2.1), ω.2.2.2)) :=
      hm₁₂.prodMk hext_meas
    let _ : IsProbabilityMeasure P₁ := by dsimp [P₁]; infer_instance
    let _ : IsProbabilityMeasure P₂ := by dsimp [P₂]; infer_instance
    let _ : IsProbabilityMeasure P₃ := by dsimp [P₃]; infer_instance
    let _ : IsProbabilityMeasure P₄ := by
      dsimp [P₄]; exact isProbabilityMeasure_poissonLaw _
    have hmap_pair : (planarNetworkMeasure p s₁).map
        (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.2)) = (P₁.prod P₂).prod P₄ := by
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      rw [Measure.map_apply hm_pair (hA.prod hB), Measure.prod_prod, planarNetworkMeasure,
        Measure.prod_apply (hm_pair (hA.prod hB))]
      have hlint : (∫⁻ k : ℕ, (P₂.prod (P₃.prod P₄))
          (Prod.mk k ⁻¹'
            ((fun ω : PlanarNetworkOmega ↦ ((ω.1, ω.2.1), ω.2.2.2)) ⁻¹' (A ×ˢ B))) ∂P₁) =
          ∫⁻ k : ℕ, P₂ (Prod.mk k ⁻¹' A) * P₄ B ∂P₁ := by
        refine lintegral_congr fun k ↦ ?_
        have hpre_k : Prod.mk k ⁻¹'
            ((fun ω : PlanarNetworkOmega ↦ ((ω.1, ω.2.1), ω.2.2.2)) ⁻¹' (A ×ˢ B)) =
            (Prod.mk k ⁻¹' A) ×ˢ (Set.univ ×ˢ B) := by
          ext y; simp
        rw [hpre_k, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
      rw [hlint, lintegral_mul_const _ (measurable_measure_prodMk_left hA),
        ← Measure.prod_apply hA]
    have hcomp_prod :
        (fun ω : PlanarNetworkOmega ↦ (planarNetworkDiskPP ω, planarNetworkExtPP ω)) =
          Prod.map sumDirac id ∘ (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.2)) := rfl
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_planarNetworkDiskPP.aemeasurable
        hext_meas.aemeasurable,
      hdisk_law, hext_law, hcomp_prod,
      ← Measure.map_map (hsum_meas.prodMap measurable_id) hm_pair, hmap_pair,
      ← Measure.map_prod_map (P₁.prod P₂) P₄ hsum_meas measurable_id, Measure.map_id,
      ← finitePoissonLaw_eq_map_prod_infinitePi]
  have hsum := isPoissonRandomMeasure_add hdisk_prm hext_prm hind
  rwa [Measure.restrict_add_restrict_compl (measurableSet_diskSet s₁ p.radius)] at hsum

private lemma planarNetworkMeasure_map_tx {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    (planarNetworkMeasure p s₁).map (fun ω ↦ ω.2.1) =
      Measure.infinitePi fun _ : ℕ ↦ uniformDiskMeasure s₁ p.radius := by
  let _ := isProbabilityMeasure_planarDiskInf hp s₁
  let _ := isProbabilityMeasure_expInf
  let _ := isProbabilityMeasure_poissonLaw ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ)
  have hm : Measurable (fun ω : PlanarNetworkOmega ↦ ω.2.1) :=
    measurable_fst.comp measurable_snd
  ext S hS
  rw [Measure.map_apply hm hS]
  have hpre : (fun ω : PlanarNetworkOmega ↦ ω.2.1) ⁻¹' S =
      Set.univ ×ˢ (S ×ˢ (Set.univ ×ˢ Set.univ)) := by
    ext ω; simp
  rw [hpre, planarNetworkMeasure, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, measure_univ, one_mul, mul_one, mul_one]

private lemma planarNetworkMeasure_map_gains {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    (planarNetworkMeasure p s₁).map (fun ω ↦ ω.2.2.1) =
      Measure.infinitePi fun _ : ℕ ↦ expMeasure 1 := by
  let _ := isProbabilityMeasure_planarDiskInf hp s₁
  let _ := isProbabilityMeasure_expInf
  let _ := isProbabilityMeasure_poissonLaw ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ)
  have hm : Measurable (fun ω : PlanarNetworkOmega ↦ ω.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  ext S hS
  rw [Measure.map_apply hm hS]
  have hpre : (fun ω : PlanarNetworkOmega ↦ ω.2.2.1) ⁻¹' S =
      Set.univ ×ˢ (Set.univ ×ˢ (S ×ˢ Set.univ)) := by
    ext ω; simp
  rw [hpre, planarNetworkMeasure, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, measure_univ, one_mul, one_mul, mul_one]

private lemma ae_coords_planarNetworkMeasure {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂(planarNetworkMeasure p s₁),
      (∀ n : ℕ, 0 < dist s₁ (ω.2.1 n) ∧ dist s₁ (ω.2.1 n) ≤ p.radius) ∧
      (∀ n : ℕ, 0 < ω.2.2.1 n) := by
  let P := planarNetworkMeasure p s₁
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ p.radius) :=
    isProbabilityMeasure_uniformDiskMeasure s₁ hp.2.1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have htx : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < dist s₁ (ω.2.1 n) ∧ dist s₁ (ω.2.1 n) ≤ p.radius := by
    rw [ae_all_iff]
    intro n
    have hm1 : Measurable (fun ω : PlanarNetworkOmega ↦ ω.2.1) :=
      measurable_fst.comp measurable_snd
    have hm : Measurable (fun ω : PlanarNetworkOmega ↦ ω.2.1 n) :=
      (measurable_pi_apply n).comp hm1
    have hmap : P.map (fun ω : PlanarNetworkOmega ↦ ω.2.1 n) = uniformDiskMeasure s₁ p.radius := by
      have hcomp : (fun ω : PlanarNetworkOmega ↦ ω.2.1 n) =
          Function.eval n ∘ (fun ω : PlanarNetworkOmega ↦ ω.2.1) := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply n) hm1,
        planarNetworkMeasure_map_tx hp s₁, infinitePi_map_eval]
    exact MeasureTheory.ae_of_ae_map hm.aemeasurable
      (hmap ▸ ae_pos_and_le_uniformDiskMeasure hp.2.1 s₁)
  have hgain : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < ω.2.2.1 n := by
    rw [ae_all_iff]
    intro n
    have hm1 : Measurable (fun ω : PlanarNetworkOmega ↦ ω.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hm : Measurable (fun ω : PlanarNetworkOmega ↦ ω.2.2.1 n) :=
      (measurable_pi_apply n).comp hm1
    have hmap : P.map (fun ω : PlanarNetworkOmega ↦ ω.2.2.1 n) = expMeasure 1 := by
      have hcomp : (fun ω : PlanarNetworkOmega ↦ ω.2.2.1 n) =
          Function.eval n ∘ (fun ω : PlanarNetworkOmega ↦ ω.2.2.1) := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply n) hm1,
        planarNetworkMeasure_map_gains hp s₁, infinitePi_map_eval]
    exact MeasureTheory.ae_of_ae_map hm.aemeasurable (hmap ▸ ae_pos_expMeasure 1)
  filter_upwards [htx, hgain] with ω hx hg
  exact ⟨hx, hg⟩

/-- Almost surely under `planarNetworkMeasure p s₁`, the realized `planarNetworkState s₁ ω`
satisfies `InDisk p.radius`. -/
theorem ae_inDisk_planarNetworkState {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂(planarNetworkMeasure p s₁), (planarNetworkState s₁ ω).InDisk p.radius := by
  filter_upwards [ae_coords_planarNetworkMeasure hp s₁] with ω ⟨hx, hg⟩
  refine ⟨fun i ↦ ?_, fun i ↦ hg i.1⟩
  rw [txDist_def]
  exact hx i.1

private lemma measure_finset_sum_apply {X : Type*} [MeasurableSpace X] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Almost surely under `planarNetworkMeasure p s₁`, the disk count of the whole-$\mathbb{R}^2$
point process `planarNetworkPointProcess` equals `(planarNetworkState s₁ ω).count`. -/
theorem ae_diskCount_eq_planarNetworkState_count {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂(planarNetworkMeasure p s₁),
      diskCount planarNetworkPointProcess s₁ p.radius ω = (planarNetworkState s₁ ω).count := by
  let P := planarNetworkMeasure p s₁
  have hext_meas : Measurable planarNetworkExtPP :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hext_prm := isPoissonRandomMeasure_planarNetworkExtPP hp s₁
  have hΛ0 :
      ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ) (diskSet s₁ p.radius) = 0 := by
    rw [Measure.restrict_apply (measurableSet_diskSet s₁ p.radius), Set.inter_compl_self,
      measure_empty]
  have hlaw_ext_cnt := hext_prm.hasLaw (measurableSet_diskSet s₁ p.radius)
    (by rw [hΛ0]; exact ENNReal.zero_lt_top)
  have htoNN :
      (((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ) (diskSet s₁ p.radius)).toNNReal =
        0 := by
    simp [hΛ0]
  rw [htoNN, poissonMeasure_zero, Measure.map_dirac' Measurable.of_discrete] at hlaw_ext_cnt
  have hae_ext0 : ∀ᵐ ω ∂P, planarNetworkExtPP ω (diskSet s₁ p.radius) = 0 := by
    have hm_eval : Measurable (fun ω : PlanarNetworkOmega ↦
        planarNetworkExtPP ω (diskSet s₁ p.radius)) :=
      (Measure.measurable_coe (measurableSet_diskSet s₁ p.radius)).comp hext_meas
    rw [ae_iff]
    have hpre : {ω : PlanarNetworkOmega | ¬ planarNetworkExtPP ω (diskSet s₁ p.radius) = 0} =
        (fun ω ↦ planarNetworkExtPP ω (diskSet s₁ p.radius)) ⁻¹' ({(0 : ℝ≥0∞)}ᶜ) := rfl
    rw [hpre, ← Measure.map_apply hm_eval (measurableSet_singleton (0 : ℝ≥0∞)).compl,
      hlaw_ext_cnt.map_eq, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  filter_upwards [ae_coords_planarNetworkMeasure hp s₁, hae_ext0] with ω ⟨hx, _⟩ hext0
  rw [diskCount_def, planarNetworkPointProcess, add_apply, hext0, add_zero,
    planarNetworkDiskPP]
  have hsum_dirac :
      (∑ i ∈ Finset.range ω.1, Measure.dirac (ω.2.1 i)) (diskSet s₁ p.radius) = (ω.1 : ℝ≥0∞) := by
    rw [measure_finset_sum_apply]
    have hterm : ∀ i ∈ Finset.range ω.1,
        Measure.dirac (ω.2.1 i) (diskSet s₁ p.radius) = 1 := by
      intro i _
      rw [Measure.dirac_apply' _ (measurableSet_diskSet s₁ p.radius)]
      refine Set.indicator_of_mem ?_ _
      rw [diskSet_def, Metric.mem_closedBall, dist_comm]
      exact (hx i).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum_dirac]
  change ⌊((ω.1 : ℕ) : ℝ≥0∞).toNNReal⌋₊ = ω.1
  simp

/-- The realized disk count `(planarNetworkState s₁ ω).count` has law
`poissonMeasure (diskMeanNNReal p.lam p.radius)` under `planarNetworkMeasure p s₁`. -/
theorem hasLaw_count_planarNetworkState {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    HasLaw (fun ω ↦ (planarNetworkState s₁ ω).count)
      (poissonMeasure (diskMeanNNReal p.lam p.radius)) (planarNetworkMeasure p s₁) := by
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ p.radius) :=
    isProbabilityMeasure_uniformDiskMeasure s₁ hp.2.1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure
      ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ).poissonLaw :=
    isProbabilityMeasure_poissonLaw _
  have hm : Measurable (fun ω : PlanarNetworkOmega ↦ (planarNetworkState s₁ ω).count) :=
    measurable_fst
  refine ⟨hm.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  have hpre : (fun ω : PlanarNetworkOmega ↦ (planarNetworkState s₁ ω).count) ⁻¹' S =
      S ×ˢ Set.univ := by
    ext ω; simp [planarNetworkState]
  rw [hpre, planarNetworkMeasure, Measure.prod_prod, measure_univ, mul_one]

private lemma measurable_txVecOfCount_planar (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    Measurable (txVecOfCount s₁ (planarNetworkState s₁) k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have heq : (fun ω : PlanarNetworkOmega ↦ txVecOfCount s₁ (planarNetworkState s₁) k ω i) =
      fun ω ↦ if ω.1 = k then ω.2.1 i.1 else s₁ := by
    funext ω
    rw [txVecOfCount_apply]
    dsimp only [planarNetworkState]
    by_cases h : ω.1 = k <;> simp [h]
  rw [heq]
  exact Measurable.ite (measurable_fst (measurableSet_singleton k))
    ((measurable_pi_apply i.1).comp (measurable_fst.comp measurable_snd)) measurable_const

private lemma measurable_gainsVecOfCount_planar (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    Measurable (gainsVecOfCount (planarNetworkState s₁) k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have heq : (fun ω : PlanarNetworkOmega ↦ gainsVecOfCount (planarNetworkState s₁) k ω i) =
      fun ω ↦ if ω.1 = k then ω.2.2.1 i.1 else 1 := by
    funext ω
    rw [gainsVecOfCount_apply]
    dsimp only [planarNetworkState]
    by_cases h : ω.1 = k <;> simp [h]
  rw [heq]
  exact Measurable.ite (measurable_fst (measurableSet_singleton k))
    ((measurable_pi_apply i.1).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    measurable_const

/-- Conditional on `count = k` (`k ≥ 2`), the joint law of transmitter coordinates and fading
gains of `planarNetworkState s₁` equals
`(diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1)`. -/
theorem cond_map_planarNetworkState {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ((planarNetworkMeasure p s₁)[|{ω | (planarNetworkState s₁ ω).count = k}]).map
        (fun ω ↦ (txVecOfCount s₁ (planarNetworkState s₁) k ω,
          gainsVecOfCount (planarNetworkState s₁) k ω)) =
      (diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1) := by
  let P₁ : Measure ℕ := poissonMeasure (diskMeanNNReal p.lam p.radius)
  let P₂ : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) :=
    Measure.infinitePi fun _ : ℕ ↦ uniformDiskMeasure s₁ p.radius
  let P₃ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let P₄ : Measure (Measure (EuclideanSpace ℝ (Fin 2))) :=
    ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ).poissonLaw
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ p.radius) :=
    isProbabilityMeasure_uniformDiskMeasure s₁ hp.2.1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ := isProbabilityMeasure_planarDiskInf hp s₁
  let _ := isProbabilityMeasure_expInf
  let _ := isProbabilityMeasure_poissonLaw ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ)
  let _ := isProbabilityMeasure_planarNetworkMeasure hp s₁
  let Ck : Set PlanarNetworkOmega := {ω | (planarNetworkState s₁ ω).count = k}
  have hCk_meas : MeasurableSet Ck := measurable_fst (measurableSet_singleton k)
  have hCk_eq : Ck = {k} ×ˢ Set.univ := by
    ext ω; simp [Ck, planarNetworkState]
  have hP₁k_pos : 0 < P₁ {k} := by
    have hpmf : 0 < diskPoissonPMF p.lam p.radius k := by
      have hlam : 0 < p.lam := hp.1
      have hR : 0 < p.radius := hp.2.1
      rw [diskPoissonPMF_def]
      positivity
    rw [diskPoissonPMF_eq_poissonMeasure hp.1.le p.radius k, measureReal_def] at hpmf
    exact (ENNReal.toReal_pos_iff.mp hpmf).1
  have hP₁k_ne0 : P₁ {k} ≠ 0 := hP₁k_pos.ne'
  have hP₁k_neTop : P₁ {k} ≠ ∞ := measure_ne_top P₁ {k}
  have hP_Ck : planarNetworkMeasure p s₁ Ck = P₁ {k} := by
    rw [hCk_eq, planarNetworkMeasure, Measure.prod_prod, measure_univ, mul_one]
  let f : PlanarNetworkOmega →
      (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) :=
    fun ω ↦ (txVecOfCount s₁ (planarNetworkState s₁) k ω,
      gainsVecOfCount (planarNetworkState s₁) k ω)
  let g : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ×
      Measure (EuclideanSpace ℝ (Fin 2))) →
      (Fin k → EuclideanSpace ℝ (Fin 2)) × (Fin k → ℝ) :=
    fun y ↦ (fun i : Fin k ↦ y.1 i.1, fun i : Fin k ↦ y.2.1 i.1)
  have hf_meas : Measurable f :=
    (measurable_txVecOfCount_planar s₁ k).prodMk (measurable_gainsVecOfCount_planar s₁ k)
  have hg_meas : Measurable g :=
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply i.1).comp (measurable_fst.comp measurable_snd))
  have hf_eq_g : ∀ ω ∈ Ck, f ω = g ω.2 := by
    intro ω hω
    change ω.1 = k at hω
    have hcnt : (planarNetworkState s₁ ω).count = k := hω
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · dsimp only [f, g]
      rw [txVecOfCount_apply, dite_eq_left hcnt]
      rfl
    · dsimp only [f, g]
      rw [gainsVecOfCount_apply, dite_eq_left hcnt]
      rfl
  have hmap_Q : (P₂.prod (P₃.prod P₄)).map g =
      (diskSampleMeasure s₁ p.radius k).prod (Measure.pi fun _ : Fin k ↦ expMeasure 1) := by
    let pDisk : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      ⟨uniformDiskMeasure s₁ p.radius, isProbabilityMeasure_uniformDiskMeasure s₁ hp.2.1⟩
    let pExp : ProbabilityMeasure ℝ :=
      ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
    let pref₁ : (ℕ → EuclideanSpace ℝ (Fin 2)) → (Fin k → EuclideanSpace ℝ (Fin 2)) :=
      fun x i ↦ x i.1
    let pref₂ : (ℕ → ℝ) → (Fin k → ℝ) := fun x i ↦ x i.1
    have hpref₁_meas : Measurable pref₁ :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hpref₂_meas : Measurable pref₂ :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hmp₁ : P₂.map pref₁ = diskSampleMeasure s₁ p.radius k := by
      simpa [P₂, pDisk, diskSampleMeasure_def, pref₁] using
        TauCeti.MeasureTheory.map_prefixProj_infinitePi_const pDisk k
    have hmp₂ : P₃.map pref₂ = Measure.pi fun _ : Fin k ↦ expMeasure 1 := by
      simpa [P₃, pExp, pref₂] using
        TauCeti.MeasureTheory.map_prefixProj_infinitePi_const pExp k
    have hmp₂' : (P₃.prod P₄).map (pref₂ ∘ Prod.fst) =
        Measure.pi fun _ : Fin k ↦ expMeasure 1 := by
      rw [← Measure.map_map hpref₂_meas measurable_fst]
      have hfst : (P₃.prod P₄).map Prod.fst = P₃ := by
        ext S hS
        rw [Measure.map_apply measurable_fst hS]
        have hpre : (Prod.fst : (ℕ → ℝ) × Measure (EuclideanSpace ℝ (Fin 2)) → (ℕ → ℝ)) ⁻¹' S =
            S ×ˢ Set.univ := by
          ext y; simp
        rw [hpre, Measure.prod_prod, measure_univ, mul_one]
      rw [hfst, hmp₂]
    have hg_comp : g = Prod.map pref₁ (pref₂ ∘ Prod.fst) := rfl
    rw [hg_comp, ← Measure.map_prod_map P₂ (P₃.prod P₄) hpref₁_meas
        (hpref₂_meas.comp measurable_fst), hmp₁, hmp₂']
  rw [← hmap_Q]
  ext S hS
  rw [Measure.map_apply hf_meas hS, Measure.map_apply hg_meas hS,
    ProbabilityTheory.cond_apply hCk_meas, hP_Ck]
  have hinter : Ck ∩ f ⁻¹' S = {k} ×ˢ (g ⁻¹' S) := by
    ext ω
    constructor
    · rintro ⟨hωC, hωf⟩
      have hω1 : ω.1 = k := hωC
      refine ⟨hω1, ?_⟩
      change g ω.2 ∈ S
      rw [← hf_eq_g ω hωC]
      exact hωf
    · rintro ⟨hω1, hωg⟩
      have hωC : ω ∈ Ck := hω1
      refine ⟨hωC, ?_⟩
      change f ω ∈ S
      rw [hf_eq_g ω hωC]
      exact hωg
  rw [hinter, planarNetworkMeasure, Measure.prod_prod, ← mul_assoc,
    ENNReal.inv_mul_cancel hP₁k_ne0 hP₁k_neTop, one_mul]

/-- Exact equality between the `planarNetworkState` Theorem 1 lower-bound JSP and
`repairedJspLowerCaseB p`. -/
theorem jointSuccessProbLower_planarNetwork_eq {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    jointSuccessProbLower (planarNetworkMeasure p s₁) (planarNetworkState s₁) p =
      repairedJspLowerCaseB p := by
  let _ : IsProbabilityMeasure (planarNetworkMeasure p s₁) :=
    isProbabilityMeasure_planarNetworkMeasure hp s₁
  exact jointSuccessProbLower_eq_repairedJspLowerCaseB hp s₁
    (Filter.Eventually.of_forall fun _ ↦ rfl) measurable_fst
    (fun k _ ↦ measurable_txVecOfCount_planar s₁ k)
    (fun k _ ↦ measurable_gainsVecOfCount_planar s₁ k)
    (hasLaw_count_planarNetworkState hp s₁) (fun k _ ↦ cond_map_planarNetworkState hp s₁ k)

/-- Exact equality between the `planarNetworkState` Case C lower-bound JSP and
`repairedJspLowerCaseC p`. -/
theorem jointSuccessProbLowerCaseC_planarNetwork_eq {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    jointSuccessProbLowerCaseC (planarNetworkMeasure p s₁) (planarNetworkState s₁) p =
      repairedJspLowerCaseC p := by
  let _ : IsProbabilityMeasure (planarNetworkMeasure p s₁) :=
    isProbabilityMeasure_planarNetworkMeasure hp s₁
  exact jointSuccessProbLowerCaseC_eq_repairedJspLowerCaseC hp s₁
    (Filter.Eventually.of_forall fun _ ↦ rfl) measurable_fst
    (fun k _ ↦ measurable_txVecOfCount_planar s₁ k)
    (fun k _ ↦ measurable_gainsVecOfCount_planar s₁ k)
    (hasLaw_count_planarNetworkState hp s₁) (fun k _ ↦ cond_map_planarNetworkState hp s₁ k)

/-- Exact equality between the `planarNetworkState` Theorem 2 upper-bound JSP and
`repairedJspUpper p`. -/
theorem jointSuccessProbUpper_planarNetwork_eq {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    jointSuccessProbUpper (planarNetworkMeasure p s₁) (planarNetworkState s₁) p =
      repairedJspUpper p := by
  let _ : IsProbabilityMeasure (planarNetworkMeasure p s₁) :=
    isProbabilityMeasure_planarNetworkMeasure hp s₁
  exact jointSuccessProbUpper_eq_repairedJspUpper hp s₁
    (Filter.Eventually.of_forall fun _ ↦ rfl) measurable_fst
    (fun k _ ↦ measurable_txVecOfCount_planar s₁ k)
    (fun k _ ↦ measurable_gainsVecOfCount_planar s₁ k)
    (hasLaw_count_planarNetworkState hp s₁) (fun k _ ↦ cond_map_planarNetworkState hp s₁ k)

/-- Exact Poisson-mixture series for the actual Joint Success Probability `jointSuccessProb` under
`planarNetworkMeasure p s₁`. -/
theorem jointSuccessProb_planarNetwork_eq_tsum {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    jointSuccessProb (planarNetworkMeasure p s₁) (planarNetworkState s₁) p =
      ∑' k : ℕ, if hk : 2 ≤ k then
        diskPoissonPMF p.lam p.radius k *
          ∫ x, condFadingProbActual p s₁ k (by omega) x ∂diskSampleMeasure s₁ p.radius k
      else 0 := by
  let _ : IsProbabilityMeasure (planarNetworkMeasure p s₁) :=
    isProbabilityMeasure_planarNetworkMeasure hp s₁
  exact jointSuccessProb_eq_tsum_diskSampleMeasure hp s₁
    (Filter.Eventually.of_forall fun _ ↦ rfl) measurable_fst
    (fun k _ ↦ measurable_txVecOfCount_planar s₁ k)
    (fun k _ ↦ measurable_gainsVecOfCount_planar s₁ k)
    (hasLaw_count_planarNetworkState hp s₁) (fun k _ ↦ cond_map_planarNetworkState hp s₁ k)

/-! ### Almost-Everywhere Sandwich Inequalities and Non-Vacuity Witnesses -/

/-- Almost-everywhere version of `jointSuccessProb_sandwich`:
$\mu_{\phi,L} \le \mu_\phi \le \mu_{\phi,U}$ whenever `(state ω).InDisk p.radius` holds almost
surely under a finite measure `P`. -/
theorem jointSuccessProb_sandwich_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams} (hp : p.IsPositive)
    (hdisk : ∀ᵐ ω ∂P, (state ω).InDisk p.radius) :
    jointSuccessProbLower P state p ≤ jointSuccessProb P state p ∧
      jointSuccessProb P state p ≤ jointSuccessProbUpper P state p := by
  constructor
  · rw [jointSuccessProbLower_def, jointSuccessProb_def, Measure.real_def, Measure.real_def]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hdisk] with ω hω ⟨h2, hE, hS⟩
    exact ⟨h2, hE.trans_le (minHarvestedEnergy_le_linearHarvestedEnergy hp hω (by omega)),
      hS.trans_le (minSir_le_sir hp hω h2)⟩
  · rw [jointSuccessProb_def, jointSuccessProbUpper_def, Measure.real_def, Measure.real_def]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hdisk] with ω hω ⟨h2, hE, hS⟩
    exact ⟨h2, hE.trans_le (linearHarvestedEnergy_le_maxHarvestedEnergy hp hω (by omega)),
      hS.trans_le (sir_le_maxSir hp hω h2)⟩

/-- Almost-everywhere version of `jointSuccessProb_caseC_sandwich`:
$\mu_{\phi,L}^{\mathrm{Case\,B}} \le \mu_{\phi,L}^{\mathrm{Case\,C}} \le \mu_{\phi,U}$ whenever
`(state ω).InDisk p.radius` holds almost surely under a finite measure `P`. -/
theorem jointSuccessProb_caseC_sandwich_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams} (hp : p.IsPositive)
    (hdisk : ∀ᵐ ω ∂P, (state ω).InDisk p.radius) :
    jointSuccessProbLower P state p ≤ jointSuccessProbLowerCaseC P state p ∧
      jointSuccessProbLowerCaseC P state p ≤ jointSuccessProbUpper P state p := by
  constructor
  · rw [jointSuccessProbLower_def, jointSuccessProbLowerCaseC_def,
      Measure.real_def, Measure.real_def]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hdisk] with ω hω ⟨h2, hE, hS⟩
    exact ⟨h2,
      hE.trans_le ((minHarvestedEnergy_le_linearHarvestedEnergy hp hω (by omega)).trans
        (linearHarvestedEnergy_le_maxHarvestedEnergy hp hω (by omega))),
      hS⟩
  · rw [jointSuccessProbLowerCaseC_def, jointSuccessProbUpper_def,
      Measure.real_def, Measure.real_def]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hdisk] with ω hω ⟨h2, hE, hS⟩
    exact ⟨h2, hE,
      hS.trans_le ((minSir_le_sir hp hω h2).trans (sir_le_maxSir hp hω h2))⟩

/-- Almost-everywhere version of `jointSuccessProbNonlinear_le_jointSuccessProb`. -/
theorem jointSuccessProbNonlinear_le_jointSuccessProb_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams}
    (hp : p.IsPositive) (pSens pSat : ℝ)
    (hdisk : ∀ᵐ ω ∂P, (state ω).InDisk p.radius) :
    jointSuccessProbNonlinear P state p pSens pSat ≤ jointSuccessProb P state p := by
  rw [jointSuccessProbNonlinear_def, jointSuccessProb_def, Measure.real_def, Measure.real_def]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [hdisk] with ω hω ⟨h2, hE, hS⟩
  exact ⟨h2,
    hE.trans_le (nonlinearHarvestedEnergyThreshold_le_linearHarvestedEnergy hp pSens pSat hω
      (by omega)),
    hS⟩

/-- Exact planar-network sandwich theorem: on `PlanarNetworkOmega` with
`planarNetworkMeasure p s₁`, the true Joint Success Probability satisfies
`repairedJspLowerCaseB p ≤ jointSuccessProb ≤ repairedJspUpper p`. -/
theorem jointSuccessProb_planarNetwork_sandwich {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    repairedJspLowerCaseB p ≤
        jointSuccessProb (planarNetworkMeasure p s₁) (planarNetworkState s₁) p ∧
      jointSuccessProb (planarNetworkMeasure p s₁) (planarNetworkState s₁) p ≤
        repairedJspUpper p := by
  let _ : IsProbabilityMeasure (planarNetworkMeasure p s₁) :=
    isProbabilityMeasure_planarNetworkMeasure hp s₁
  have hs := jointSuccessProb_sandwich_ae hp (ae_inDisk_planarNetworkState hp s₁)
  rwa [jointSuccessProbLower_planarNetwork_eq hp s₁,
    jointSuccessProbUpper_planarNetwork_eq hp s₁] at hs

/-- Almost-everywhere version of `jointSuccessProb_withTxPower_mono`: increasing transmit power
$0 < P_{t,1} \le P_{t,2}$ increases `jointSuccessProb` whenever `(state ω).InDisk p.radius`
holds almost surely under a finite measure `P`. -/
theorem jointSuccessProb_withTxPower_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams} (hp : p.IsPositive)
    {Pt₁ Pt₂ : ℝ} (hPt₁ : 0 < Pt₁) (h12 : Pt₁ ≤ Pt₂)
    (hdisk : ∀ᵐ ω ∂P, (state ω).InDisk p.radius) :
    jointSuccessProb P state (p.withTxPower Pt₁) ≤
      jointSuccessProb P state (p.withTxPower Pt₂) := by
  have hPt₂ : 0 < Pt₂ := hPt₁.trans_le h12
  rw [jointSuccessProb_def, jointSuccessProb_def, Measure.real_def, Measure.real_def]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [hdisk] with ω hω ⟨h2, hE, hS⟩
  refine ⟨h2, ?_, ?_⟩
  · exact hE.trans_le (linearHarvestedEnergy_withTxPower_mono hp h12 (state ω) (by omega)
      (fun i ↦ (hω.2 i).le) (fun i ↦ (hω.1 i).1))
  · rwa [sirThreshold_withTxPower, sir_withTxPower_eq hp hPt₂,
      ← sirThreshold_withTxPower p Pt₁, ← sir_withTxPower_eq hp hPt₁]

/-- Section V transmit-power monotonicity on `planarNetworkMeasure`: increasing transmit power
$0 < P_{t,1} \le P_{t,2}$ increases the exact planar-network Joint Success Probability
`jointSuccessProb`. -/
theorem jointSuccessProb_planarNetwork_withTxPower_mono {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {Pt₁ Pt₂ : ℝ} (hPt₁ : 0 < Pt₁) (h12 : Pt₁ ≤ Pt₂) :
    jointSuccessProb (planarNetworkMeasure (p.withTxPower Pt₁) s₁) (planarNetworkState s₁)
        (p.withTxPower Pt₁) ≤
      jointSuccessProb (planarNetworkMeasure (p.withTxPower Pt₂) s₁) (planarNetworkState s₁)
        (p.withTxPower Pt₂) := by
  let _ : IsProbabilityMeasure (planarNetworkMeasure p s₁) :=
    isProbabilityMeasure_planarNetworkMeasure hp s₁
  change jointSuccessProb (planarNetworkMeasure p s₁) (planarNetworkState s₁)
      (p.withTxPower Pt₁) ≤
    jointSuccessProb (planarNetworkMeasure p s₁) (planarNetworkState s₁)
      (p.withTxPower Pt₂)
  exact jointSuccessProb_withTxPower_mono_ae hp hPt₁ h12 (ae_inDisk_planarNetworkState hp s₁)

private lemma condFadingProbLower_one_pos {p : NetworkParams} (hp : p.IsPositive)
    {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) :
    0 < condFadingProbLower p 1 d₁ dK := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure ((1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by exact_mod_cast one_pos) one_pos
  have hβ : 0 < sirThreshold p := sirThreshold_pos hp
  rcases hp with ⟨_, _, _, hPt, hη, _, hτ, hξ, _, _, _, hEth⟩
  let c : ℝ := p.efficiency * p.slotFraction * p.slotDuration * p.txPower
  have hc : 0 < c := by dsimp [c]; positivity
  have hd₁_neg : 0 < d₁ ^ (-p.pathLoss) := Real.rpow_pos_of_pos hd₁ _
  have hdK_neg : 0 < dK ^ (-p.pathLoss) := Real.rpow_pos_of_pos hdK _
  let M : ℝ := max (2 * sirThreshold p) (p.energyThreshold / (c * d₁ ^ (-p.pathLoss)))
  have hM_nonneg : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  let Box : Set (ℝ × ℝ) := Set.Ioi M ×ˢ Set.Ioc 1 2
  have hsub : Box ⊆ {q : ℝ × ℝ |
      p.energyThreshold < minHarvestedEnergyRadial p d₁ dK q.1 q.2 ∧
      sirThreshold p < minSirRadial q.1 q.2} := by
    rintro ⟨g₁, z⟩ ⟨hg₁, hz1, hz2⟩
    have hM1 : 2 * sirThreshold p < g₁ := (le_max_left _ _).trans_lt hg₁
    have hM2 : p.energyThreshold / (c * d₁ ^ (-p.pathLoss)) < g₁ :=
      (le_max_right _ _).trans_lt hg₁
    have hz_pos : 0 < z := by linarith
    constructor
    · rw [minHarvestedEnergyRadial_def]
      change p.energyThreshold < c * (g₁ * d₁ ^ (-p.pathLoss) + dK ^ (-p.pathLoss) * z)
      have hE1 : p.energyThreshold < c * (g₁ * d₁ ^ (-p.pathLoss)) := by
        have hlt := (div_lt_iff₀ (mul_pos hc hd₁_neg)).mp hM2
        linarith
      have hE2 : 0 ≤ c * (dK ^ (-p.pathLoss) * z) := by positivity
      linarith
    · rw [minSirRadial_def, lt_div_iff₀ hz_pos]
      have : sirThreshold p * z ≤ sirThreshold p * 2 :=
        mul_le_mul_of_nonneg_left hz2 hβ.le
      linarith
  have hpos_box : 0 < ((expMeasure 1).prod (expMeasure 1)).real Box := by
    dsimp [Box]
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, TauCeti.Probability.measureReal_Ioi_expMeasure one_pos M,
      ite_eq_left hM_nonneg]
    have hIoc : (expMeasure 1).real (Set.Ioc 1 2) = Real.exp (-1) - Real.exp (-2) := by
      have hdiff : Set.Ioc (1 : ℝ) 2 = Set.Ioi 1 \ Set.Ioi 2 := by
        ext x; simp
      have hsub_set : Set.Ioi (2 : ℝ) ⊆ Set.Ioi 1 := fun x hx ↦
        lt_trans (by norm_num) hx
      rw [hdiff, measureReal_sdiff hsub_set measurableSet_Ioi,
        TauCeti.Probability.measureReal_Ioi_expMeasure one_pos 1, ite_eq_left (by norm_num),
        TauCeti.Probability.measureReal_Ioi_expMeasure one_pos 2, ite_eq_left (by norm_num)]
      norm_num
    rw [hIoc]
    have hlt_exp : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hlt_exp)
  have hgam : gammaMeasure ((1 : ℕ) : ℝ) 1 = expMeasure 1 := by
    simp [expMeasure]
  rw [condFadingProbLower_def, hgam]
  exact hpos_box.trans_le (measureReal_mono hsub)

/-- Non-vacuity of Theorem 1: `0 < repairedJspLowerCaseB p` for every `NetworkParams` satisfying
`p.IsPositive`. -/
theorem repairedJspLowerCaseB_pos {p : NetworkParams} (hp : p.IsPositive) :
    0 < repairedJspLowerCaseB p := by
  have hlam : 0 < p.lam := hp.1
  have hR : 0 < p.radius := hp.2.1
  let μ := diskSampleMeasure (0 : EuclideanSpace ℝ (Fin 2)) p.radius 2
  let _ : IsProbabilityMeasure (uniformDiskMeasure (0 : EuclideanSpace ℝ (Fin 2)) p.radius) :=
    isProbabilityMeasure_uniformDiskMeasure 0 hR
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_diskSampleMeasure hR 0 2
  let term : ℕ → ℝ := fun k ↦
    if 2 ≤ k then
      diskPoissonPMF p.lam p.radius k *
        ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
          (r1Integral p (k - 1) r₁ rK + r2Integral p (k - 1) r₁ rK) *
            jointOrderStatCondPDF p.radius k r₁ rK
    else 0
  have hnonneg : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by
    dsimp [term]
    split_ifs with hk
    · exact mul_nonneg (diskPoissonPMF_nonneg hp.1.le p.radius k)
        (givenCount_jsp_bounds_and_ordering hp hk).1
    · exact le_rfl
  have hle_sum : term 2 ≤ repairedJspLowerCaseB p := by
    rw [repairedJspLowerCaseB_def]
    exact (summable_repairedJspLowerCaseB_term hp).le_tsum 2 (fun k _ ↦ hnonneg k)
  have hterm2_pos : 0 < term 2 := by
    have h2 : 2 ≤ (2 : ℕ) := le_rfl
    have h2pos : 0 < (2 : ℕ) := by omega
    dsimp [term]
    rw [← integral_diskSampleMeasure_condFadingProbLower hp h2 0]
    have hpmf_pos : 0 < diskPoissonPMF p.lam p.radius 2 := by
      rw [diskPoissonPMF_def]
      positivity
    let φ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ := fun z ↦
      condFadingProbLower p 1 (nearestOfVec 0 h2pos z) (farthestOfVec 0 h2pos z)
    let φ₀ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ :=
      Function.uncurry (condFadingProbLower p 1) ∘
        fun z ↦ (nearestOfVec 0 h2pos z, farthestOfVec 0 h2pos z)
    have hφ₀_meas : Measurable φ₀ :=
      (measurable_uncurry_condFadingProbLower p (by norm_num : 1 ≤ 1)).comp
        ((measurable_nearestOfVec 0 h2pos).prodMk (measurable_farthestOfVec 0 h2pos))
    have hφ_eq : φ₀ = φ := funext fun _ ↦ rfl
    have hφ_meas : Measurable φ := hφ_eq ▸ hφ₀_meas
    have hφ_int : Integrable φ μ :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ by
          have hb := condFadingProb_bounds p (by norm_num : 1 ≤ 1)
            (nearestOfVec 0 h2pos z) (farthestOfVec 0 h2pos z)
          rw [Real.norm_of_nonneg hb.1]
          exact hb.2.1)
    have hφ_nonneg : 0 ≤ᵐ[μ] φ :=
      Filter.Eventually.of_forall fun z ↦ (condFadingProb_bounds p (by norm_num : 1 ≤ 1) _ _).1
    have hφ_ae_pos : ∀ᵐ z ∂μ, 0 < φ z := by
      have hae_coord : ∀ᵐ z ∂μ, ∀ i : Fin 2, 0 < dist (0 : EuclideanSpace ℝ (Fin 2)) (z i) := by
        rw [ae_all_iff]
        intro i
        have hm : Measurable (fun z : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ z i) :=
          measurable_pi_apply i
        have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ uniformDiskMeasure 0 p.radius) i
        exact MeasureTheory.ae_of_ae_map hm.aemeasurable
          (hmp.map_eq ▸ (ae_pos_and_le_uniformDiskMeasure hR 0).mono fun _ h ↦ h.1)
      have hae_pos : ∀ᵐ z ∂μ, 0 < nearestOfVec 0 h2pos z := by
        filter_upwards [hae_coord] with z hz
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun j : Fin 2 ↦ dist (0 : EuclideanSpace ℝ (Fin 2)) (z j))
        rw [nearestOfVec_eq_inf', hi₀]
        exact hz i₀
      filter_upwards [hae_pos] with z hz
      exact condFadingProbLower_one_pos hp hz
        (hz.trans_le (nearestOfVec_le_farthestOfVec 0 h2pos z))
    have hsupp_pos : 0 < μ (Function.support φ) := by
      have hcompl0 : μ (Function.support φ)ᶜ = 0 := by
        have hsub : (Function.support φ)ᶜ ⊆ {z | ¬ 0 < φ z} := by
          intro z hz
          simp only [Set.mem_compl_iff, Function.mem_support, not_not, Set.mem_ofPred_eq] at hz ⊢
          linarith
        exact measure_mono_null hsub (ae_iff.mp hφ_ae_pos)
      have hcomp := measure_compl (hφ_meas (measurableSet_singleton 0)).compl
        (measure_ne_top μ _)
      have hset : (φ ⁻¹' {0})ᶜ = Function.support φ := by
        ext z
        simp [Function.mem_support]
      rw [hset, hcompl0, measure_univ] at hcomp
      exact zero_lt_one.trans_le (tsub_eq_zero_iff_le.mp hcomp.symm)
    have hint_pos : 0 < ∫ z, φ z ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae hφ_nonneg hφ_int).mpr hsupp_pos
    exact mul_pos hpmf_pos hint_pos
  exact hterm2_pos.trans_le hle_sum

/-- Standing-hypothesis non-vacuity witness: on `defaultNetworkParams` and
`planarNetworkMeasure`, the Theorem 1 lower bound `jointSuccessProbLower` is strictly positive. -/
theorem jointSuccessProbLower_defaultNetworkParams_pos (s₁ : EuclideanSpace ℝ (Fin 2)) :
    0 < jointSuccessProbLower (planarNetworkMeasure defaultNetworkParams s₁)
      (planarNetworkState s₁) defaultNetworkParams := by
  rw [jointSuccessProbLower_planarNetwork_eq defaultNetworkParams_isPositive s₁]
  exact repairedJspLowerCaseB_pos defaultNetworkParams_isPositive

/-- Standing-hypothesis non-vacuity witness: on `defaultNetworkParams` and
`planarNetworkMeasure`, the exact Joint Success Probability `jointSuccessProb` is strictly
positive. -/
theorem jointSuccessProb_defaultNetworkParams_pos (s₁ : EuclideanSpace ℝ (Fin 2)) :
    0 < jointSuccessProb (planarNetworkMeasure defaultNetworkParams s₁)
      (planarNetworkState s₁) defaultNetworkParams :=
  (jointSuccessProbLower_defaultNetworkParams_pos s₁).trans_le
    (by
      have h := jointSuccessProb_planarNetwork_sandwich defaultNetworkParams_isPositive s₁
      rw [← jointSuccessProbLower_planarNetwork_eq defaultNetworkParams_isPositive s₁] at h
      exact h.1)

private lemma ae_planarNetworkExtPP_diskSet_eq_zero {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂(planarNetworkMeasure p s₁),
      planarNetworkExtPP ω (diskSet s₁ p.radius) = 0 := by
  let P := planarNetworkMeasure p s₁
  have hext_meas : Measurable planarNetworkExtPP :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hext_prm := isPoissonRandomMeasure_planarNetworkExtPP hp s₁
  have hΛ0 :
      ((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ) (diskSet s₁ p.radius) = 0 := by
    rw [Measure.restrict_apply (measurableSet_diskSet s₁ p.radius), Set.inter_compl_self,
      measure_empty]
  have hlaw_ext_cnt := hext_prm.hasLaw (measurableSet_diskSet s₁ p.radius)
    (by rw [hΛ0]; exact ENNReal.zero_lt_top)
  have htoNN :
      (((planarIntensity p.lam).restrict (diskSet s₁ p.radius)ᶜ) (diskSet s₁ p.radius)).toNNReal =
        0 := by
    simp [hΛ0]
  rw [htoNN, poissonMeasure_zero, Measure.map_dirac' Measurable.of_discrete] at hlaw_ext_cnt
  have hm_eval : Measurable (fun ω : PlanarNetworkOmega ↦
      planarNetworkExtPP ω (diskSet s₁ p.radius)) :=
    (Measure.measurable_coe (measurableSet_diskSet s₁ p.radius)).comp hext_meas
  rw [ae_iff]
  have hpre : {ω : PlanarNetworkOmega | ¬ planarNetworkExtPP ω (diskSet s₁ p.radius) = 0} =
      (fun ω ↦ planarNetworkExtPP ω (diskSet s₁ p.radius)) ⁻¹' ({(0 : ℝ≥0∞)}ᶜ) := rfl
  rw [hpre, ← Measure.map_apply hm_eval (measurableSet_singleton (0 : ℝ≥0∞)).compl,
    hlaw_ext_cnt.map_eq, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
  simp

/-- End-to-end Lemma 1 farthest-distance conditional CDF on `planarNetworkMeasure`:
given at least two transmitters in $\mathcal{B}(s_1, R)$, the conditional probability that
`farthestDist (planarNetworkState s₁ ω) ≤ r` equals `farthestDistCondCDF p.lam p.radius r` for
all $0 \le r \le R$. -/
theorem cond_farthestDist_le_planarNetwork_eq {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ p.radius) :
    ((planarNetworkMeasure p s₁)[|{ω | 2 ≤ (planarNetworkState s₁ ω).count}]).real
        {ω | ∃ h : 0 < (planarNetworkState s₁ ω).count,
          farthestDist (planarNetworkState s₁ ω) h ≤ r} =
      farthestDistCondCDF p.lam p.radius r := by
  let P := planarNetworkMeasure p s₁
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_planarNetworkMeasure hp s₁
  let C : Set PlanarNetworkOmega := {ω | 2 ≤ (planarNetworkState s₁ ω).count}
  let E : Set PlanarNetworkOmega :=
    {ω | ∃ h : 0 < (planarNetworkState s₁ ω).count,
      farthestDist (planarNetworkState s₁ ω) h ≤ r}
  have hC_meas : MeasurableSet C :=
    measurable_fst (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | 2 ≤ k})
  have hC_ae : C =ᵐ[P] {ω | 2 ≤ diskCount planarNetworkPointProcess s₁ p.radius ω} := by
    filter_upwards [ae_diskCount_eq_planarNetworkState_count hp s₁] with ω hω
    change 2 ≤ (planarNetworkState s₁ ω).count ↔
      2 ≤ diskCount planarNetworkPointProcess s₁ p.radius ω
    rw [hω]
  have hCE_ae : (C ∩ E) =ᵐ[P]
      {ω | 2 ≤ diskCount planarNetworkPointProcess s₁ p.radius ω ∧
        planarNetworkPointProcess ω (annulusSet s₁ r p.radius) = 0} := by
    filter_upwards [ae_diskCount_eq_planarNetworkState_count hp s₁,
      ae_coords_planarNetworkMeasure hp s₁, ae_planarNetworkExtPP_diskSet_eq_zero hp s₁]
      with ω hcnt ⟨hx, _⟩ hext0
    have hext_ann : planarNetworkExtPP ω (annulusSet s₁ r p.radius) = 0 := by
      have hsub : annulusSet s₁ r p.radius ⊆ diskSet s₁ p.radius := by
        rw [annulusSet_def, diskSet_def]
        exact Set.sdiff_subset
      exact measure_mono_null hsub hext0
    have hpp_ann : planarNetworkPointProcess ω (annulusSet s₁ r p.radius) =
        ∑ i ∈ Finset.range ω.1, Measure.dirac (ω.2.1 i) (annulusSet s₁ r p.radius) := by
      rw [planarNetworkPointProcess, add_apply, hext_ann, add_zero, planarNetworkDiskPP,
        measure_finset_sum_apply]
    have hzero_iff : planarNetworkPointProcess ω (annulusSet s₁ r p.radius) = 0 ↔
        ∀ i ∈ Finset.range ω.1, dist s₁ (ω.2.1 i) ≤ r := by
      rw [hpp_ann, Finset.sum_eq_zero_iff]
      refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · have hdir := h i hi
        rw [Measure.dirac_apply' _ (measurableSet_annulusSet s₁ r p.radius)] at hdir
        by_contra hgt
        push Not at hgt
        have hmem : ω.2.1 i ∈ annulusSet s₁ r p.radius := by
          rw [annulusSet_def, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_closedBall,
            dist_comm (ω.2.1 i) s₁]
          exact ⟨(hx i).2, not_le.mpr hgt⟩
        rw [Set.indicator_of_mem hmem] at hdir
        exact one_ne_zero hdir
      · rw [Measure.dirac_apply' _ (measurableSet_annulusSet s₁ r p.radius)]
        refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
        rw [annulusSet_def, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_closedBall,
          dist_comm (ω.2.1 i) s₁] at hmem
        exact hmem.2 (h i hi)
    change (2 ≤ (planarNetworkState s₁ ω).count ∧
        ∃ h : 0 < (planarNetworkState s₁ ω).count, farthestDist (planarNetworkState s₁ ω) h ≤ r) ↔
      (2 ≤ diskCount planarNetworkPointProcess s₁ p.radius ω ∧
        planarNetworkPointProcess ω (annulusSet s₁ r p.radius) = 0)
    rw [hcnt, hzero_iff]
    refine and_congr_right fun h2 ↦ ⟨?_, ?_⟩
    · rintro ⟨hpos, hfar⟩
      intro i hi
      have hi' : i < (planarNetworkState s₁ ω).count := Finset.mem_range.mp hi
      have hle := txDist_le_farthestDist (planarNetworkState s₁ ω) hpos ⟨i, hi'⟩
      rw [txDist_def] at hle
      exact hle.trans hfar
    · intro hforall
      have hpos : 0 < (planarNetworkState s₁ ω).count := by omega
      refine ⟨hpos, ?_⟩
      rw [farthestDist_def, Finset.sup'_le_iff]
      intro i _
      rw [txDist_def]
      exact hforall i.1 (Finset.mem_range.mpr i.isLt)
  rw [measureReal_def, ProbabilityTheory.cond_apply hC_meas, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    measureReal_congr hC_ae, measureReal_congr hCE_ae, inv_mul_eq_div,
    farthestDistCondCDF_eq_div hp.1.le hr hrR s₁
      (isPoissonRandomMeasure_planarNetworkPointProcess hp s₁)]

/-- End-to-end Lemma 1 nearest-distance conditional survival/CDF identity on
`planarNetworkMeasure`: given at least two transmitters in $\mathcal{B}(s_1, R)$,
`1 - P(d_1 > r | K ≥ 2) = nearestDistCondCDF p.lam p.radius r` for all $0 \le r \le R$. -/
theorem cond_nearestDist_gt_planarNetwork_eq {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ p.radius) :
    1 - ((planarNetworkMeasure p s₁)[|{ω | 2 ≤ (planarNetworkState s₁ ω).count}]).real
        {ω | ∃ h : 0 < (planarNetworkState s₁ ω).count,
          r < nearestDist (planarNetworkState s₁ ω) h} =
      nearestDistCondCDF p.lam p.radius r := by
  let P := planarNetworkMeasure p s₁
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_planarNetworkMeasure hp s₁
  let C : Set PlanarNetworkOmega := {ω | 2 ≤ (planarNetworkState s₁ ω).count}
  let E : Set PlanarNetworkOmega :=
    {ω | ∃ h : 0 < (planarNetworkState s₁ ω).count,
      r < nearestDist (planarNetworkState s₁ ω) h}
  have hC_meas : MeasurableSet C :=
    measurable_fst (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | 2 ≤ k})
  have hC_ae : C =ᵐ[P] {ω | 2 ≤ diskCount planarNetworkPointProcess s₁ p.radius ω} := by
    filter_upwards [ae_diskCount_eq_planarNetworkState_count hp s₁] with ω hω
    change 2 ≤ (planarNetworkState s₁ ω).count ↔
      2 ≤ diskCount planarNetworkPointProcess s₁ p.radius ω
    rw [hω]
  have hCE_ae : (C ∩ E) =ᵐ[P]
      {ω | 2 ≤ diskCount planarNetworkPointProcess s₁ p.radius ω ∧
        planarNetworkPointProcess ω (diskSet s₁ r) = 0} := by
    filter_upwards [ae_diskCount_eq_planarNetworkState_count hp s₁,
      ae_coords_planarNetworkMeasure hp s₁, ae_planarNetworkExtPP_diskSet_eq_zero hp s₁]
      with ω hcnt ⟨hx, _⟩ hext0
    have hext_disk : planarNetworkExtPP ω (diskSet s₁ r) = 0 := by
      have hsub : diskSet s₁ r ⊆ diskSet s₁ p.radius := by
        rw [diskSet_def, diskSet_def]
        exact Metric.closedBall_subset_closedBall hrR
      exact measure_mono_null hsub hext0
    have hpp_disk : planarNetworkPointProcess ω (diskSet s₁ r) =
        ∑ i ∈ Finset.range ω.1, Measure.dirac (ω.2.1 i) (diskSet s₁ r) := by
      rw [planarNetworkPointProcess, add_apply, hext_disk, add_zero, planarNetworkDiskPP,
        measure_finset_sum_apply]
    have hzero_iff : planarNetworkPointProcess ω (diskSet s₁ r) = 0 ↔
        ∀ i ∈ Finset.range ω.1, r < dist s₁ (ω.2.1 i) := by
      rw [hpp_disk, Finset.sum_eq_zero_iff]
      refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · have hdir := h i hi
        rw [Measure.dirac_apply' _ (measurableSet_diskSet s₁ r)] at hdir
        by_contra hle
        push Not at hle
        have hmem : ω.2.1 i ∈ diskSet s₁ r := by
          rw [diskSet_def, Metric.mem_closedBall, dist_comm]
          exact hle
        rw [Set.indicator_of_mem hmem] at hdir
        exact one_ne_zero hdir
      · rw [Measure.dirac_apply' _ (measurableSet_diskSet s₁ r)]
        refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
        rw [diskSet_def, Metric.mem_closedBall, dist_comm] at hmem
        exact not_lt_of_ge hmem (h i hi)
    change (2 ≤ (planarNetworkState s₁ ω).count ∧
        ∃ h : 0 < (planarNetworkState s₁ ω).count, r < nearestDist (planarNetworkState s₁ ω) h) ↔
      (2 ≤ diskCount planarNetworkPointProcess s₁ p.radius ω ∧
        planarNetworkPointProcess ω (diskSet s₁ r) = 0)
    rw [hcnt, hzero_iff]
    refine and_congr_right fun h2 ↦ ⟨?_, ?_⟩
    · rintro ⟨hpos, hnear⟩
      intro i hi
      have hi' : i < (planarNetworkState s₁ ω).count := Finset.mem_range.mp hi
      exact hnear.trans_le (nearestDist_le_txDist (planarNetworkState s₁ ω) hpos ⟨i, hi'⟩)
    · intro hforall
      have hpos : 0 < (planarNetworkState s₁ ω).count := by omega
      refine ⟨hpos, ?_⟩
      rw [nearestDist_def, txDist_def]
      exact hforall _ (Finset.mem_range.mpr (nearestIdx (planarNetworkState s₁ ω) hpos).isLt)
  rw [measureReal_def, ProbabilityTheory.cond_apply hC_meas, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    measureReal_congr hC_ae, measureReal_congr hCE_ae, inv_mul_eq_div,
    nearestDistCondCDF_eq_one_sub_div hp.1.le hr hrR s₁
      (isPoissonRandomMeasure_planarNetworkPointProcess hp s₁)]

end Papers.arxiv_2501_10743
