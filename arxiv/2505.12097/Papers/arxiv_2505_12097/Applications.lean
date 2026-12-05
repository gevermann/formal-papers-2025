module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Baptista, Panagiota Birmpa, Markos
   A. Katsoulakis, Luc Rey-Bellet, Benjamin J. Zhang, "Proximal optimal transport divergences",
   arXiv:2505.12097, https://arxiv.org/abs/2505.12097. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Defs
public import Papers.arxiv_2505_12097.Defs

import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.ParallelComp
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.OptimalTransport.Cost.Product

/-!
# Proximal Optimal Transport Divergences: Structural Applications

This module formalizes Section 3.3 and Appendix D of *Proximal optimal transport divergences*
(`arXiv:2505.12097`), establishing three structural properties of the proximal optimal transport
KL divergence under standard Lean axioms:

1. **Invariance under measurable and metric isomorphisms** (Theorem 3.5): pushforward invariance
   of `proxKLDiv` under arbitrary measurable equivalences (`proxKLDiv_map_measurableEquiv`) and of
   `proxWassersteinKLDiv` under metric isometry equivalences
   (`proxWassersteinKLDiv_map_isometryEquiv`).
2. **Data processing inequality** (Theorem 3.6): for any Markov kernel `K : Kernel X X'`, pushing
   forward both arguments by `K` is bounded above by the proximal KL divergence with the
   kernel-averaged cost `kernelCost K c` (`proxKLDiv_comp_le`).
3. **Additivity for product measures** (Theorem 3.7): exact additivity of `proxKLDiv` for
   separable costs (`proxKLDiv_prod_prod`), its specialization to `PiLp p` products
   (`proxWassersteinKLDiv_prod_piLp`), finite products (`proxWassersteinKLDiv_pi_piLp`), and
   `EuclideanSpace ℝ (Fin d)` (`proxWassersteinKLDiv_two_pi_euclideanSpace`).

## Source correspondence

- `journal.tex` (`arXiv:2505.12097`), Section 3.3 & Appendix D:
  - Theorem 3.5 (`\label{thm:isomorphism.invariance}`): `proxKLDiv_map_measurableEquiv`,
    `proxWassersteinKLDiv_map_isometryEquiv`.
  - Theorem 3.6 (`\label{thm:dpi}`, `\label{eq:Kc}`): `kernelCost`, `proxKLDiv_comp_le`.
  - Theorem 3.7 (`\label{thm:additivity}`): `proxKLDiv_prod_prod`,
    `proxWassersteinKLDiv_prod_piLp`, `proxWassersteinKLDiv_pi_piLp`,
    `proxWassersteinKLDiv_two_pi_euclideanSpace`.
-/

public section

open scoped ENNReal NNReal ProbabilityTheory
open MeasureTheory InformationTheory ProbabilityTheory

namespace Papers.arxiv_2505_12097

section Helpers

private theorem proxKLDiv_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} {P : Measure X} {Q : Measure Y} (R : ProbabilityMeasure Y) :
    proxKLDiv c ε P Q ≤
      TauCeti.transportCost c P (R : Measure Y) + (ε : ℝ≥0∞) * klDiv (R : Measure Y) Q := by
  rw [proxKLDiv_def, proxCostOTDiv_def]
  exact proxOTDiv_le R

private theorem le_proxKLDiv_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} {P : Measure X} {Q : Measure Y} {a : ℝ≥0∞} :
    a ≤ proxKLDiv c ε P Q ↔
      ∀ R : ProbabilityMeasure Y,
        a ≤ TauCeti.transportCost c P (R : Measure Y) + (ε : ℝ≥0∞) * klDiv (R : Measure Y) Q := by
  rw [proxKLDiv_def, proxCostOTDiv_def]
  exact le_proxOTDiv_iff

private theorem proxWassersteinKLDiv_le {X : Type*} [MeasurableSpace X] [EDist X]
    {p : ℝ≥0∞} {ε : ℝ≥0} {P Q : Measure X} (R : ProbabilityMeasure X) :
    proxWassersteinKLDiv p ε P Q ≤
      TauCeti.wassersteinEDist p P (R : Measure X) ^ p.toReal +
        (ε : ℝ≥0∞) * klDiv (R : Measure X) Q := by
  rw [proxWassersteinKLDiv_def, proxWassersteinDiv_def]
  exact proxOTDiv_le R

private theorem le_proxWassersteinKLDiv_iff {X : Type*} [MeasurableSpace X] [EDist X]
    {p : ℝ≥0∞} {ε : ℝ≥0} {P Q : Measure X} {a : ℝ≥0∞} :
    a ≤ proxWassersteinKLDiv p ε P Q ↔
      ∀ R : ProbabilityMeasure X,
        a ≤ TauCeti.wassersteinEDist p P (R : Measure X) ^ p.toReal +
          (ε : ℝ≥0∞) * klDiv (R : Measure X) Q := by
  rw [proxWassersteinKLDiv_def, proxWassersteinDiv_def]
  exact le_proxOTDiv_iff

private theorem isProb_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance

end Helpers

section IsomorphismInvariance

private theorem klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h1 : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have h2 : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  have : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  calc klDiv μ ν
      = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [h1, h2]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

/-- **Measurable-isomorphism invariance of `proxKLDiv`**: pushing forward `P` and `Q` by measurable
equivalences `e : X ≃ᵐ X'` and `f : Y ≃ᵐ Y'` pulls the ground cost `c` back along `(e, f)`. -/
theorem proxKLDiv_map_measurableEquiv
    {X X' Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace Y] [MeasurableSpace Y']
    (e : X ≃ᵐ X') (f : Y ≃ᵐ Y') (c : X' × Y' → ℝ≥0∞) (ε : ℝ≥0)
    (P : Measure X) (Q : Measure Y) [IsFiniteMeasure Q] :
    proxKLDiv c ε (P.map e) (Q.map f) =
      proxKLDiv (fun z ↦ c (e z.1, f z.2)) ε P Q := by
  refine le_antisymm ?_ ?_
  · rw [le_proxKLDiv_iff]
    intro R
    let R' : ProbabilityMeasure Y' :=
      ⟨(R : Measure Y).map f, isProb_map (R : Measure Y) f.measurable.aemeasurable⟩
    calc proxKLDiv c ε (P.map e) (Q.map f)
        ≤ TauCeti.transportCost c (P.map e) (R' : Measure Y') +
            (ε : ℝ≥0∞) * klDiv (R' : Measure Y') (Q.map f) := proxKLDiv_le R'
      _ = TauCeti.transportCost (fun z ↦ c (e z.1, f z.2)) P (R : Measure Y) +
            (ε : ℝ≥0∞) * klDiv (R : Measure Y) Q := by
          change TauCeti.transportCost c (P.map e) ((R : Measure Y).map f) +
              (ε : ℝ≥0∞) * klDiv ((R : Measure Y).map f) (Q.map f) = _
          rw [← TauCeti.transportCost_comp_prodMap e f P (R : Measure Y),
            klDiv_map_measurableEquiv f (R : Measure Y) Q]
  · rw [le_proxKLDiv_iff]
    intro R'
    let R : ProbabilityMeasure Y :=
      ⟨(R' : Measure Y').map f.symm,
        isProb_map (R' : Measure Y') f.symm.measurable.aemeasurable⟩
    have hRf : (R : Measure Y).map f = (R' : Measure Y') := by
      change ((R' : Measure Y').map f.symm).map f = (R' : Measure Y')
      rw [Measure.map_map f.measurable f.symm.measurable]
      simp
    calc proxKLDiv (fun z ↦ c (e z.1, f z.2)) ε P Q
        ≤ TauCeti.transportCost (fun z ↦ c (e z.1, f z.2)) P (R : Measure Y) +
            (ε : ℝ≥0∞) * klDiv (R : Measure Y) Q := proxKLDiv_le R
      _ = TauCeti.transportCost c (P.map e) (R' : Measure Y') +
            (ε : ℝ≥0∞) * klDiv (R' : Measure Y') (Q.map f) := by
          rw [TauCeti.transportCost_comp_prodMap e f P (R : Measure Y),
            ← klDiv_map_measurableEquiv f (R : Measure Y) Q, hRf]

private theorem wassersteinEDist_map_isometryEquiv_le
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (T : X ≃ᵢ Y) (p : ℝ≥0∞) (μ ν : Measure X) :
    TauCeti.wassersteinEDist p (μ.map T) (ν.map T) ≤ TauCeti.wassersteinEDist p μ ν := by
  let e : X ≃ᵐ Y := T.toHomeomorph.toMeasurableEquiv
  have he : (e : X → Y) = (T : X → Y) := rfl
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
  have hπ' : TauCeti.IsCoupling (π.map (Prod.map e e)) (μ.map T) (ν.map T) := by
    simpa only [he] using hπ.map e.measurable e.measurable
  refine (TauCeti.wassersteinEDist_le hπ' p).trans ?_
  have hemb : MeasurableEmbedding (Prod.map (e : X → Y) (e : X → Y)) :=
    (e.prodCongr e).measurableEmbedding
  rw [hemb.eLpNorm_map_measure]
  have hcomp : (fun z : Y × Y ↦ edist z.1 z.2) ∘ Prod.map (e : X → Y) (e : X → Y) =
      fun z : X × X ↦ edist z.1 z.2 := by
    ext z
    exact T.edist_eq z.1 z.2
  rw [hcomp]

private theorem wassersteinEDist_map_isometryEquiv
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (T : X ≃ᵢ Y) (p : ℝ≥0∞) (μ ν : Measure X) :
    TauCeti.wassersteinEDist p (μ.map T) (ν.map T) = TauCeti.wassersteinEDist p μ ν := by
  refine le_antisymm (wassersteinEDist_map_isometryEquiv_le T p μ ν) ?_
  let e : X ≃ᵐ Y := T.toHomeomorph.toMeasurableEquiv
  have hμ : (μ.map T).map T.symm = μ := by
    change (μ.map e).map e.symm = μ
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have hν : (ν.map T).map T.symm = ν := by
    change (ν.map e).map e.symm = ν
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  calc TauCeti.wassersteinEDist p μ ν
      = TauCeti.wassersteinEDist p ((μ.map T).map T.symm) ((ν.map T).map T.symm) := by
          rw [hμ, hν]
    _ ≤ TauCeti.wassersteinEDist p (μ.map T) (ν.map T) :=
          wassersteinEDist_map_isometryEquiv_le T.symm p (μ.map T) (ν.map T)

/-- **Invariance under metric isomorphisms**: pushing forward both measures by an isometry
equivalence `T : X ≃ᵢ Y` preserves `proxWassersteinKLDiv p ε`. -/
theorem proxWassersteinKLDiv_map_isometryEquiv
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (T : X ≃ᵢ Y) (p : ℝ≥0∞) (ε : ℝ≥0) (P Q : Measure X) [IsFiniteMeasure Q] :
    proxWassersteinKLDiv p ε (P.map T) (Q.map T) = proxWassersteinKLDiv p ε P Q := by
  let e : X ≃ᵐ Y := T.toHomeomorph.toMeasurableEquiv
  have he : (e : X → Y) = (T : X → Y) := rfl
  refine le_antisymm ?_ ?_
  · rw [le_proxWassersteinKLDiv_iff]
    intro R
    let R' : ProbabilityMeasure Y :=
      ⟨(R : Measure X).map e, isProb_map (R : Measure X) e.measurable.aemeasurable⟩
    calc proxWassersteinKLDiv p ε (P.map T) (Q.map T)
        ≤ TauCeti.wassersteinEDist p (P.map T) (R' : Measure Y) ^ p.toReal +
            (ε : ℝ≥0∞) * klDiv (R' : Measure Y) (Q.map T) := proxWassersteinKLDiv_le R'
      _ = TauCeti.wassersteinEDist p P (R : Measure X) ^ p.toReal +
            (ε : ℝ≥0∞) * klDiv (R : Measure X) Q := by
          change TauCeti.wassersteinEDist p (P.map T) ((R : Measure X).map T) ^ p.toReal +
              (ε : ℝ≥0∞) * klDiv ((R : Measure X).map e) (Q.map e) = _
          rw [wassersteinEDist_map_isometryEquiv T p P (R : Measure X),
            klDiv_map_measurableEquiv e (R : Measure X) Q]
  · rw [le_proxWassersteinKLDiv_iff]
    intro R'
    let R : ProbabilityMeasure X :=
      ⟨(R' : Measure Y).map e.symm,
        isProb_map (R' : Measure Y) e.symm.measurable.aemeasurable⟩
    have hRe : (R : Measure X).map e = (R' : Measure Y) := by
      change ((R' : Measure Y).map e.symm).map e = (R' : Measure Y)
      rw [Measure.map_map e.measurable e.symm.measurable]
      simp
    calc proxWassersteinKLDiv p ε P Q
        ≤ TauCeti.wassersteinEDist p P (R : Measure X) ^ p.toReal +
            (ε : ℝ≥0∞) * klDiv (R : Measure X) Q := proxWassersteinKLDiv_le R
      _ = TauCeti.wassersteinEDist p (P.map T) (R' : Measure Y) ^ p.toReal +
            (ε : ℝ≥0∞) * klDiv (R' : Measure Y) (Q.map T) := by
          rw [← wassersteinEDist_map_isometryEquiv T p P (R : Measure X),
            ← klDiv_map_measurableEquiv e (R : Measure X) Q, he]
          rw [he] at hRe
          rw [hRe]

end IsomorphismInvariance

section DataProcessingInequality

/-- The kernel-averaged ground cost `(K c)(x, y) = ∫∫ c(x', y') K(x, dx') K(y, dy')` associated
with a Markov kernel `K : Kernel X X'` and a ground cost `c : X' × X' → ℝ≥0∞`. -/
noncomputable def kernelCost {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (K : Kernel X X') (c : X' × X' → ℝ≥0∞) (z : X × X) : ℝ≥0∞ :=
  ∫⁻ x', ∫⁻ y', c (x', y') ∂(K z.2) ∂(K z.1)

theorem kernelCost_def {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (K : Kernel X X') (c : X' × X' → ℝ≥0∞) (z : X × X) :
    kernelCost K c z = ∫⁻ x', ∫⁻ y', c (x', y') ∂(K z.2) ∂(K z.1) := by
  rfl

private theorem fst_parallelComp_comp {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (K : Kernel X X') [IsMarkovKernel K] (π : Measure (X × X)) :
    ((K ∥ₖ K) ∘ₘ π).fst = K ∘ₘ π.fst := by
  ext s hs
  change ((K ∥ₖ K) ∘ₘ π).map Prod.fst s = (K ∘ₘ (π.map Prod.fst)) s
  rw [Measure.map_apply measurable_fst hs,
    Measure.bind_apply (measurable_fst hs) (K ∥ₖ K).measurable.aemeasurable,
    Measure.bind_apply hs K.measurable.aemeasurable,
    lintegral_map (K.measurable_coe hs) measurable_fst]
  refine lintegral_congr fun z ↦ ?_
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set X') := by
    ext ⟨a, b⟩
    simp
  rw [hpre, Kernel.parallelComp_apply_prod, measure_univ, mul_one]

private theorem snd_parallelComp_comp {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (K : Kernel X X') [IsMarkovKernel K] (π : Measure (X × X)) :
    ((K ∥ₖ K) ∘ₘ π).snd = K ∘ₘ π.snd := by
  ext s hs
  change ((K ∥ₖ K) ∘ₘ π).map Prod.snd s = (K ∘ₘ (π.map Prod.snd)) s
  rw [Measure.map_apply measurable_snd hs,
    Measure.bind_apply (measurable_snd hs) (K ∥ₖ K).measurable.aemeasurable,
    Measure.bind_apply hs K.measurable.aemeasurable,
    lintegral_map (K.measurable_coe hs) measurable_snd]
  refine lintegral_congr fun z ↦ ?_
  have hpre : Prod.snd ⁻¹' s = (Set.univ : Set X') ×ˢ s := by
    ext ⟨a, b⟩
    simp
  rw [hpre, Kernel.parallelComp_apply_prod, measure_univ, one_mul]

/-- Data processing inequality for the Kantorovich optimal transport cost under a Markov kernel. -/
theorem transportCost_comp_le {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (K : Kernel X X') [IsMarkovKernel K] {c : X' × X' → ℝ≥0∞} (hc : Measurable c)
    (P R : Measure X) :
    TauCeti.transportCost c (K ∘ₘ P) (K ∘ₘ R) ≤ TauCeti.transportCost (kernelCost K c) P R := by
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  have hπ' : TauCeti.IsCoupling ((K ∥ₖ K) ∘ₘ π) (K ∘ₘ P) (K ∘ₘ R) := by
    refine ⟨?_, ?_⟩
    · rw [fst_parallelComp_comp K π, hπ.fst_eq]
    · rw [snd_parallelComp_comp K π, hπ.snd_eq]
  refine (TauCeti.transportCost_le_lintegral hπ' c).trans ?_
  have hbind : ∫⁻ w, c w ∂((K ∥ₖ K) ∘ₘ π) = ∫⁻ z, ∫⁻ w, c w ∂((K ∥ₖ K) z) ∂π :=
    Measure.lintegral_bind (K ∥ₖ K).measurable.aemeasurable hc.aemeasurable
  rw [hbind]
  refine le_of_eq (lintegral_congr fun z ↦ ?_)
  rw [Kernel.lintegral_parallelComp z hc, kernelCost_def]

/-- **Data processing inequality**: for any Markov kernel `K : Kernel X X'` (in particular, any
Feller kernel mapping `C_b(X')` into `C_b(X)`) and any measurable ground cost `c : X' × X' → ℝ≥0∞`,
pushing forward `P` and `Q` by `K` is bounded above by the proximal KL divergence with the
kernel-averaged cost `kernelCost K c`. -/
theorem proxKLDiv_comp_le {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (K : Kernel X X') [IsMarkovKernel K] {c : X' × X' → ℝ≥0∞} (hc : Measurable c)
    (ε : ℝ≥0) (P Q : Measure X) [IsFiniteMeasure Q] :
    proxKLDiv c ε (K ∘ₘ P) (K ∘ₘ Q) ≤ proxKLDiv (kernelCost K c) ε P Q := by
  rw [le_proxKLDiv_iff]
  intro R
  let R' : ProbabilityMeasure X' := ⟨K ∘ₘ (R : Measure X), inferInstance⟩
  calc proxKLDiv c ε (K ∘ₘ P) (K ∘ₘ Q)
      ≤ TauCeti.transportCost c (K ∘ₘ P) (R' : Measure X') +
          (ε : ℝ≥0∞) * klDiv (R' : Measure X') (K ∘ₘ Q) := proxKLDiv_le R'
    _ ≤ TauCeti.transportCost (kernelCost K c) P (R : Measure X) +
          (ε : ℝ≥0∞) * klDiv (R : Measure X) Q := by
        gcongr
        · exact transportCost_comp_le K hc P (R : Measure X)
        · exact klDiv_comp_right_le (R : Measure X) Q K

end DataProcessingInequality

section Additivity

private theorem transportCost_add_ge_sum
    {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    (P₁ : Measure X₁) (P₂ : Measure X₂) (R : Measure (Y₁ × Y₂))
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    TauCeti.transportCost c₁ P₁ R.fst + TauCeti.transportCost c₂ P₂ R.snd ≤
      TauCeti.transportCost
        (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ c₁ (z.1.1, z.2.1) + c₂ (z.1.2, z.2.2))
        (P₁.prod P₂) R := by
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  have hπ₁ : TauCeti.IsCoupling (π.map (Prod.map Prod.fst Prod.fst)) P₁ R.fst := by
    have h := hπ.map measurable_fst measurable_fst
    change TauCeti.IsCoupling _ (P₁.prod P₂).fst R.fst at h
    rwa [Measure.fst_prod] at h
  have hπ₂ : TauCeti.IsCoupling (π.map (Prod.map Prod.snd Prod.snd)) P₂ R.snd := by
    have h := hπ.map measurable_snd measurable_snd
    change TauCeti.IsCoupling _ (P₁.prod P₂).snd R.snd at h
    rwa [Measure.snd_prod] at h
  have hm₁ : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ c₁ (z.1.1, z.2.1)) :=
    hc₁.comp (measurable_fst.prodMap measurable_fst)
  have hadd : ∫⁻ z : (X₁ × X₂) × (Y₁ × Y₂), (c₁ (z.1.1, z.2.1) + c₂ (z.1.2, z.2.2)) ∂π =
      (∫⁻ w, c₁ w ∂(π.map (Prod.map Prod.fst Prod.fst))) +
        ∫⁻ w, c₂ w ∂(π.map (Prod.map Prod.snd Prod.snd)) := by
    rw [lintegral_add_left hm₁,
      lintegral_map hc₁ (measurable_fst.prodMap measurable_fst),
      lintegral_map hc₂ (measurable_snd.prodMap measurable_snd)]
    rfl
  rw [hadd]
  exact add_le_add (TauCeti.transportCost_le_lintegral hπ₁ c₁)
    (TauCeti.transportCost_le_lintegral hπ₂ c₂)

/-- **General additivity of `proxKLDiv` for product measures and separable costs**: for measurable
costs `c₁`, `c₂` and probability measures `P₁, P₂, Q₁, Q₂`, the proximal KL divergence of the
product measures with cost `c₁ ⊕ c₂` splits as the sum of the marginal proximal KL divergences. -/
theorem proxKLDiv_prod_prod
    {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    (ε : ℝ≥0)
    (P₁ : Measure X₁) (P₂ : Measure X₂) (Q₁ : Measure Y₁) (Q₂ : Measure Y₂)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    proxKLDiv (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ c₁ (z.1.1, z.2.1) + c₂ (z.1.2, z.2.2)) ε
        (P₁.prod P₂) (Q₁.prod Q₂) =
      proxKLDiv c₁ ε P₁ Q₁ + proxKLDiv c₂ ε P₂ Q₂ := by
  refine le_antisymm ?_ ?_
  · have : Nonempty (ProbabilityMeasure Y₁) := ⟨⟨Q₁, inferInstance⟩⟩
    have : Nonempty (ProbabilityMeasure Y₂) := ⟨⟨Q₂, inferInstance⟩⟩
    rw [proxKLDiv_def c₁, proxCostOTDiv_def, proxOTDiv_def,
      proxKLDiv_def c₂, proxCostOTDiv_def, proxOTDiv_def,
      ENNReal.iInf_add]
    refine le_iInf fun R₁ ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun R₂ ↦ ?_
    let R : ProbabilityMeasure (Y₁ × Y₂) :=
      ⟨(R₁ : Measure Y₁).prod (R₂ : Measure Y₂), inferInstance⟩
    calc proxKLDiv (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ c₁ (z.1.1, z.2.1) + c₂ (z.1.2, z.2.2)) ε
            (P₁.prod P₂) (Q₁.prod Q₂)
        ≤ TauCeti.transportCost
            (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ c₁ (z.1.1, z.2.1) + c₂ (z.1.2, z.2.2))
            (P₁.prod P₂) (R : Measure (Y₁ × Y₂)) +
            (ε : ℝ≥0∞) * klDiv (R : Measure (Y₁ × Y₂)) (Q₁.prod Q₂) := proxKLDiv_le R
      _ = (TauCeti.transportCost c₁ P₁ (R₁ : Measure Y₁) +
            TauCeti.transportCost c₂ P₂ (R₂ : Measure Y₂)) +
            (ε : ℝ≥0∞) * (klDiv (R₁ : Measure Y₁) Q₁ + klDiv (R₂ : Measure Y₂) Q₂) := by
          change TauCeti.transportCost _ (P₁.prod P₂) ((R₁ : Measure Y₁).prod (R₂ : Measure Y₂)) +
              (ε : ℝ≥0∞) * klDiv ((R₁ : Measure Y₁).prod (R₂ : Measure Y₂)) (Q₁.prod Q₂) = _
          rw [TauCeti.transportCost_prod_add hc₁ hc₂, TauCeti.klDiv_prod_prod]
      _ = (TauCeti.transportCost c₁ P₁ (R₁ : Measure Y₁) +
            (ε : ℝ≥0∞) * klDiv (R₁ : Measure Y₁) Q₁) +
          (TauCeti.transportCost c₂ P₂ (R₂ : Measure Y₂) +
            (ε : ℝ≥0∞) * klDiv (R₂ : Measure Y₂) Q₂) := by
          ring
  · rw [le_proxKLDiv_iff]
    intro R
    let R₁ : ProbabilityMeasure Y₁ := ⟨(R : Measure (Y₁ × Y₂)).fst, inferInstance⟩
    let R₂ : ProbabilityMeasure Y₂ := ⟨(R : Measure (Y₁ × Y₂)).snd, inferInstance⟩
    have hkl : klDiv (R₁ : Measure Y₁) Q₁ + klDiv (R₂ : Measure Y₂) Q₂ ≤
        klDiv (R : Measure (Y₁ × Y₂)) (Q₁.prod Q₂) := by
      rw [klDiv_prod_eq_mutualInfo_add (R : Measure (Y₁ × Y₂)) Q₁ Q₂, add_assoc]
      exact le_add_self
    calc proxKLDiv c₁ ε P₁ Q₁ + proxKLDiv c₂ ε P₂ Q₂
        ≤ (TauCeti.transportCost c₁ P₁ (R₁ : Measure Y₁) +
            (ε : ℝ≥0∞) * klDiv (R₁ : Measure Y₁) Q₁) +
          (TauCeti.transportCost c₂ P₂ (R₂ : Measure Y₂) +
            (ε : ℝ≥0∞) * klDiv (R₂ : Measure Y₂) Q₂) :=
          add_le_add (proxKLDiv_le R₁) (proxKLDiv_le R₂)
      _ = (TauCeti.transportCost c₁ P₁ (R₁ : Measure Y₁) +
            TauCeti.transportCost c₂ P₂ (R₂ : Measure Y₂)) +
          (ε : ℝ≥0∞) * (klDiv (R₁ : Measure Y₁) Q₁ + klDiv (R₂ : Measure Y₂) Q₂) := by
          ring
      _ ≤ TauCeti.transportCost
            (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ c₁ (z.1.1, z.2.1) + c₂ (z.1.2, z.2.2))
            (P₁.prod P₂) (R : Measure (Y₁ × Y₂)) +
          (ε : ℝ≥0∞) * klDiv (R : Measure (Y₁ × Y₂)) (Q₁.prod Q₂) := by
          gcongr
          exact transportCost_add_ge_sum hc₁ hc₂ P₁ P₂ (R : Measure (Y₁ × Y₂))

private theorem measurable_edist_piLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (n : ℕ) :
    Measurable (fun z : PiLp p (fun _ : Fin n ↦ ℝ) × PiLp p (fun _ : Fin n ↦ ℝ) ↦
      edist z.1 z.2) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have heq : (fun z : PiLp p (fun _ : Fin n ↦ ℝ) × PiLp p (fun _ : Fin n ↦ ℝ) ↦
      edist z.1 z.2) =
      fun z ↦ (∑ i : Fin n, edist (z.1 i) (z.2 i) ^ p.toReal) ^ (1 / p.toReal) := by
    ext z
    exact PiLp.edist_eq_sum hpos z.1 z.2
  rw [heq]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).pow_const _
  have hcoord₁ : Continuous (fun z : PiLp p (fun _ : Fin n ↦ ℝ) × PiLp p (fun _ : Fin n ↦ ℝ) ↦
      z.1 i) := (PiLp.continuous_apply p (fun _ : Fin n ↦ ℝ) i).comp continuous_fst
  have hcoord₂ : Continuous (fun z : PiLp p (fun _ : Fin n ↦ ℝ) × PiLp p (fun _ : Fin n ↦ ℝ) ↦
      z.2 i) := (PiLp.continuous_apply p (fun _ : Fin n ↦ ℝ) i).comp continuous_snd
  exact (continuous_edist.comp (hcoord₁.prodMk hcoord₂)).measurable.pow_const _

private theorem edist_rpow_piLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {n : ℕ}
    (x y : PiLp p (fun _ : Fin n ↦ ℝ)) :
    edist x y ^ p.toReal = ∑ i : Fin n, edist (x i) (y i) ^ p.toReal := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [PiLp.edist_eq_sum hpos x y, ← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne',
    ENNReal.rpow_one]

/-- Canonical measurable equivalence identifying `PiLp p (Fin n₁ → ℝ) × PiLp p (Fin n₂ → ℝ)` with
`PiLp p (Fin (n₁ + n₂) → ℝ)` via `finSumFinEquiv`. -/
def piLpProdMeasurableEquiv (p : ℝ≥0∞) (n₁ n₂ : ℕ) :
    PiLp p (fun _ : Fin n₁ ↦ ℝ) × PiLp p (fun _ : Fin n₂ ↦ ℝ) ≃ᵐ
      PiLp p (fun _ : Fin (n₁ + n₂) ↦ ℝ) where
  toEquiv :=
    ((WithLp.equiv p (Fin n₁ → ℝ)).prodCongr (WithLp.equiv p (Fin n₂ → ℝ))).trans
      ((Equiv.sumArrowEquivProdArrow (Fin n₁) (Fin n₂) ℝ).symm.trans
        ((Equiv.piCongrLeft (fun _ : Fin (n₁ + n₂) ↦ ℝ) finSumFinEquiv).trans
          (WithLp.equiv p (Fin (n₁ + n₂) → ℝ)).symm))
  measurable_toFun := by
    refine (WithLp.measurable_toLp p _).comp (Measurable.of_eval fun i ↦ ?_)
    rcases hi : finSumFinEquiv.symm i with j | k
    · convert (PiLp.continuous_apply p (fun _ : Fin n₁ ↦ ℝ) j).measurable.comp measurable_fst
        using 1
      ext ⟨x₁, x₂⟩
      simp [Equiv.piCongrLeft_apply_eq_cast, hi]
    · convert (PiLp.continuous_apply p (fun _ : Fin n₂ ↦ ℝ) k).measurable.comp measurable_snd
        using 1
      ext ⟨x₁, x₂⟩
      simp [Equiv.piCongrLeft_apply_eq_cast, hi]
  measurable_invFun := by
    refine Measurable.prodMk ?_ ?_
    · refine (WithLp.measurable_toLp p _).comp (Measurable.of_eval fun j ↦ ?_)
      convert (PiLp.continuous_apply p (fun _ : Fin (n₁ + n₂) ↦ ℝ)
        (Fin.castAdd n₂ j)).measurable using 1
      ext x
      simp [finSumFinEquiv_apply_left]
    · refine (WithLp.measurable_toLp p _).comp (Measurable.of_eval fun k ↦ ?_)
      convert (PiLp.continuous_apply p (fun _ : Fin (n₁ + n₂) ↦ ℝ)
        (Fin.natAdd n₁ k)).measurable using 1
      ext x
      simp [finSumFinEquiv_apply_right]

@[simp]
theorem piLpProdMeasurableEquiv_apply_castAdd (p : ℝ≥0∞) {n₁ n₂ : ℕ}
    (x₁ : PiLp p (fun _ : Fin n₁ ↦ ℝ)) (x₂ : PiLp p (fun _ : Fin n₂ ↦ ℝ)) (i : Fin n₁) :
    piLpProdMeasurableEquiv p n₁ n₂ (x₁, x₂) (Fin.castAdd n₂ i) = x₁ i := by
  change ((Equiv.piCongrLeft (fun _ : Fin (n₁ + n₂) ↦ ℝ) finSumFinEquiv)
    ((Equiv.sumArrowEquivProdArrow (Fin n₁) (Fin n₂) ℝ).symm
      (WithLp.ofLp x₁, WithLp.ofLp x₂))) (Fin.castAdd n₂ i) = x₁ i
  simp [Equiv.piCongrLeft_apply_eq_cast, finSumFinEquiv_symm_apply_castAdd]

@[simp]
theorem piLpProdMeasurableEquiv_apply_natAdd (p : ℝ≥0∞) {n₁ n₂ : ℕ}
    (x₁ : PiLp p (fun _ : Fin n₁ ↦ ℝ)) (x₂ : PiLp p (fun _ : Fin n₂ ↦ ℝ)) (j : Fin n₂) :
    piLpProdMeasurableEquiv p n₁ n₂ (x₁, x₂) (Fin.natAdd n₁ j) = x₂ j := by
  change ((Equiv.piCongrLeft (fun _ : Fin (n₁ + n₂) ↦ ℝ) finSumFinEquiv)
    ((Equiv.sumArrowEquivProdArrow (Fin n₁) (Fin n₂) ℝ).symm
      (WithLp.ofLp x₁, WithLp.ofLp x₂))) (Fin.natAdd n₁ j) = x₂ j
  simp [Equiv.piCongrLeft_apply_eq_cast, finSumFinEquiv_symm_apply_natAdd]

/-- **Additivity for product measures on `PiLp p`**: for `0 < p < ∞`, the proximal
`p`-Wasserstein KL divergence is additive under products of probability measures on
`ℝ^{n₁} × ℝ^{n₂} ≅ ℝ^{n₁ + n₂}` equipped with the `ℓ^p` metric. -/
theorem proxWassersteinKLDiv_prod_piLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {n₁ n₂ : ℕ} (ε : ℝ≥0)
    (P₁ Q₁ : Measure (PiLp p (fun _ : Fin n₁ ↦ ℝ)))
    (P₂ Q₂ : Measure (PiLp p (fun _ : Fin n₂ ↦ ℝ)))
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂] :
    proxWassersteinKLDiv p ε
        ((P₁.prod P₂).map (piLpProdMeasurableEquiv p n₁ n₂))
        ((Q₁.prod Q₂).map (piLpProdMeasurableEquiv p n₁ n₂)) =
      proxWassersteinKLDiv p ε P₁ Q₁ + proxWassersteinKLDiv p ε P₂ Q₂ := by
  let e := piLpProdMeasurableEquiv p n₁ n₂
  have hd₁ := measurable_edist_piLp hp0 hp n₁
  have hd₂ := measurable_edist_piLp hp0 hp n₂
  have hd := measurable_edist_piLp hp0 hp (n₁ + n₂)
  rw [proxWassersteinKLDiv_eq_proxKLDiv hd hp0 hp,
    proxKLDiv_map_measurableEquiv e e,
    proxWassersteinKLDiv_eq_proxKLDiv hd₁ hp0 hp,
    proxWassersteinKLDiv_eq_proxKLDiv hd₂ hp0 hp]
  have hcost : (fun z : (PiLp p (fun _ : Fin n₁ ↦ ℝ) × PiLp p (fun _ : Fin n₂ ↦ ℝ)) ×
        (PiLp p (fun _ : Fin n₁ ↦ ℝ) × PiLp p (fun _ : Fin n₂ ↦ ℝ)) ↦
        edist (e z.1) (e z.2) ^ p.toReal) =
      fun z ↦ edist z.1.1 z.2.1 ^ p.toReal + edist z.1.2 z.2.2 ^ p.toReal := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    rw [edist_rpow_piLp hp0 hp, Fin.sum_univ_add, edist_rpow_piLp hp0 hp,
      edist_rpow_piLp hp0 hp]
    simp [e]
  rw [hcost]
  exact proxKLDiv_prod_prod (hd₁.pow_const _) (hd₂.pow_const _) ε P₁ P₂ Q₁ Q₂

/-- **Finite-product additivity on `PiLp p`**: for `0 < p < ∞` and any finite family `P, Q` of
probability measures on `ℝ`, the proximal `p`-Wasserstein KL divergence of the product measures on
`PiLp p (Fin d → ℝ)` equals the sum of the one-dimensional divergences. -/
theorem proxWassersteinKLDiv_pi_piLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (d : ℕ) (ε : ℝ≥0) (P Q : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    proxWassersteinKLDiv p ε
        ((Measure.pi P).map (WithLp.toLp p : (Fin d → ℝ) → PiLp p (fun _ : Fin d ↦ ℝ)))
        ((Measure.pi Q).map (WithLp.toLp p : (Fin d → ℝ) → PiLp p (fun _ : Fin d ↦ ℝ))) =
      ∑ i : Fin d, proxWassersteinKLDiv p ε (P i) (Q i) := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hPeqQ :
        (Measure.pi P).map (WithLp.toLp p : (Fin 0 → ℝ) → PiLp p (fun _ : Fin 0 ↦ ℝ)) =
        (Measure.pi Q).map (WithLp.toLp p : (Fin 0 → ℝ) → PiLp p (fun _ : Fin 0 ↦ ℝ)) := by
      have hPQ : Measure.pi P = Measure.pi Q := by
        have hP' : ∀ x : Fin 0 → ℝ, x = Fin.elim0 := fun x ↦ funext fun i ↦ i.elim0
        ext s _
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
        · simp
        · have hs : s = Set.univ := by
            ext y
            simp only [Set.mem_univ, iff_true]
            rwa [hP' y, ← hP' x]
          rw [hs, measure_univ, measure_univ]
      rw [hPQ]
    rw [hPeqQ]
    let μ : Measure (PiLp p (fun _ : Fin 0 ↦ ℝ)) :=
      (Measure.pi Q).map (WithLp.toLp p : (Fin 0 → ℝ) → PiLp p (fun _ : Fin 0 ↦ ℝ))
    have hμ : IsProbabilityMeasure μ :=
      isProb_map (Measure.pi Q) (WithLp.measurable_toLp p (Fin 0 → ℝ)).aemeasurable
    have hd0 := measurable_edist_piLp hp0 hp 0
    rw [proxWassersteinKLDiv_eq_proxKLDiv hd0 hp0 hp]
    refine le_antisymm ?_ zero_le
    let μPM : ProbabilityMeasure (PiLp p (fun _ : Fin 0 ↦ ℝ)) := ⟨μ, hμ⟩
    have hcost0 : (fun z : PiLp p (fun _ : Fin 0 ↦ ℝ) × PiLp p (fun _ : Fin 0 ↦ ℝ) ↦
        edist z.1 z.2 ^ p.toReal) = fun _ ↦ 0 := by
      ext z
      rw [edist_rpow_piLp hp0 hp]
      simp
    calc proxKLDiv (fun z ↦ edist z.1 z.2 ^ p.toReal) ε μ μ
        ≤ TauCeti.transportCost (fun z ↦ edist z.1 z.2 ^ p.toReal) μ (μPM : Measure _) +
            (ε : ℝ≥0∞) * klDiv (μPM : Measure _) μ := proxKLDiv_le μPM
      _ = TauCeti.transportCost (fun _ ↦ (0 : ℝ≥0∞)) μ μ + (ε : ℝ≥0∞) * klDiv μ μ := by
          change TauCeti.transportCost _ μ μ + (ε : ℝ≥0∞) * klDiv μ μ = _
          rw [hcost0]
      _ = 0 := by
          have hcoup : TauCeti.IsCoupling (μ.prod μ) μ μ := ⟨Measure.fst_prod, Measure.snd_prod⟩
          rw [TauCeti.transportCost_zero ⟨μ.prod μ, hcoup⟩, klDiv_self, mul_zero, add_zero]
  | succ d ih =>
    let e₀ : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let e : ℝ × (Fin d → ℝ) ≃ᵐ PiLp p (fun _ : Fin (d + 1) ↦ ℝ) :=
      e₀.symm.trans (MeasurableEquiv.toLp p (Fin (d + 1) → ℝ))
    have hmpP : (Measure.pi P).map e₀ = (P 0).prod (Measure.pi fun i : Fin d ↦ P i.succ) := by
      simpa [e₀] using (measurePreserving_piFinSuccAbove P 0).map_eq
    have hmpQ : (Measure.pi Q).map e₀ = (Q 0).prod (Measure.pi fun i : Fin d ↦ Q i.succ) := by
      simpa [e₀] using (measurePreserving_piFinSuccAbove Q 0).map_eq
    have hmapP :
        (Measure.pi P).map (WithLp.toLp p : (Fin (d + 1) → ℝ) → PiLp p (fun _ : Fin (d + 1) ↦ ℝ)) =
        ((P 0).prod (Measure.pi fun i : Fin d ↦ P i.succ)).map e := by
      rw [← hmpP, Measure.map_map e.measurable e₀.measurable]
      congr 1
      ext x
      simp [e]
    have hmapQ :
        (Measure.pi Q).map (WithLp.toLp p : (Fin (d + 1) → ℝ) → PiLp p (fun _ : Fin (d + 1) ↦ ℝ)) =
        ((Q 0).prod (Measure.pi fun i : Fin d ↦ Q i.succ)).map e := by
      rw [← hmpQ, Measure.map_map e.measurable e₀.measurable]
      congr 1
      ext x
      simp [e]
    have hd_succ := measurable_edist_piLp hp0 hp (d + 1)
    have hd_d := measurable_edist_piLp hp0 hp d
    have hd_real : Measurable (fun z : ℝ × ℝ ↦ edist z.1 z.2) := continuous_edist.measurable
    rw [hmapP, hmapQ, proxWassersteinKLDiv_eq_proxKLDiv hd_succ hp0 hp,
      proxKLDiv_map_measurableEquiv e e]
    have hcost : (fun z : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) ↦
          edist (e z.1) (e z.2) ^ p.toReal) =
        fun z ↦ edist z.1.1 z.2.1 ^ p.toReal +
          edist (WithLp.toLp p z.1.2 : PiLp p (fun _ : Fin d ↦ ℝ))
            (WithLp.toLp p z.2.2 : PiLp p (fun _ : Fin d ↦ ℝ)) ^ p.toReal := by
      ext ⟨⟨a, u⟩, ⟨b, v⟩⟩
      rw [edist_rpow_piLp hp0 hp, Fin.sum_univ_succ, edist_rpow_piLp hp0 hp]
      simp [e, e₀]
    rw [hcost]
    have htoLp : Measurable (WithLp.toLp p : (Fin d → ℝ) → PiLp p (fun _ : Fin d ↦ ℝ)) :=
      WithLp.measurable_toLp p (Fin d → ℝ)
    have hc₂ : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        edist (WithLp.toLp p z.1 : PiLp p (fun _ : Fin d ↦ ℝ))
          (WithLp.toLp p z.2 : PiLp p (fun _ : Fin d ↦ ℝ)) ^ p.toReal) :=
      (hd_d.comp (htoLp.prodMap htoLp)).pow_const _
    have htail :
        proxKLDiv (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
            edist (WithLp.toLp p z.1 : PiLp p (fun _ : Fin d ↦ ℝ))
              (WithLp.toLp p z.2 : PiLp p (fun _ : Fin d ↦ ℝ)) ^ p.toReal) ε
          (Measure.pi fun i : Fin d ↦ P i.succ) (Measure.pi fun i : Fin d ↦ Q i.succ) =
        proxWassersteinKLDiv p ε
          ((Measure.pi fun i : Fin d ↦ P i.succ).map
            (WithLp.toLp p : (Fin d → ℝ) → PiLp p (fun _ : Fin d ↦ ℝ)))
          ((Measure.pi fun i : Fin d ↦ Q i.succ).map
            (WithLp.toLp p : (Fin d → ℝ) → PiLp p (fun _ : Fin d ↦ ℝ))) := by
      rw [proxWassersteinKLDiv_eq_proxKLDiv hd_d hp0 hp]
      have h := proxKLDiv_map_measurableEquiv
        (MeasurableEquiv.toLp p (Fin d → ℝ)) (MeasurableEquiv.toLp p (Fin d → ℝ))
        (fun z : PiLp p (fun _ : Fin d ↦ ℝ) × PiLp p (fun _ : Fin d ↦ ℝ) ↦
          edist z.1 z.2 ^ p.toReal) ε
        (Measure.pi fun i : Fin d ↦ P i.succ) (Measure.pi fun i : Fin d ↦ Q i.succ)
      simpa only [MeasurableEquiv.coe_toLp, MeasurableEquiv.toLp_apply] using h.symm
    rw [proxKLDiv_prod_prod (hd_real.pow_const _) hc₂ ε
        (P 0) (Measure.pi fun i : Fin d ↦ P i.succ)
        (Q 0) (Measure.pi fun i : Fin d ↦ Q i.succ),
      ← proxWassersteinKLDiv_eq_proxKLDiv hd_real hp0 hp,
      htail, ih (fun i ↦ P i.succ) (fun i ↦ Q i.succ), Fin.sum_univ_succ]

/-- **Product additivity on `EuclideanSpace ℝ (Fin d)`**: specialization of
`proxWassersteinKLDiv_pi_piLp` to `p = 2`. -/
theorem proxWassersteinKLDiv_two_pi_euclideanSpace (d : ℕ) (ε : ℝ≥0)
    (P Q : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    proxWassersteinKLDiv 2 ε
        ((Measure.pi P).map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
        ((Measure.pi Q).map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))) =
      ∑ i : Fin d, proxWassersteinKLDiv 2 ε (P i) (Q i) :=
  proxWassersteinKLDiv_pi_piLp (p := 2) (by norm_num) (by norm_num) d ε P Q

end Additivity

end Papers.arxiv_2505_12097
