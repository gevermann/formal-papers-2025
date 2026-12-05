module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youri Davydov, Vladimir Rotar, "Point
   Process Approach to the Winner Problem", arXiv:2503.02473, https://arxiv.org/abs/2503.02473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.02473/README.md.
-/

public import Papers.arxiv_2503_02473.DistinctValueContinuity
public import Papers.arxiv_2503_02473.Continuity
public import Papers.arxiv_2503_02473.LadderContinuity
public import Papers.arxiv_2503_02473.PointProcessLimit
public import Papers.arxiv_2503_02473.WinnerProcess

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Corollary 3, Tail Distribution of $M(\zeta)$, and Proposition 4

This module completes Section 3 of Davydov–Rotar (`arXiv:2503.02473`):

1. **Subspace continuous mapping theorem & Corollary 3** (`main.tex:304-315`): proves weak
   convergence of discrete argmaxima `argmaxFin`, discrete maxima `maxFin`, and ladder processes
   `ladderFunctional ζ_n` (via subspace continuous mapping within integer-valued measures under
   non-atomic $\mu$).
2. **Tail law of $M(\zeta)$** (`main.tex:322`): proves
   $P(M(\zeta) \le x) = \exp(-\gamma([x, \infty]))$.
3. **Proposition 4** (`\label{prop1}`, `main.tex:324-354`): establishes the exact finite-intensity
   law $\mathcal{L}(A(\zeta)) = e^{-m}\delta_0 + (1 - e^{-m})\mu$ (`law_argmaxFunctional_of_finite`,
   with concrete counterexample `exists_finite_law_argmaxFunctional_ne` to the unguarded finite-$m$
   statement in `main.tex:341,347`) and passes to the limit along $[0, 1] \times [1/(n+1), \infty]$
   when $\gamma(\mathbb{R}_+) = \infty$ to conclude $\mathcal{L}(A(\zeta)) = \mu$
   (`law_argmaxFunctional_eq`).

## Main declarations

- `Papers.«arxiv-2503.02473».tendsto_map_of_tendsto_of_ae_continuousWithinAt`,
  `Papers.«arxiv-2503.02473».tendsto_argmaxFin_of_tendsto_pointProcess`,
  `Papers.«arxiv-2503.02473».tendsto_maxFin_of_tendsto_pointProcess`,
  `Papers.«arxiv-2503.02473».tendsto_ladder_of_tendsto_pointProcess`,
  `Papers.«arxiv-2503.02473».tendsto_argmaxFin_of_conditionH1_conditionH2`,
  `Papers.«arxiv-2503.02473».tendsto_maxFin_of_conditionH1_conditionH2`,
  `Papers.«arxiv-2503.02473».tendsto_ladder_of_conditionH1_conditionH2`.
- `Papers.«arxiv-2503.02473».void_prob_tailSet`,
  `Papers.«arxiv-2503.02473».prob_maxFunctional_le`.
- `Papers.«arxiv-2503.02473».argmaxFunctional_zero`,
  `Papers.«arxiv-2503.02473».law_argmaxFunctional_of_finite`,
  `Papers.«arxiv-2503.02473».exists_finite_law_argmaxFunctional_ne`,
  `Papers.«arxiv-2503.02473».law_argmaxFunctional_eq`.

## Source correspondence

- `main.tex` (Section 3, lines 304–355):
  - Corollary 3 (lines 304–315): `tendsto_argmaxFin_of_conditionH1_conditionH2`,
    `tendsto_maxFin_of_conditionH1_conditionH2`, `tendsto_ladder_of_conditionH1_conditionH2`.
  - Tail distribution of $M(\zeta)$ (line 322): `void_prob_tailSet`, `prob_maxFunctional_le`.
  - Proposition 4 (`\label{prop1}`, lines 324–354): `law_argmaxFunctional_of_finite`,
    `law_argmaxFunctional_eq`.

## Formalization notes

- `main.tex:324-354` (Proposition 4 proof and statement): the
  proof (`lines 329-342, 347`) asserts that for any finite measure $\gamma$, the Poisson process
  $\zeta$ satisfies $\mathcal{L}(A(\zeta)) = \mu$, overlooking the event $\{\tau = 0\}$ of
  probability $e^{-\gamma(\mathbb{R}_+)} > 0$. `law_argmaxFunctional_of_finite` proves the exact
  mixture $e^{-m}\delta_0 + (1 - e^{-m})\mu$, `exists_finite_law_argmaxFunctional_ne` witnesses that
  $\mathcal{L}(A(\zeta)) \ne \mu$ for finite $\gamma$ and atomless $\mu$, and
  `law_argmaxFunctional_eq` proves Proposition 4 under the infinite-intensity assumption
  $\gamma(\mathbb{R}_+) = \infty$.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

/-! ### 1. Subspace continuous mapping theorem and Corollary 3 -/

section Corollary2

/-- **Subspace almost-sure continuous mapping theorem**: if probability measures `μs` supported
almost surely on `S` converge weakly to `μ`, `g` is a.e.-measurable, and `μ`-a.e. point lies in
`S` and is a point of `ContinuousWithinAt g S`, then `(μs i).map g` converges weakly to `μ.map g`.
-/
theorem tendsto_map_of_tendsto_of_ae_continuousWithinAt
    {X Y ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {L : Filter ι} [L.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {S : Set X} {g : X → Y}
    (hlim : Tendsto μs L (𝓝 μ))
    (hS : ∀ i, ∀ᵐ x ∂(μs i : Measure X), x ∈ S)
    (hgi : ∀ i, AEMeasurable g (μs i)) (hg : AEMeasurable g μ)
    (hcont : ∀ᵐ x ∂(μ : Measure X), x ∈ S ∧ ContinuousWithinAt g S x) :
    Tendsto (fun i ↦ (μs i).map g) L (𝓝 (μ.map g)) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun U hU ↦ ?_
  let V : Set X := ⋃₀ { W : Set X | IsOpen W ∧ W ∩ S ⊆ g ⁻¹' U }
  have hV_open : IsOpen V := isOpen_sUnion fun _ hW ↦ hW.1
  have hsub_lim : g ⁻¹' U ⊆ V ∪ { x | ¬ (x ∈ S ∧ ContinuousWithinAt g S x) } := by
    intro x hx
    by_cases hgood : x ∈ S ∧ ContinuousWithinAt g S x
    · refine Or.inl ?_
      have hnhds : g ⁻¹' U ∈ 𝓝[S] x := hgood.2.preimage_mem_nhdsWithin (hU.mem_nhds hx)
      rcases mem_nhdsWithin.mp hnhds with ⟨W, hW_open, hxW, hW_sub⟩
      exact Set.mem_sUnion.mpr ⟨W, ⟨hW_open, hW_sub⟩, hxW⟩
    · exact Or.inr hgood
  have hsub_seq : V ∩ S ⊆ g ⁻¹' U := by
    rintro x ⟨hxV, hxS⟩
    rcases Set.mem_sUnion.mp hxV with ⟨W, ⟨_, hW_sub⟩, hxW⟩
    exact hW_sub ⟨hxW, hxS⟩
  have hdisc : (μ : Measure X) { x | ¬ (x ∈ S ∧ ContinuousWithinAt g S x) } = 0 := ae_iff.mp hcont
  calc ((μ.map g : ProbabilityMeasure Y) : Measure Y) U
      = (μ : Measure X) (g ⁻¹' U) := μ.map_apply' hg hU.measurableSet
    _ ≤ (μ : Measure X) (V ∪ { x | ¬ (x ∈ S ∧ ContinuousWithinAt g S x) }) :=
        measure_mono hsub_lim
    _ ≤ (μ : Measure X) V + (μ : Measure X) { x | ¬ (x ∈ S ∧ ContinuousWithinAt g S x) } :=
        measure_union_le _ _
    _ = (μ : Measure X) V := by rw [hdisc, add_zero]
    _ ≤ L.liminf (fun i ↦ (μs i : Measure X) V) :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hV_open
    _ ≤ L.liminf (fun i ↦ ((μs i).map g : Measure Y) U) := by
        refine liminf_le_liminf (.of_forall fun i ↦ ?_)
        rw [(μs i).map_apply' (hgi i) hU.measurableSet]
        exact measure_mono_ae ((hS i).mono fun x hxS hxV ↦ hsub_seq ⟨hxV, hxS⟩)

private lemma ae_ne_of_indepFun_nullSingleton_val {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → RPlus} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hind : IndepFun Y₁ Y₂ P) (hatom : NullSingletonClass (P.map Y₂)) :
    ∀ᵐ ω ∂P, Y₁ ω ≠ Y₂ ω := by
  have : IsProbabilityMeasure (P.map Y₁) := by
    have := hY₁.aemeasurable (μ := P); infer_instance
  have : IsProbabilityMeasure (P.map Y₂) := by
    have := hY₂.aemeasurable (μ := P); infer_instance
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable).mp hind
  have hdiag : MeasurableSet { p : RPlus × RPlus | p.1 = p.2 } :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hP0 : P { ω | Y₁ ω = Y₂ ω } = 0 := by
    have hpre : (fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' { p : RPlus × RPlus | p.1 = p.2 } =
        { ω | Y₁ ω = Y₂ ω } := rfl
    rw [← hpre, ← Measure.map_apply (hY₁.prodMk hY₂) hdiag, hprod, Measure.prod_apply hdiag]
    have hslice (x : RPlus) :
        (P.map Y₂) (Prod.mk x ⁻¹' { p : RPlus × RPlus | p.1 = p.2 }) = 0 := by
      have heq : Prod.mk x ⁻¹' { p : RPlus × RPlus | p.1 = p.2 } = {x} := by ext y; simp [eq_comm]
      rw [heq, hatom.measure_singleton x]
    simp_rw [hslice]; simp
  rw [ae_iff]; convert hP0 using 2; ext ω; exact not_ne_iff

private lemma ae_injective_of_iIndepFun_nullSingleton {Ω ι : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → RPlus}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hatom : ∀ i, NullSingletonClass (P.map (X i))) :
    ∀ᵐ ω ∂P, Injective (fun i ↦ X i ω) := by
  have hpair : ∀ i j : ι, i ≠ j → ∀ᵐ ω ∂P, X i ω ≠ X j ω := fun i j hij ↦
    ae_ne_of_indepFun_nullSingleton_val (hX i) (hX j) (hind.indepFun hij) (hatom j)
  have hall : ∀ᵐ ω ∂P, ∀ i j : ι, i ≠ j → X i ω ≠ X j ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · subst hij; exact ae_of_all _ fun _ h ↦ absurd rfl h
    · exact (hpair i j hij).mono fun _ h _ ↦ h
  filter_upwards [hall] with ω hω i j hij
  by_contra hne; exact hω i j hne hij

/-- **Corollary 3(a) (from point process limit)**: if $\zeta_n \Longrightarrow \zeta$ where
$\zeta$ has intensity $\mu \times \gamma$ ($\gamma$ atomless, $\gamma(\mathbb{R}_+) = \infty$)
and $(X_{n,j})$ are independent and non-atomic, then
$\mathrm{argmax}_{j \le n} \{X_{n,j}\} \Longrightarrow A(\zeta)$
(`main.tex:304-308`). -/
theorem tendsto_argmaxFin_of_tendsto_pointProcess
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → RPlus}
    (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (fun j ω ↦ X n j ω) (P n))
    (hX_atomless : ∀ n j, NullSingletonClass ((P n).map (X n j)))
    {μ : ProbabilityMeasure I} {γ : LocallyFiniteMeasure RPlus}
    (hγ_atomless : NullSingletonClass (γ : Measure RPlus))
    (hγ_inf : (γ : Measure RPlus) Set.univ = ∞)
    (hζ : Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (empiricalPointProcess n X) :
        ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus))))
      atTop (𝓝 (poissonPointProcessLaw μ γ))) :
    Tendsto
      (fun n ↦ if hn : 0 < n then
        ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ argmaxFin hn (fun j ↦ X n j ω))
      else (poissonPointProcessLaw μ γ).map argmaxFunctional)
      atTop (𝓝 ((poissonPointProcessLaw μ γ).map argmaxFunctional)) := by
  let P_obj (n : ℕ) : ProbabilityMeasure (Ω n) := ⟨P n, inferInstance⟩
  let ζ_n : ℕ → ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus)) :=
    fun n ↦ ProbabilityMeasure.map (P_obj n) (empiricalPointProcess n X)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_ae_continuousAt hζ
    (fun _ ↦ measurable_argmaxFunctional.aemeasurable) measurable_argmaxFunctional.aemeasurable
    (ae_continuousAt_argmaxFunctional_poissonPointProcessLaw μ γ hγ_atomless hγ_inf)
  refine hmap.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [dite_eq_left hn]
  apply ProbabilityMeasure.toMeasure_injective
  have h1 : ((ζ_n n).map argmaxFunctional : Measure I) =
      (P n).map (argmaxFunctional ∘ empiricalPointProcess n X) := by
    rw [ProbabilityMeasure.toMeasure_map]
    dsimp only [ζ_n]
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_argmaxFunctional (measurable_empiricalPointProcess n (hX n))]
    rfl
  have h2 : (ProbabilityMeasure.map (P_obj n)
        (fun ω ↦ argmaxFin hn (fun j ↦ X n j ω)) : Measure I) =
      (P n).map (fun ω ↦ argmaxFin hn (fun j ↦ X n j ω)) :=
    ProbabilityMeasure.toMeasure_map (P_obj n)
  change ((ζ_n n).map argmaxFunctional : Measure I) =
    (ProbabilityMeasure.map (P_obj n)
      (fun ω ↦ argmaxFin hn (fun j ↦ X n j ω)) : Measure I)
  rw [h1, h2]
  refine Measure.map_congr ?_
  filter_upwards [ae_injective_of_iIndepFun_nullSingleton (hX n) (hind n) (hX_atomless n)] with
    ω hinj
  have h_sample : empiricalPointProcess n (empiricalSample (fun j ↦ X n j ω)) () =
      empiricalPointProcess n X ω := by
    ext1; simp only [toMeasure_empiricalPointProcess, empiricalSample_self]
  change argmaxFunctional (empiricalPointProcess n X ω) = argmaxFin hn (fun j ↦ X n j ω)
  rw [← h_sample]
  exact argmaxFunctional_empiricalPointProcess hn hinj

/-- **Corollary 3(b) (from point process limit)**: if $\zeta_n \Longrightarrow \zeta$ where
$\zeta$ has intensity $\mu \times \gamma$ ($\gamma$ atomless, $\gamma(\mathbb{R}_+) = \infty$),
then $\max_{j \le n} \{X_{n,j}\} \Longrightarrow M(\zeta)$
(`main.tex:309-311`). -/
theorem tendsto_maxFin_of_tendsto_pointProcess
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → RPlus}
    (hX : ∀ n j, Measurable (X n j))
    {μ : ProbabilityMeasure I} {γ : LocallyFiniteMeasure RPlus}
    (hγ_atomless : NullSingletonClass (γ : Measure RPlus))
    (hγ_inf : (γ : Measure RPlus) Set.univ = ∞)
    (hζ : Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (empiricalPointProcess n X) :
        ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus))))
      atTop (𝓝 (poissonPointProcessLaw μ γ))) :
    Tendsto
      (fun n ↦ if hn : 0 < n then
        ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ maxFin hn (fun j ↦ X n j ω))
      else (poissonPointProcessLaw μ γ).map maxFunctional)
      atTop (𝓝 ((poissonPointProcessLaw μ γ).map maxFunctional)) := by
  let P_obj (n : ℕ) : ProbabilityMeasure (Ω n) := ⟨P n, inferInstance⟩
  let ζ_n : ℕ → ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus)) :=
    fun n ↦ ProbabilityMeasure.map (P_obj n) (empiricalPointProcess n X)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_ae_continuousAt hζ
    (fun _ ↦ measurable_maxFunctional.aemeasurable) measurable_maxFunctional.aemeasurable
    (ae_continuousAt_maxFunctional_poissonPointProcessLaw μ γ hγ_atomless hγ_inf)
  refine hmap.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [dite_eq_left hn]
  apply ProbabilityMeasure.toMeasure_injective
  have h1 : ((ζ_n n).map maxFunctional : Measure RPlus) =
      (P n).map (maxFunctional ∘ empiricalPointProcess n X) := by
    rw [ProbabilityMeasure.toMeasure_map]
    dsimp only [ζ_n]
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_maxFunctional (measurable_empiricalPointProcess n (hX n))]
    rfl
  have h2 : (ProbabilityMeasure.map (P_obj n)
        (fun ω ↦ maxFin hn (fun j ↦ X n j ω)) : Measure RPlus) =
      (P n).map (fun ω ↦ maxFin hn (fun j ↦ X n j ω)) :=
    ProbabilityMeasure.toMeasure_map (P_obj n)
  change ((ζ_n n).map maxFunctional : Measure RPlus) =
    (ProbabilityMeasure.map (P_obj n)
      (fun ω ↦ maxFin hn (fun j ↦ X n j ω)) : Measure RPlus)
  rw [h1, h2]
  refine Measure.map_congr (ae_of_all _ fun ω ↦ ?_)
  have h_sample : empiricalPointProcess n (empiricalSample (fun j ↦ X n j ω)) () =
      empiricalPointProcess n X ω := by
    ext1; simp only [toMeasure_empiricalPointProcess, empiricalSample_self]
  change maxFunctional (empiricalPointProcess n X ω) = maxFin hn (fun j ↦ X n j ω)
  rw [← h_sample]
  exact maxFunctional_empiricalPointProcess hn

private lemma gridPoint_injective (n : ℕ) : Injective (gridPoint n) := by
  intro i j hij
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr i.pos
  have hval : ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ) = ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ) :=
    congrArg Subtype.val hij
  have hnat : i.1 + 1 = j.1 + 1 := by
    exact_mod_cast (div_left_inj₀ hn_pos.ne').mp hval
  ext; omega

/-- **Corollary 3(c) (from point process limit)**: if $\zeta_n \Longrightarrow \zeta$ where
$\zeta$ has atomless intensity $\mu \times \gamma$ ($\gamma(\mathbb{R}_+) = \infty$), then
$L(\zeta_n) \Longrightarrow L(\zeta)$ in the Skorokhod $J_1$ space $\mathcal{D}[0, 1]$
(`main.tex:312-315`). -/
theorem tendsto_ladder_of_tendsto_pointProcess
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → RPlus}
    (hX : ∀ n j, Measurable (X n j))
    {μ : ProbabilityMeasure I} {γ : LocallyFiniteMeasure RPlus}
    (hμ_atomless : NullSingletonClass (μ : Measure I))
    (hγ_atomless : NullSingletonClass (γ : Measure RPlus))
    (hγ_inf : (γ : Measure RPlus) Set.univ = ∞)
    (hζ : Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (empiricalPointProcess n X) :
        ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus))))
      atTop (𝓝 (poissonPointProcessLaw μ γ))) :
    Tendsto
      (fun n ↦ ProbabilityMeasure.map ⟨P n, inferInstance⟩
        (ladderFunctional ∘ empiricalPointProcess n X))
      atTop (𝓝 ((poissonPointProcessLaw μ γ).map ladderFunctional)) := by
  let P_obj (n : ℕ) : ProbabilityMeasure (Ω n) := ⟨P n, inferInstance⟩
  let S : Set (LocallyFiniteMeasure (I × RPlus)) :=
    { κ' : LocallyFiniteMeasure (I × RPlus) |
      (κ' : Measure (I × RPlus)).IsIntegerValued ∧
        ∀ p : I × RPlus, (κ' : Measure (I × RPlus)) {p} ≤ 1 }
  let ζ_n : ℕ → ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus)) :=
    fun n ↦ ProbabilityMeasure.map (P_obj n) (empiricalPointProcess n X)
  have hmeas_S : MeasurableSet S := by
    have heq : S = (LocallyFiniteMeasure.toMeasure :
        LocallyFiniteMeasure (I × RPlus) → Measure (I × RPlus)) ⁻¹'
          { ξ : Measure (I × RPlus) |
            IsLocallyFiniteMeasure ξ ∧ ξ.IsIntegerValued ∧ ∀ p : I × RPlus, ξ {p} ≤ 1 } := by
      ext κ; simp [S, LocallyFiniteMeasure.instIsLocallyFiniteMeasure]
    rw [heq]
    exact LocallyFiniteMeasure.measurable_toMeasure
      ProbabilityTheory.measurableSet_isSimpleLocallyFiniteIntegerValued
  have hcont_ae : ∀ᵐ κ ∂(poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus))),
      κ ∈ S ∧ ContinuousWithinAt ladderFunctional S κ := by
    refine (ae_isSimpleDistinctConfig_poissonPointProcessLaw μ γ hμ_atomless hγ_atomless
      (hγ_atomless.measure_singleton RPlus.top) hγ_inf).mono fun κ hκ ↦ ?_
    have hκ' := isSimpleDistinctConfig_def.mp hκ
    exact ⟨⟨hκ'.1, hκ'.2.2.2.1⟩, (continuousWithinAt_ladderFunctional hκ).mono fun _ h ↦ h.1⟩
  have hmap := tendsto_map_of_tendsto_of_ae_continuousWithinAt hζ
    (S := S) (fun n ↦ by
      have hmap_n : (ζ_n n : Measure (LocallyFiniteMeasure (I × RPlus))) =
          (P n).map (empiricalPointProcess n X) := by
        dsimp only [ζ_n]
        exact ProbabilityMeasure.toMeasure_map (P_obj n)
      rw [hmap_n, (ae_map_iff (p := fun κ : LocallyFiniteMeasure (I × RPlus) ↦ κ ∈ S)
        (measurable_empiricalPointProcess n (hX n)).aemeasurable hmeas_S)]
      refine ae_of_all _ fun ω ↦ ?_
      change ((empiricalPointProcess n X ω : LocallyFiniteMeasure (I × RPlus)) :
          Measure (I × RPlus)).IsIntegerValued ∧
        ∀ p : I × RPlus, ((empiricalPointProcess n X ω : LocallyFiniteMeasure (I × RPlus)) :
          Measure (I × RPlus)) {p} ≤ 1
      rw [toMeasure_empiricalPointProcess]
      refine ⟨Finset.isIntegerValued_sum Finset.univ fun _ _ ↦ Measure.isIntegerValued_dirac _,
        fun p ↦ ?_⟩
      have hsum_apply :
          (∑ j : Fin n, Measure.dirac (gridPoint n j, X n j ω)) {p} =
            ∑ j : Fin n, ({p} : Set (I × RPlus)).indicator (fun _ ↦ (1 : ℝ≥0∞))
              (gridPoint n j, X n j ω) := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih,
            Measure.dirac_apply' _ (measurableSet_singleton p)]
          rfl
      rw [hsum_apply]
      by_cases hex : ∃ j₀ : Fin n, (gridPoint n j₀, X n j₀ ω) = p
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hne
          have hneq : (gridPoint n j, X n j ω) ≠ p := fun heq ↦ hne (gridPoint_injective n
            ((congrArg Prod.fst heq).trans (congrArg Prod.fst hj₀).symm))
          simp [hneq]
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
      · push Not at hex
        rw [Finset.sum_eq_zero fun j _ ↦ by simp [hex j]]
        exact zero_le_one)
    (fun _ ↦ measurable_ladderFunctional.aemeasurable) measurable_ladderFunctional.aemeasurable
    hcont_ae
  refine hmap.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map ladderFunctional
      (ProbabilityMeasure.map (P_obj n) (empiricalPointProcess n X) : Measure _) =
    (ProbabilityMeasure.map (P_obj n) (ladderFunctional ∘ empiricalPointProcess n X) : Measure _)
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_ladderFunctional (measurable_empiricalPointProcess n (hX n))]

/-- **Corollary 3(a)** (`main.tex:304-308`): under $\mathbf{H_1}$
and $\mathbf{H_2}$ with $\gamma(\mathbb{R}_+) = \infty$ and non-atomic $\mathcal{P}_{n,j}$,
$\mathrm{argmax}_{j \le n} \{X_{n,j}\} \Longrightarrow A(\zeta)$. -/
theorem tendsto_argmaxFin_of_conditionH1_conditionH2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → RPlus}
    (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (fun j ω ↦ X n j ω) (P n))
    {Q : (n : ℕ) → Fin n → Measure RPlus} [∀ n j, IsProbabilityMeasure (Q n j)]
    (hlaw : ∀ n j, HasLaw (X n j) (Q n j) (P n))
    (hQ_atomless : ∀ n j, NullSingletonClass (Q n j))
    {c : (n : ℕ) → Fin n → ℝ} {hc : ∀ n j, 0 < c n j}
    {μ : ProbabilityMeasure I} {γ : LocallyFiniteMeasure RPlus}
    (hγ_inf : (γ : Measure RPlus) Set.univ = ∞)
    (hH1 : ConditionH1 c hc μ) (hH2 : ConditionH2 c Q γ) :
    Tendsto
      (fun n ↦ if hn : 0 < n then
        ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ argmaxFin hn (fun j ↦ X n j ω))
      else (poissonPointProcessLaw μ γ).map argmaxFunctional)
      atTop (𝓝 ((poissonPointProcessLaw μ γ).map argmaxFunctional)) :=
  tendsto_argmaxFin_of_tendsto_pointProcess hX hind
    (fun n j ↦ by rw [(hlaw n j).map_eq]; exact hQ_atomless n j)
    hH2.1 hγ_inf (tendsto_empiricalPointProcess_of_conditionH1_conditionH2 hX hind hlaw hH1 hH2)

/-- **Corollary 3(b)** (`main.tex:309-311`): under $\mathbf{H_1}$
and $\mathbf{H_2}$ with $\gamma(\mathbb{R}_+) = \infty$,
$\max_{j \le n} \{X_{n,j}\} \Longrightarrow M(\zeta)$. -/
theorem tendsto_maxFin_of_conditionH1_conditionH2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → RPlus}
    (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (fun j ω ↦ X n j ω) (P n))
    {Q : (n : ℕ) → Fin n → Measure RPlus} [∀ n j, IsProbabilityMeasure (Q n j)]
    (hlaw : ∀ n j, HasLaw (X n j) (Q n j) (P n))
    {c : (n : ℕ) → Fin n → ℝ} {hc : ∀ n j, 0 < c n j}
    {μ : ProbabilityMeasure I} {γ : LocallyFiniteMeasure RPlus}
    (hγ_inf : (γ : Measure RPlus) Set.univ = ∞)
    (hH1 : ConditionH1 c hc μ) (hH2 : ConditionH2 c Q γ) :
    Tendsto
      (fun n ↦ if hn : 0 < n then
        ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ maxFin hn (fun j ↦ X n j ω))
      else (poissonPointProcessLaw μ γ).map maxFunctional)
      atTop (𝓝 ((poissonPointProcessLaw μ γ).map maxFunctional)) :=
  tendsto_maxFin_of_tendsto_pointProcess hX hH2.1 hγ_inf
    (tendsto_empiricalPointProcess_of_conditionH1_conditionH2 hX hind hlaw hH1 hH2)

/-- **Corollary 3(c)** (`main.tex:312-315`): under $\mathbf{H_1}$
and $\mathbf{H_2}$ with atomless $\mu$ and $\gamma(\mathbb{R}_+) = \infty$,
$L(\zeta_n) \Longrightarrow L(\zeta)$ in $\mathcal{D}[0, 1]$. -/
theorem tendsto_ladder_of_conditionH1_conditionH2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → RPlus}
    (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (fun j ω ↦ X n j ω) (P n))
    {Q : (n : ℕ) → Fin n → Measure RPlus} [∀ n j, IsProbabilityMeasure (Q n j)]
    (hlaw : ∀ n j, HasLaw (X n j) (Q n j) (P n))
    {c : (n : ℕ) → Fin n → ℝ} {hc : ∀ n j, 0 < c n j}
    {μ : ProbabilityMeasure I} {γ : LocallyFiniteMeasure RPlus}
    (hμ_atomless : NullSingletonClass (μ : Measure I))
    (hγ_inf : (γ : Measure RPlus) Set.univ = ∞)
    (hH1 : ConditionH1 c hc μ) (hH2 : ConditionH2 c Q γ) :
    Tendsto
      (fun n ↦ ProbabilityMeasure.map ⟨P n, inferInstance⟩
        (ladderFunctional ∘ empiricalPointProcess n X))
      atTop (𝓝 ((poissonPointProcessLaw μ γ).map ladderFunctional)) :=
  tendsto_ladder_of_tendsto_pointProcess hX hμ_atomless hH2.1 hγ_inf
    (tendsto_empiricalPointProcess_of_conditionH1_conditionH2 hX hind hlaw hH1 hH2)

end Corollary2

/-! ### 2. Tail distribution of $M(\zeta)$ (`main.tex:322`) -/

section TailLaw

open RPlus

/-- Exact void probability of $[0, 1] \times [x, \infty]$ under `poissonPointProcessLaw μ γ`:
$\mathbb{P}\{\zeta([0, 1] \times [x, \infty]) = 0\} = \exp(-\gamma([x, \infty]))$
(`main.tex:322`). -/
theorem void_prob_tailSet (μ : ProbabilityMeasure I) (γ : LocallyFiniteMeasure RPlus)
    {x : ℝ} (hx : 0 < x) :
    (poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus))).real
        { κ : LocallyFiniteMeasure (I × RPlus) |
          (κ : Measure (I × RPlus)) (Set.univ ×ˢ tailSet x hx) = 0 } =
      Real.exp (-((γ : Measure RPlus).real (tailSet x hx))) := by
  have hprm := isPoissonRandomMeasure_poissonPointProcessLaw μ γ
  have hW : MeasurableSet ((Set.univ : Set I) ×ˢ tailSet x hx) :=
    MeasurableSet.univ.prod (measurableSet_tailSet hx)
  have hvoid := hprm.voidProb_eq hW
  rw [Measure.voidProb_def] at hvoid
  have hΛW :
      (limitIntensityMeasure μ γ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet x hx) =
        (γ : Measure RPlus) (tailSet x hx) := by
    rw [coe_limitIntensityMeasure, Measure.prod_prod, measure_univ, one_mul]
  have hfin : (γ : Measure RPlus) (tailSet x hx) ≠ ⊤ :=
    (isCompact_tailSet hx).measure_lt_top.ne
  rw [hΛW, ← ENNReal.ofReal_toReal hfin] at hvoid
  have hexp_ofReal : (ENNReal.expNeg (ENNReal.ofReal ((γ : Measure RPlus) (tailSet x hx)).toReal) :
      ℝ≥0∞) = ENNReal.ofReal (Real.exp (-((γ : Measure RPlus).real (tailSet x hx)))) := by
    have hcoe : ENNReal.ofReal ((γ : Measure RPlus) (tailSet x hx)).toReal =
        (Real.toNNReal ((γ : Measure RPlus) (tailSet x hx)).toReal : ℝ≥0∞) := rfl
    rw [hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal _ ENNReal.toReal_nonneg, ENNReal.ofReal,
      measureReal_def]
  rw [hexp_ofReal] at hvoid
  rw [measureReal_def, hvoid, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Tail distribution of $M(\zeta)$** (`main.tex:322`): for any
`μ : ProbabilityMeasure I` and non-atomic `γ : LocallyFiniteMeasure RPlus` with
$\gamma(\mathbb{R}_+) = \infty$, and any $x > 0$,
$\mathbb{P}\{M(\zeta) \le x\} = \exp(-\gamma([x, \infty]))$. -/
theorem prob_maxFunctional_le (μ : ProbabilityMeasure I) (γ : LocallyFiniteMeasure RPlus)
    (hγ_atomless : NullSingletonClass (γ : Measure RPlus))
    (hγ_inf : (γ : Measure RPlus) Set.univ = ∞)
    {x : ℝ} (hx : 0 < x) :
    (poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus))).real
        { κ : LocallyFiniteMeasure (I × RPlus) | maxFunctional κ ≤ ofReal hx } =
      Real.exp (-((γ : Measure RPlus).real (tailSet x hx))) := by
  let P_poi : Measure (LocallyFiniteMeasure (I × RPlus)) :=
    (poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus)))
  let Λ : Measure (I × RPlus) := (limitIntensityMeasure μ γ : Measure (I × RPlus))
  have hΛ_eq : Λ = (μ : Measure I).prod (γ : Measure RPlus) := coe_limitIntensityMeasure μ γ
  have hprm := isPoissonRandomMeasure_poissonPointProcessLaw μ γ
  have h_ae_dv := ae_isSimpleDistinctValueConfig_poissonPointProcessLaw μ γ hγ_atomless hγ_inf
  have h_ae_bd : ∀ᵐ (κ : LocallyFiniteMeasure (I × RPlus)) ∂P_poi,
      (κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ {ofReal hx}) = 0 := by
    have hW := (MeasurableSet.univ : MeasurableSet (Set.univ : Set I)).prod
      (measurableSet_singleton (ofReal hx))
    have hΛW : Λ ((Set.univ : Set I) ×ˢ {ofReal hx}) = 0 := by
      rw [hΛ_eq, Measure.prod_prod, hγ_atomless.measure_singleton, mul_zero]
    have hvoid := hprm.voidProb_eq hW
    rw [Measure.voidProb_def, hΛW, ENNReal.expNeg_zero, ENNReal.coe_one] at hvoid
    have hmeas_zero : MeasurableSet
        { κ : LocallyFiniteMeasure (I × RPlus) |
          (κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ {ofReal hx}) = 0 } :=
      ((Measure.measurable_coe hW).comp LocallyFiniteMeasure.measurable_toMeasure)
        (measurableSet_singleton 0)
    have hcompl :
        { κ : LocallyFiniteMeasure (I × RPlus) |
          ¬ (κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ {ofReal hx}) = 0 } =
        { κ : LocallyFiniteMeasure (I × RPlus) |
          (κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ {ofReal hx}) = 0 }ᶜ := rfl
    rw [ae_iff, hcompl, prob_compl_eq_zero_iff hmeas_zero]
    exact hvoid
  have h_ae_int :
      ∀ᵐ (κ : LocallyFiniteMeasure (I × RPlus)) ∂P_poi,
        (κ : Measure (I × RPlus)).IsIntegerValued :=
    hprm.ae_isIntegerValued
  have h_ae_eq_set :
      ({ κ : LocallyFiniteMeasure (I × RPlus) | maxFunctional κ ≤ ofReal hx } :
        Set (LocallyFiniteMeasure (I × RPlus))) =ᵐ[P_poi]
        { κ : LocallyFiniteMeasure (I × RPlus) |
          (κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet x hx) = 0 } := by
    filter_upwards [h_ae_dv, h_ae_bd, h_ae_int] with κ hκ hbd hint
    have hpos_mv : 0 < maxVal κ := hκ.maxVal_pos
    have hmax_val : (maxFunctional κ).val = maxVal κ := by
      rw [maxFunctional_of_pos hpos_mv]
    constructor
    · intro hle
      by_contra hne0
      have hunion : (Set.univ : Set I) ×ˢ tailSet x hx ⊆
          (⋃ n : ℕ, (Set.univ : Set I) ×ˢ tailSet (x + 1 / ((n : ℝ) + 1)) (by positivity)) ∪
            ((Set.univ : Set I) ×ˢ {ofReal hx}) := by
        rintro ⟨t, y⟩ ⟨_, hy⟩
        by_cases hyeq : y = ofReal hx
        · exact Or.inr ⟨trivial, hyeq⟩
        · refine Or.inl (Set.mem_iUnion.mpr ?_)
          have hlt : ENNReal.ofReal x < y.val :=
            lt_of_le_of_ne hy fun heq ↦ hyeq (RPlus.ext (by simp [heq]))
          by_cases htop : y.val = ⊤
          · exact ⟨0, trivial, by rw [mem_tailSet, htop]; exact le_top⟩
          · have hlt_real : x < y.val.toReal := by
              have h2 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hlt
              rwa [ENNReal.toReal_ofReal hx.le] at h2
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt_real)
            refine ⟨n, trivial, ?_⟩
            rw [mem_tailSet, ← ENNReal.ofReal_toReal htop]
            exact ENNReal.ofReal_le_ofReal (by linarith)
      have hunion_ne0 : (κ : Measure (I × RPlus))
          (⋃ n : ℕ, (Set.univ : Set I) ×ˢ tailSet (x + 1 / ((n : ℝ) + 1)) (by positivity)) ≠ 0 := by
        intro hz
        have hle0 : (κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet x hx) ≤ 0 := by
          calc (κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet x hx)
              ≤ (κ : Measure (I × RPlus))
                  ((⋃ n : ℕ, (Set.univ : Set I) ×ˢ
                    tailSet (x + 1 / ((n : ℝ) + 1)) (by positivity)) ∪
                    ((Set.univ : Set I) ×ˢ {ofReal hx})) := measure_mono hunion
            _ ≤ (κ : Measure (I × RPlus))
                  (⋃ n : ℕ, (Set.univ : Set I) ×ˢ
                    tailSet (x + 1 / ((n : ℝ) + 1)) (by positivity)) +
                  (κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ {ofReal hx}) :=
                measure_union_le _ _
            _ = 0 := by rw [hz, hbd, add_zero]
        exact hne0 (nonpos_iff_eq_zero.mp hle0)
      have hex_n : ∃ n : ℕ, (κ : Measure (I × RPlus))
          ((Set.univ : Set I) ×ˢ tailSet (x + 1 / ((n : ℝ) + 1)) (by positivity)) ≠ 0 := by
        by_contra hnot; push Not at hnot
        exact hunion_ne0 (measure_iUnion_null hnot)
      obtain ⟨n, hn_ne0⟩ := hex_n
      have hn_ge1 : 1 ≤ (κ : Measure (I × RPlus))
          ((Set.univ : Set I) ×ˢ tailSet (x + 1 / ((n : ℝ) + 1)) (by positivity)) :=
        hint.one_le_apply hn_ne0
      have hv_pos : 0 < ENNReal.ofReal (x + 1 / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hle_mv : ENNReal.ofReal (x + 1 / ((n : ℝ) + 1)) ≤ maxVal κ := by
        rw [le_maxVal_iff κ hv_pos]
        exact (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1).trans hn_ge1
      have hgt_mv : ofReal hx < maxFunctional κ := by
        rw [RPlus.lt_iff_val_lt, val_ofReal, hmax_val]
        refine lt_of_lt_of_le ?_ hle_mv
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      exact not_lt_of_ge hle hgt_mv
    · intro hzero
      by_contra hgt; push Not at hgt
      have hsub : (Set.univ : Set I) ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val } ⊆
          (Set.univ : Set I) ×ˢ tailSet x hx :=
        Set.prod_mono Set.Subset.rfl fun _ hy ↦ (le_of_lt hgt).trans hy
      have hle12 : 1 / 2 ≤ (κ : Measure (I × RPlus))
          ((Set.univ : Set I) ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val }) := by
        rw [hmax_val, ← le_maxVal_iff κ hpos_mv]
      have h0 : 1 / 2 ≤ (0 : ℝ≥0∞) := hle12.trans ((measure_mono hsub).trans hzero.le)
      exact not_lt_of_ge h0 (by norm_num)
  rw [← void_prob_tailSet μ γ hx]
  exact measureReal_congr h_ae_eq_set

end TailLaw

/-! ### 3. Proposition 4 (`\label{prop1}`, `main.tex:324-354`): Exact law of $A(\zeta)$ -/

section Proposition3

open RPlus

/-- On the empty configuration `0`, `argmaxFunctional 0 = 0`. -/
@[simp]
theorem argmaxFunctional_zero : argmaxFunctional 0 = 0 := by
  have hemp : { t : I | (1 / 4 : ℝ≥0∞) ≤ ((0 : LocallyFiniteMeasure (I × RPlus)) :
      Measure (I × RPlus)) (Set.Ici t ×ˢ { y : RPlus | (maxFunctional 0).val ≤ y.val }) } = ∅ := by
    ext t; simp [LocallyFiniteMeasure.toMeasure_zero]
  rw [argmaxFunctional_def, hemp]
  exact csSup_empty

private lemma measurePreserving_prodProdProdComm {α₁ β₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (ν₁ : Measure β₁) (μ₂ : Measure α₂) (ν₂ : Measure β₂)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    MeasurePreserving (Equiv.prodProdProdComm α₁ β₁ α₂ β₂)
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) := by
  have hmeas : Measurable (Equiv.prodProdProdComm α₁ β₁ α₂ β₂) :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  refine ⟨hmeas, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (hs.prod ht)]
  have hind : (Equiv.prodProdProdComm α₁ β₁ α₂ β₂ ⁻¹' (s ×ˢ t)).indicator
        (1 : (α₁ × β₁) × (α₂ × β₂) → ℝ≥0∞) =
      fun p : (α₁ × β₁) × (α₂ × β₂) ↦
        s.indicator 1 (p.1.1, p.2.1) * t.indicator 1 (p.1.2, p.2.2) := by
    ext p
    by_cases hp1 : (p.1.1, p.2.1) ∈ s <;> by_cases hp2 : (p.1.2, p.2.2) ∈ t <;>
      simp [Equiv.prodProdProdComm, hp1, hp2]
  rw [← lintegral_indicator_one ((hs.prod ht).preimage hmeas), hind]
  have hs_meas : Measurable (fun p : (α₁ × β₁) × (α₂ × β₂) ↦ s.indicator (1 : α₁ × α₂ → ℝ≥0∞)
      (p.1.1, p.2.1) * t.indicator 1 (p.1.2, p.2.2)) :=
    ((measurable_one.indicator hs).comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
      ((measurable_one.indicator ht).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  rw [lintegral_prod _ hs_meas.aemeasurable]
  have hinner (x : α₁ × β₁) :
      (∫⁻ y : α₂ × β₂, s.indicator 1 (x.1, y.1) * t.indicator 1 (x.2, y.2) ∂(μ₂.prod ν₂)) =
        (∫⁻ a₂, s.indicator 1 (x.1, a₂) ∂μ₂) * (∫⁻ b₂, t.indicator 1 (x.2, b₂) ∂ν₂) := by
    have hm :
        Measurable (fun y : α₂ × β₂ ↦
          s.indicator (1 : α₁ × α₂ → ℝ≥0∞) (x.1, y.1) *
            t.indicator (1 : β₁ × β₂ → ℝ≥0∞) (x.2, y.2)) := by
      refine Measurable.mul ?_ ?_
      · exact ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
          (measurable_const.prodMk measurable_fst)
      · exact ((measurable_const (a := (1 : ℝ≥0∞))).indicator ht).comp
          (measurable_const.prodMk measurable_snd)
    rw [lintegral_prod _ hm.aemeasurable]
    have hmul (a₂ : α₂) :
        (∫⁻ b₂, s.indicator 1 (x.1, a₂) * t.indicator 1 (x.2, b₂) ∂ν₂) =
          s.indicator 1 (x.1, a₂) * ∫⁻ b₂, t.indicator 1 (x.2, b₂) ∂ν₂ :=
      lintegral_const_mul _
        ((measurable_one.indicator ht).comp (measurable_const.prodMk measurable_id))
    simp_rw [hmul]
    exact lintegral_mul_const _
      ((measurable_one.indicator hs).comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  have hS_meas : Measurable (fun a₁ : α₁ ↦ ∫⁻ a₂ : α₂, s.indicator (1 : α₁ × α₂ → ℝ≥0∞)
      (a₁, a₂) ∂μ₂) :=
    Measurable.lintegral_prod_right (measurable_one.indicator hs)
  have hT_meas : Measurable (fun b₁ : β₁ ↦ ∫⁻ b₂ : β₂, t.indicator (1 : β₁ × β₂ → ℝ≥0∞)
      (b₁, b₂) ∂ν₂) :=
    Measurable.lintegral_prod_right (measurable_one.indicator ht)
  rw [lintegral_prod
    (fun x : α₁ × β₁ ↦
      (∫⁻ a₂, s.indicator 1 (x.1, a₂) ∂μ₂) * (∫⁻ b₂, t.indicator 1 (x.2, b₂) ∂ν₂))
    ((hS_meas.comp measurable_fst).mul (hT_meas.comp measurable_snd)).aemeasurable]
  have hstep (a₁ : α₁) :
      (∫⁻ b₁, (∫⁻ a₂, s.indicator 1 (a₁, a₂) ∂μ₂) *
          (∫⁻ b₂, t.indicator 1 (b₁, b₂) ∂ν₂) ∂ν₁) =
        (∫⁻ a₂, s.indicator 1 (a₁, a₂) ∂μ₂) * ∫⁻ b₁, ∫⁻ b₂, t.indicator 1 (b₁, b₂) ∂ν₂ ∂ν₁ :=
    lintegral_const_mul _ hT_meas
  simp_rw [hstep]
  rw [lintegral_mul_const _ hS_meas, ← lintegral_prod _ (measurable_one.indicator hs).aemeasurable,
    ← lintegral_prod _ (measurable_one.indicator ht).aemeasurable,
    lintegral_indicator_one hs, lintegral_indicator_one ht]

private lemma map_pi_prod_eq_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).map
        (fun p : (Fin n → α) × (Fin n → β) ↦ fun i : Fin n ↦ (p.1 i, p.2 i)) =
      Measure.pi fun _ : Fin n ↦ μ.prod ν := by
  induction n with
  | zero =>
    have hmeas : Measurable (fun p : (Fin 0 → α) × (Fin 0 → β) ↦
        fun i : Fin 0 ↦ (p.1 i, p.2 i)) :=
      measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
    have : IsProbabilityMeasure
        (((Measure.pi fun _ : Fin 0 ↦ μ).prod (Measure.pi fun _ : Fin 0 ↦ ν)).map
          (fun p : (Fin 0 → α) × (Fin 0 → β) ↦ fun i : Fin 0 ↦ (p.1 i, p.2 i))) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    ext s hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · have huniv : s = Set.univ := Subsingleton.eq_univ_of_nonempty hne
      rw [huniv, measure_univ, measure_univ]
  | @succ n ih =>
    let eα := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    let eβ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0
    let eαβ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α × β) 0
    have he_μ : MeasurePreserving eα.symm
        (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
    have he_ν : MeasurePreserving eβ.symm
        (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) (Measure.pi fun _ : Fin (n + 1) ↦ ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm
    have he_prod : MeasurePreserving eαβ.symm
        ((μ.prod ν).prod (Measure.pi fun _ : Fin n ↦ μ.prod ν))
        (Measure.pi fun _ : Fin (n + 1) ↦ μ.prod ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ.prod ν) 0).symm
    let zip (m : ℕ) : (Fin m → α) × (Fin m → β) → (Fin m → α × β) :=
      fun p i ↦ (p.1 i, p.2 i)
    have hzip_meas (m : ℕ) : Measurable (zip m) := measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    have hprod_mp : MeasurePreserving (Prod.map eα.symm eβ.symm)
        ((μ.prod (Measure.pi fun _ : Fin n ↦ μ)).prod (ν.prod (Measure.pi fun _ : Fin n ↦ ν)))
        ((Measure.pi fun _ : Fin (n + 1) ↦ μ).prod (Measure.pi fun _ : Fin (n + 1) ↦ ν)) :=
      he_μ.prod he_ν
    have hcomm_mp := measurePreserving_prodProdProdComm μ (Measure.pi fun _ : Fin n ↦ μ)
      ν (Measure.pi fun _ : Fin n ↦ ν)
    have hcomp : zip (n + 1) ∘ Prod.map eα.symm eβ.symm =
        eαβ.symm ∘ Prod.map id (zip n) ∘ Equiv.prodProdProdComm α (Fin n → α) β (Fin n → β) := by
      ext ⟨⟨y₀, y'⟩, ⟨z₀, z'⟩⟩ i <;>
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq, Equiv.prodProdProdComm_apply,
          zip, eα, eβ, eαβ] <;>
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
          MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons] <;>
        refine Fin.cases rfl (fun j ↦ rfl) i
    rw [← hprod_mp.map_eq, Measure.map_map (hzip_meas (n + 1)) hprod_mp.measurable]
    have h1 : Measurable (Equiv.prodProdProdComm α (Fin n → α) β (Fin n → β)) :=
      hcomm_mp.measurable
    have h2 : Measurable (Prod.map (id : α × β → α × β) (zip n)) :=
      measurable_id.prodMap (hzip_meas n)
    rw [hcomp, ← Measure.map_map eαβ.symm.measurable (h2.comp h1),
      ← Measure.map_map h2 h1, hcomm_mp.map_eq]
    have hstep : (((μ.prod ν).prod ((Measure.pi fun _ : Fin n ↦ μ).prod
        (Measure.pi fun _ : Fin n ↦ ν))).map (Prod.map id (zip n))) =
        (μ.prod ν).prod (Measure.pi fun _ : Fin n ↦ μ.prod ν) := by
      rw [← Measure.map_prod_map (μ.prod ν)
          ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν))
          measurable_id (hzip_meas n),
        Measure.map_id, ih]
    rw [hstep, he_prod.map_eq]

private lemma argmaxFunctional_finset_sum_dirac {n : ℕ} (hn : 0 < n) (y : Fin n → I)
    {z : Fin n → RPlus} (hz : Injective z) :
    argmaxFunctional (toLocallyFiniteMeasureMeasurable
        (∑ j : Fin n, Measure.dirac (y j, z j))) =
      y (argmaxFinIdx hn z) := by
  let ξ : Measure (I × RPlus) := ∑ j : Fin n, Measure.dirac (y j, z j)
  have hξ_fin : IsFiniteMeasure ξ := inferInstance
  let κ : LocallyFiniteMeasure (I × RPlus) := toLocallyFiniteMeasureMeasurable ξ
  have hκ_eq : (κ : Measure (I × RPlus)) = ξ :=
    toMeasure_toLocallyFiniteMeasureMeasurable_of_isLocallyFinite inferInstance
  have hsum_apply (A : Set (I × RPlus)) (hA : MeasurableSet A) :
      ξ A = ∑ j : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y j, z j) := by
    have hsum : (∑ j : Fin n, Measure.dirac (y j, z j)) A =
        ∑ j : Fin n, Measure.dirac (y j, z j) A := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    rw [show ξ = ∑ j : Fin n, Measure.dirac (y j, z j) from rfl, hsum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Measure.dirac_apply' _ hA]; rfl
  have hquarter (f : Fin n → I × RPlus) (A : Set (I × RPlus)) :
      (1 / 4 : ℝ≥0∞) ≤ ∑ j : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f j) ↔
        ∃ j : Fin n, f j ∈ A := by
    constructor
    · intro hge; by_contra hnot; push Not at hnot
      have h0 : ∑ j : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hnot j) _
      rw [h0] at hge; exact not_lt_of_ge hge (by norm_num)
    · rintro ⟨j, hj⟩
      calc (1 / 4 : ℝ≥0∞) ≤ 1 := by norm_num
        _ = A.indicator (fun _ : I × RPlus ↦ (1 : ℝ≥0∞)) (f j) :=
            (Set.indicator_of_mem hj (fun _ : I × RPlus ↦ (1 : ℝ≥0∞))).symm
        _ ≤ ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f i) :=
            Finset.single_le_sum (f := fun i : Fin n ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f i))
              (fun _ _ ↦ bot_le) (Finset.mem_univ j)
  have hhalf (f : Fin n → I × RPlus) (A : Set (I × RPlus)) :
      (1 / 2 : ℝ≥0∞) ≤ ∑ j : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f j) ↔
        ∃ j : Fin n, f j ∈ A := by
    constructor
    · intro hge; by_contra hnot; push Not at hnot
      have h0 : ∑ j : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hnot j) _
      rw [h0] at hge; exact not_lt_of_ge hge (by norm_num)
    · rintro ⟨j, hj⟩
      calc (1 / 2 : ℝ≥0∞) ≤ 1 := by norm_num
        _ = A.indicator (fun _ : I × RPlus ↦ (1 : ℝ≥0∞)) (f j) :=
            (Set.indicator_of_mem hj (fun _ : I × RPlus ↦ (1 : ℝ≥0∞))).symm
        _ ≤ ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f i) :=
            Finset.single_le_sum (f := fun i : Fin n ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f i))
              (fun _ _ ↦ bot_le) (Finset.mem_univ j)
  let jStar : Fin n := argmaxFinIdx hn z
  have hval_iff (v : ℝ≥0∞) (hv : 0 < v) : v ≤ maxVal κ ↔ v ≤ (z jStar).val := by
    rw [le_maxVal_iff κ hv, hκ_eq,
      hsum_apply _ (MeasurableSet.univ.prod (measurableSet_setOf_le_val v)), hhalf]
    simp only [mem_prod, Set.mem_univ, true_and, mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ ↦ hj.trans (by
      change (z j).val ≤ (z jStar).val
      rw [show z jStar = maxFin hn z from apply_argmaxFinIdx hn z]
      exact le_maxFin hn z j), fun hle ↦ ⟨jStar, hle⟩⟩
  have hmax_val : maxVal κ = (z jStar).val := by
    apply le_antisymm
    · exact sSup_le fun v ⟨hv, hge⟩ ↦ (hval_iff v hv).mp (le_sSup ⟨hv, hge⟩)
    · exact (hval_iff (z jStar).val (z jStar).pos).mpr le_rfl
  have hmax_pos : 0 < maxVal κ := by rw [hmax_val]; exact (z jStar).pos
  have hmax_eq : (maxFunctional κ).val = (z jStar).val := by
    rw [maxFunctional_of_pos hmax_pos]
    exact hmax_val
  apply le_antisymm
  · refine csSup_le ⟨0, ?_⟩ fun t ht ↦ ?_
    · change 1 / 4 ≤ (κ : Measure (I × RPlus))
        (Set.Ici 0 ×ˢ { w : RPlus | (maxFunctional κ).val ≤ w.val })
      rw [hκ_eq, hsum_apply _ (measurableSet_Ici.prod (measurableSet_setOf_le_val _)), hquarter]
      exact ⟨jStar, ⟨unitInterval.nonneg',
        show (maxFunctional κ).val ≤ (z jStar).val from hmax_eq.le⟩⟩
    · change 1 / 4 ≤ (κ : Measure (I × RPlus))
        (Set.Ici t ×ˢ { w : RPlus | (maxFunctional κ).val ≤ w.val }) at ht
      rw [hκ_eq, hsum_apply _ (measurableSet_Ici.prod (measurableSet_setOf_le_val _)),
        hquarter] at ht
      rcases ht with ⟨j, ht1, ht2⟩
      have hjeq : z j = maxFin hn z :=
        le_antisymm (le_maxFin hn z j) (by
          rw [← apply_argmaxFinIdx hn z]
          change (z jStar).val ≤ (z j).val
          rwa [← hmax_eq])
      have hidx := argmaxFinIdx_eq_of_injective hn hz hjeq
      rw [← hidx] at ht1
      exact ht1
  · by_cases h0 : y jStar = 0
    · rw [h0]; exact unitInterval.nonneg'
    · rw [le_argmaxFunctional_iff κ (pos_iff_ne_zero.mpr h0), hκ_eq,
        hsum_apply _ (measurableSet_Ici.prod (measurableSet_setOf_le_val _)), hquarter]
      exact ⟨jStar, ⟨le_rfl, show (maxFunctional κ).val ≤ (z jStar).val from hmax_eq.le⟩⟩

/-- **Finite-intensity Proposition 4 (`\label{prop1}` repair)**: when $\gamma$ is finite and
non-atomic with $m = \gamma(\mathbb{R}_+) > 0$, the distribution of $A(\zeta)$ is the mixture
$e^{-m} \delta_0 + (1 - e^{-m}) \mu$ (`main.tex:324-347`). -/
theorem law_argmaxFunctional_of_finite (μ : ProbabilityMeasure I) (γ : LocallyFiniteMeasure RPlus)
    (hγ_pos : 0 < (γ : Measure RPlus) Set.univ) (hγ_fin : (γ : Measure RPlus) Set.univ < ∞)
    (hγ_atomless : NullSingletonClass (γ : Measure RPlus)) :
    ((poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus))).map
        argmaxFunctional) =
      ENNReal.ofReal (Real.exp (-((γ : Measure RPlus) Set.univ).toReal)) • Measure.dirac 0 +
        ENNReal.ofReal (1 - Real.exp (-((γ : Measure RPlus) Set.univ).toReal)) •
          (μ : Measure I) := by
  let Λ : Measure (I × RPlus) := (limitIntensityMeasure μ γ : Measure (I × RPlus))
  have hΛ_eq : Λ = (μ : Measure I).prod (γ : Measure RPlus) := coe_limitIntensityMeasure μ γ
  have hΛ_univ : Λ Set.univ = (γ : Measure RPlus) Set.univ := by
    rw [hΛ_eq, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
  have hΛ_fin : IsFiniteMeasure Λ := ⟨by rw [hΛ_univ]; exact hγ_fin⟩
  let m : ℝ≥0 := ((γ : Measure RPlus) Set.univ).toNNReal
  have hm_real : (m : ℝ) = ((γ : Measure RPlus) Set.univ).toReal := rfl
  let γ₁ : Measure RPlus := ((γ : Measure RPlus) Set.univ)⁻¹ • (γ : Measure RPlus)
  have hγ₁_prob : IsProbabilityMeasure γ₁ := by
    constructor
    dsimp only [γ₁]
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hγ_pos.ne' hγ_fin.ne]
  have hγ₁_atomless : NullSingletonClass γ₁ := ⟨fun y ↦ by
    dsimp only [γ₁]
    rw [smul_apply, smul_eq_mul, hγ_atomless.measure_singleton, mul_zero]⟩
  have hΛ_smul : (Λ Set.univ)⁻¹ • Λ = (μ : Measure I).prod γ₁ := by
    dsimp only [γ₁]
    rw [hΛ_univ, hΛ_eq, Measure.prod_smul_right]
  have hpoi_fin :
      Λ.poissonLaw = TauCeti.Probability.finitePoissonLaw m ((μ : Measure I).prod γ₁) := by
    have hprm_fin : TauCeti.Probability.IsPoissonRandomMeasure Λ.finitePoissonLawOf id Λ :=
      TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
        fun f hf ↦ Measure.laplaceFunctional_finitePoissonLawOf Λ hf
    rw [← hprm_fin.map_eq_poissonLaw, Measure.map_id, Measure.finitePoissonLawOf_def, hΛ_smul,
      show (Λ Set.univ).toNNReal = m from by rw [hΛ_univ]]
  ext B hB
  rw [Measure.map_apply measurable_argmaxFunctional hB, toMeasure_poissonPointProcessLaw μ γ,
    Measure.map_apply measurable_toLocallyFiniteMeasureMeasurable
      (measurable_argmaxFunctional hB),
    hpoi_fin]
  let g : Measure (I × RPlus) → ℝ≥0∞ :=
    fun ξ ↦ B.indicator 1 (argmaxFunctional (toLocallyFiniteMeasureMeasurable ξ))
  have hg_meas : Measurable g :=
    (measurable_one.indicator hB).comp
      (measurable_argmaxFunctional.comp measurable_toLocallyFiniteMeasureMeasurable)
  rw [← lintegral_indicator_one
    (measurable_toLocallyFiniteMeasureMeasurable (measurable_argmaxFunctional hB))]
  have hind_eq :
      (toLocallyFiniteMeasureMeasurable ⁻¹' (argmaxFunctional ⁻¹' B)).indicator 1 = g := by
    ext ξ
    by_cases hξ : argmaxFunctional (toLocallyFiniteMeasureMeasurable ξ) ∈ B <;> simp [g, hξ]
  rw [hind_eq, TauCeti.Probability.lintegral_finitePoissonLaw m ((μ : Measure I).prod γ₁) hg_meas]
  have hinner_eval (n : ℕ) :
      (∫⁻ p : ℕ → I × RPlus,
          g (∑ i ∈ Finset.range n, Measure.dirac (p i))
          ∂Measure.infinitePi (fun _ : ℕ ↦ (μ : Measure I).prod γ₁)) =
        if n = 0 then Measure.dirac (0 : I) B else (μ : Measure I) B := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [↓reduceIte, Finset.range_zero, Finset.sum_empty]
      have hzero : toLocallyFiniteMeasureMeasurable (0 : Measure (I × RPlus)) = 0 := by
        apply LocallyFiniteMeasure.toMeasure_injective
        rw [LocallyFiniteMeasure.toMeasure_zero]
        exact toMeasure_toLocallyFiniteMeasureMeasurable_of_isLocallyFinite
          (ξ := (0 : Measure (I × RPlus))) inferInstance
      simp only [g, hzero, argmaxFunctional_zero, lintegral_const, measure_univ, mul_one,
        Measure.dirac_apply' _ hB]
    · simp only [hn.ne', ↓reduceIte]
      have hfin_eq (p : ℕ → I × RPlus) :
          ∑ i ∈ Finset.range n, Measure.dirac (p i) =
            ∑ j : Fin n, Measure.dirac (p j.1) :=
        (Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (p i)) n).symm
      simp_rw [hfin_eq]
      let res : (ℕ → I × RPlus) → (Fin n → I × RPlus) := fun p j ↦ p j.1
      have hres_meas : Measurable res := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
      have hres_map : (Measure.infinitePi (fun _ : ℕ ↦ (μ : Measure I).prod γ₁)).map res =
          Measure.pi (fun _ : Fin n ↦ (μ : Measure I).prod γ₁) := by
        rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
      have hg_fin : Measurable (fun q : Fin n → I × RPlus ↦
          g (∑ j : Fin n, Measure.dirac (q j))) := by
        refine hg_meas.comp (Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_)
        exact Measure.measurable_dirac.comp (measurable_pi_apply j)
      have hl1 :
          (∫⁻ p : ℕ → I × RPlus, g (∑ j : Fin n, Measure.dirac (p j.1))
            ∂Measure.infinitePi (fun _ : ℕ ↦ (μ : Measure I).prod γ₁)) =
          ∫⁻ q : Fin n → I × RPlus, g (∑ j : Fin n, Measure.dirac (q j))
            ∂Measure.pi (fun _ : Fin n ↦ (μ : Measure I).prod γ₁) := by
        rw [← hres_map, lintegral_map hg_fin hres_meas]
      rw [hl1, ← map_pi_prod_eq_pi (μ : Measure I) γ₁ n]
      let zip : (Fin n → I) × (Fin n → RPlus) → (Fin n → I × RPlus) :=
        fun p j ↦ (p.1 j, p.2 j)
      have hzip_meas : Measurable zip := measurable_pi_iff.mpr fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)
      rw [lintegral_map hg_fin hzip_meas]
      rw [lintegral_prod_symm (fun p : (Fin n → I) × (Fin n → RPlus) ↦
        g (∑ j : Fin n, Measure.dirac (zip p j))) (hg_fin.comp hzip_meas).aemeasurable]
      have hae_inj : ∀ᵐ z ∂Measure.pi (fun _ : Fin n ↦ γ₁), Injective z := by
        have hind_z : iIndepFun (fun (j : Fin n) (z : Fin n → RPlus) ↦ z j)
            (Measure.pi fun _ : Fin n ↦ γ₁) :=
          iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
        refine ae_injective_of_iIndepFun_nullSingleton (fun j ↦ measurable_pi_apply j) hind_z
          fun j ↦ ?_
        rw [(measurePreserving_eval (fun _ : Fin n ↦ γ₁) j).map_eq]
        exact hγ₁_atomless
      have hconst_z : ∀ᵐ z ∂Measure.pi (fun _ : Fin n ↦ γ₁),
          (∫⁻ y : Fin n → I,
              g (∑ j : Fin n, Measure.dirac (y j, z j)) ∂Measure.pi (fun _ : Fin n ↦ μ)) =
            (μ : Measure I) B := by
        filter_upwards [hae_inj] with z hz
        have heq_y (y : Fin n → I) :
            g (∑ j : Fin n, Measure.dirac (y j, z j)) =
              B.indicator 1 (y (argmaxFinIdx hn z)) := by
          dsimp only [g]
          rw [argmaxFunctional_finset_sum_dirac hn y hz]
        simp_rw [heq_y]
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ (μ : Measure I)) (argmaxFinIdx hn z)
        rw [← lintegral_map (measurable_one.indicator hB) (measurable_pi_apply (argmaxFinIdx hn z)),
          hmp.map_eq, lintegral_indicator_one hB]
      rw [lintegral_congr_ae hconst_z, lintegral_const, measure_univ, mul_one]
  simp_rw [hinner_eval]
  have hsplit : (∫⁻ n : ℕ, if n = 0 then Measure.dirac (0 : I) B else (μ : Measure I) B
      ∂ProbabilityTheory.poissonMeasure m) =
      (ProbabilityTheory.poissonMeasure m) {0} * Measure.dirac (0 : I) B +
        (ProbabilityTheory.poissonMeasure m) ({0}ᶜ) * (μ : Measure I) B := by
    have hm0 : MeasurableSet ({0} : Set ℕ) := measurableSet_singleton 0
    rw [← lintegral_add_compl _ hm0, Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_of_countable _)]
    simp only [↓reduceIte, smul_eq_mul]
    have hcomp : ∫⁻ n in ({0} : Set ℕ)ᶜ,
        (if n = 0 then Measure.dirac (0 : I) B else (μ : Measure I) B)
        ∂ProbabilityTheory.poissonMeasure m =
        (ProbabilityTheory.poissonMeasure m) ({0}ᶜ) * (μ : Measure I) B := by
      have hcongr :
          Set.EqOn (fun n : ℕ ↦ if n = 0 then Measure.dirac (0 : I) B else (μ : Measure I) B)
            (fun _ ↦ (μ : Measure I) B) ({0}ᶜ) := fun n hn ↦ by
        simp [Set.mem_compl_iff, Set.mem_singleton_iff] at hn; simp [hn]
      rw [setLIntegral_congr_fun hm0.compl hcongr, setLIntegral_const, mul_comm]
    rw [hcomp]
  have hp0 : (ProbabilityTheory.poissonMeasure m) {0} =
      ENNReal.ofReal (Real.exp (-((γ : Measure RPlus) Set.univ).toReal)) := by
    rw [poissonMeasure_singleton m 0, hm_real]; simp
  have hp_compl : (ProbabilityTheory.poissonMeasure m) ({0}ᶜ) =
      ENNReal.ofReal (1 - Real.exp (-((γ : Measure RPlus) Set.univ).toReal)) := by
    have hsum1 : (ProbabilityTheory.poissonMeasure m) {0} +
        (ProbabilityTheory.poissonMeasure m) ({0}ᶜ) = 1 := by
      rw [measure_add_measure_compl (measurableSet_singleton 0), measure_univ]
    have h1 := congrArg
      (fun x ↦ x - ENNReal.ofReal (Real.exp (-((γ : Measure RPlus) Set.univ).toReal)))
      hsum1
    rw [hp0, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top] at h1
    rw [h1, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  rw [hsplit, hp0, hp_compl]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- **Counterexample to the unguarded finite-$\gamma$ claim in Proposition 4**
(`main.tex:324-347`): taking Lebesgue measure $\mu$ on $[0, 1]$ and
finite non-atomic $\gamma$ supported on $[1, 2]$ ($m = 1$), we have
$\mathcal{L}(A(\zeta)) \ne \mu$ since $\mathbb{P}(A(\zeta) = 0) = e^{-1} > 0 = \mu(\{0\})$. -/
theorem exists_finite_law_argmaxFunctional_ne :
    ∃ (μ : ProbabilityMeasure I) (γ : LocallyFiniteMeasure RPlus),
      0 < (γ : Measure RPlus) Set.univ ∧ (γ : Measure RPlus) Set.univ < ∞ ∧
      NullSingletonClass (γ : Measure RPlus) ∧
      ((poissonPointProcessLaw μ γ).map argmaxFunctional : ProbabilityMeasure I) ≠ μ := by
  let μ₀_meas : Measure I := (volume : Measure ℝ).comap (Subtype.val : I → ℝ)
  have hemb : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hμ₀_prob : IsProbabilityMeasure μ₀_meas := by
    constructor
    rw [hemb.comap_apply]
    have himg : (Subtype.val : I → ℝ) '' Set.univ = Set.Icc (0 : ℝ) 1 := by
      ext x
      exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩⟩
    rw [himg, Real.volume_Icc]
    norm_num
  let μ₀ : ProbabilityMeasure I := ⟨μ₀_meas, hμ₀_prob⟩
  have hμ₀_zero : (μ₀ : Measure I) {(0 : I)} = 0 := by
    change μ₀_meas {(0 : I)} = 0
    rw [hemb.comap_apply, Set.image_singleton, Set.Icc.coe_zero, Real.volume_singleton]
  let g : ℝ → RPlus := fun x ↦ RPlus.invToRealEquiv.symm ⟨max x 0, le_max_right _ _⟩
  have hg_cont : Continuous g :=
    RPlus.invToRealEquiv.symm.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)
  let γ₀_meas : Measure RPlus := (volume.restrict (Set.Icc (1 : ℝ) 2)).map g
  have hγ₀_univ : γ₀_meas Set.univ = 1 := by
    rw [Measure.map_apply hg_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num
  have hγ₀_fin : IsFiniteMeasure γ₀_meas := ⟨by rw [hγ₀_univ]; exact ENNReal.one_lt_top⟩
  let γ₀ : LocallyFiniteMeasure RPlus := ⟨γ₀_meas, inferInstance⟩
  have hγ₀_pos : 0 < (γ₀ : Measure RPlus) Set.univ := by
    change 0 < γ₀_meas Set.univ; rw [hγ₀_univ]; exact zero_lt_one
  have hγ₀_lt_top : (γ₀ : Measure RPlus) Set.univ < ∞ := by
    change γ₀_meas Set.univ < ∞; rw [hγ₀_univ]; exact ENNReal.one_lt_top
  have hγ₀_atomless : NullSingletonClass (γ₀ : Measure RPlus) := ⟨fun y ↦ by
    change γ₀_meas {y} = 0
    rw [Measure.map_apply hg_cont.measurable (measurableSet_singleton y),
      Measure.restrict_apply (hg_cont.measurable (measurableSet_singleton y))]
    have hsub : g ⁻¹' {y} ∩ Set.Icc (1 : ℝ) 2 ⊆ {(RPlus.invToRealEquiv y : ℝ)} := by
      intro x ⟨hx_g, hx_icc⟩
      have heq : (⟨max x 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ)) = RPlus.invToRealEquiv y := by
        simpa [g] using congrArg RPlus.invToRealEquiv hx_g
      have hmax : max x 0 = (RPlus.invToRealEquiv y : ℝ) := congrArg Subtype.val heq
      rw [max_eq_left (le_trans zero_le_one hx_icc.1)] at hmax
      simp [hmax]
    exact measure_mono_null hsub Real.volume_singleton⟩
  refine ⟨μ₀, γ₀, hγ₀_pos, hγ₀_lt_top, hγ₀_atomless, fun heq ↦ ?_⟩
  have hlaw := law_argmaxFunctional_of_finite μ₀ γ₀ hγ₀_pos hγ₀_lt_top hγ₀_atomless
  have hmeas_eq :
      ((poissonPointProcessLaw μ₀ γ₀ : Measure (LocallyFiniteMeasure (I × RPlus))).map
          argmaxFunctional) {(0 : I)} =
        (μ₀ : Measure I) {(0 : I)} := by
    rw [← ProbabilityMeasure.toMeasure_map (poissonPointProcessLaw μ₀ γ₀), heq]
  rw [hlaw, hμ₀_zero] at hmeas_eq
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton (0 : I)),
    Set.indicator_of_mem (Set.mem_singleton (0 : I)), Pi.one_apply, mul_one, hμ₀_zero, mul_zero,
    add_zero] at hmeas_eq
  have hpos_exp :
      (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-((γ₀ : Measure RPlus) Set.univ).toReal)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  rw [hmeas_eq] at hpos_exp
  exact lt_irrefl 0 hpos_exp

/-- **Proposition 4** (`\label{prop1}`, `main.tex:324-354`): for any
`μ : ProbabilityMeasure I` and non-atomic `γ : LocallyFiniteMeasure RPlus` with
$\gamma(\mathbb{R}_+) = \infty$, the distribution of $A(\zeta)$ coincides with $\mu$. -/
theorem law_argmaxFunctional_eq (μ : ProbabilityMeasure I) (γ : LocallyFiniteMeasure RPlus)
    (hγ_atomless : NullSingletonClass (γ : Measure RPlus))
    (hγ_inf : (γ : Measure RPlus) Set.univ = ∞) :
    (poissonPointProcessLaw μ γ).map argmaxFunctional = μ := by
  let P_poi : Measure (LocallyFiniteMeasure (I × RPlus)) :=
    (poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus)))
  let Λ : Measure (I × RPlus) := (limitIntensityMeasure μ γ : Measure (I × RPlus))
  have hΛ_eq : Λ = (μ : Measure I).prod (γ : Measure RPlus) := coe_limitIntensityMeasure μ γ
  let T : ℕ → Set RPlus := fun n ↦ tailSet (1 / ((n : ℝ) + 1)) (by positivity)
  have hT_meas (n : ℕ) : MeasurableSet (T n) := measurableSet_tailSet _
  have hT_mono : Monotone T := fun m n hmn y hy ↦ by
    rw [mem_tailSet] at hy ⊢
    exact (ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn))).trans hy
  have hT_union : (⋃ n : ℕ, T n) = Set.univ := by
    ext y; simp only [mem_iUnion, mem_univ, iff_true, T, mem_tailSet]
    by_cases htop : y.val = ⊤
    · exact ⟨0, by rw [htop]; exact le_top⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos y.pos.ne' htop)
      exact ⟨n, by rw [← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal hn.le⟩
  have hγT_tend : Tendsto (fun n ↦ (γ : Measure RPlus) (T n)) atTop (𝓝 ∞) := by
    rw [← hγ_inf, ← hT_union]
    exact tendsto_measure_iUnion_atTop hT_mono
  have hγT_fin (n : ℕ) : (γ : Measure RPlus) (T n) < ∞ := (isCompact_tailSet _).measure_lt_top
  have hγT_pos : ∀ᶠ n : ℕ in atTop, 0 < (γ : Measure RPlus) (T n) :=
    hγT_tend.eventually_const_lt ENNReal.zero_lt_top
  have hγT_real_top : Tendsto (fun n ↦ ((γ : Measure RPlus) (T n)).toReal) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (hγT_tend.eventually_const_lt (ENNReal.ofReal_lt_top (r := max B 0)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    have h1 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (hγT_fin n).ne).mpr hlt.le
    rw [ENNReal.toReal_ofReal (le_max_right B 0)] at h1
    exact (le_max_left B 0).trans h1
  have hexp_zero :
      Tendsto (fun n ↦ Real.exp (-((γ : Measure RPlus) (T n)).toReal)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hγT_real_top)
  let W : ℕ → Set (I × RPlus) := fun n ↦ (Set.univ : Set I) ×ˢ T n
  have hW_meas (n : ℕ) : MeasurableSet (W n) := MeasurableSet.univ.prod (hT_meas n)
  let γn : ℕ → LocallyFiniteMeasure RPlus := fun n ↦
    ⟨(γ : Measure RPlus).restrict (T n), by
      have : IsFiniteMeasure ((γ : Measure RPlus).restrict (T n)) :=
        isFiniteMeasure_restrict.mpr (hγT_fin n).ne
      infer_instance⟩
  let res : ℕ → LocallyFiniteMeasure (I × RPlus) → LocallyFiniteMeasure (I × RPlus) := fun n κ ↦
    toLocallyFiniteMeasureMeasurable ((κ : Measure (I × RPlus)).restrict (W n))
  have hres_coe (n : ℕ) (κ : LocallyFiniteMeasure (I × RPlus)) :
      (res n κ : Measure (I × RPlus)) = (κ : Measure (I × RPlus)).restrict (W n) := by
    have hfin_rest : IsFiniteMeasure ((κ : Measure (I × RPlus)).restrict (W n)) :=
      isFiniteMeasure_restrict.mpr
        (IsCompact.prod isCompact_univ (isCompact_tailSet _)).measure_lt_top.ne
    exact toMeasure_toLocallyFiniteMeasureMeasurable_of_isLocallyFinite inferInstance
  have hres_meas (n : ℕ) : Measurable (res n) := by
    refine measurable_toLocallyFiniteMeasureMeasurable.comp
      ((Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_).comp
        LocallyFiniteMeasure.measurable_toMeasure)
    simpa [Measure.restrict_apply hs] using
      (Measure.measurable_coe (hs.inter (hW_meas n))).comp measurable_id
  have hmap_res (n : ℕ) :
      P_poi.map (res n) =
        (poissonPointProcessLaw μ (γn n) : Measure (LocallyFiniteMeasure (I × RPlus))) := by
    have h1 : P_poi = Λ.poissonLaw.map toLocallyFiniteMeasureMeasurable :=
      toMeasure_poissonPointProcessLaw μ γ
    have hae_lf : ∀ᵐ ξ ∂Λ.poissonLaw, IsLocallyFiniteMeasure ξ :=
      (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ).ae_isLocallyFiniteMeasure
    have hcongr : (res n ∘ toLocallyFiniteMeasureMeasurable) =ᵐ[Λ.poissonLaw]
        (toLocallyFiniteMeasureMeasurable ∘ fun ξ : Measure (I × RPlus) ↦ ξ.restrict (W n)) := by
      filter_upwards [hae_lf] with ξ hξ
      dsimp only [Function.comp_apply, res]
      rw [toMeasure_toLocallyFiniteMeasureMeasurable_of_isLocallyFinite hξ]
    have hrest_meas : Measurable (fun ξ : Measure (I × RPlus) ↦ ξ.restrict (W n)) :=
      Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        simpa [Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter (hW_meas n))
    have hΛ_rest : Λ.restrict (W n) = (limitIntensityMeasure μ (γn n) : Measure (I × RPlus)) := by
      rw [hΛ_eq, coe_limitIntensityMeasure, ← Measure.prod_restrict, Measure.restrict_univ]
      rfl
    have hpoi_congr : ∀ {ν₁ ν₂ : Measure (I × RPlus)} [SigmaFinite ν₁] [SigmaFinite ν₂],
        ν₁ = ν₂ → ν₁.poissonLaw = ν₂.poissonLaw := by
      rintro ν₁ ν₂ h₁ h₂ rfl
      congr 1
    have hmap_rest :
        Λ.poissonLaw.map (fun ξ : Measure (I × RPlus) ↦ ξ.restrict (W n)) =
          (Λ.restrict (W n)).poissonLaw :=
      ((TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ).restrict
        (hW_meas n)).map_eq_poissonLaw
    rw [h1, Measure.map_map (hres_meas n) measurable_toLocallyFiniteMeasureMeasurable,
      Measure.map_congr hcongr,
      ← Measure.map_map measurable_toLocallyFiniteMeasureMeasurable hrest_meas,
      hmap_rest,
      hpoi_congr hΛ_rest, toMeasure_poissonPointProcessLaw μ (γn n)]
  have hres_eq_eventually :
      ∀ᵐ κ ∂P_poi, ∃ N : ℕ, ∀ n ≥ N, argmaxFunctional (res n κ) = argmaxFunctional κ := by
    filter_upwards [ae_isSimpleDistinctValueConfig_poissonPointProcessLaw μ γ hγ_atomless hγ_inf]
      with κ hκ
    have hpos_mv : 0 < maxVal κ := hκ.maxVal_pos
    have hne_top : (maxFunctional κ).val ≠ ⊤ := hκ.maxFunctional_ne_top
    have hmax_val : (maxFunctional κ).val = maxVal κ := by
      rw [maxFunctional_of_pos hpos_mv]
    have hr_pos : 0 < (maxFunctional κ).val.toReal :=
      ENNReal.toReal_pos (by rw [hmax_val]; exact hpos_mv.ne') hne_top
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hinv_le : 1 / ((n : ℝ) + 1) ≤ (maxFunctional κ).val.toReal :=
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le
    have hof_le : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ (maxFunctional κ).val := by
      rw [← ENNReal.ofReal_toReal hne_top]; exact ENNReal.ofReal_le_ofReal hinv_le
    have hsub_W (t : I) {v : ℝ≥0∞} (hv : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ v) :
        Set.Ici t ×ˢ { y : RPlus | v ≤ y.val } ⊆ W n := fun p hp ↦
      ⟨trivial, hv.trans hp.2⟩
    have hmeas_eq (t : I) {v : ℝ≥0∞} (hv : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ v) :
        (res n κ : Measure (I × RPlus)) (Set.Ici t ×ˢ { y : RPlus | v ≤ y.val }) =
          (κ : Measure (I × RPlus)) (Set.Ici t ×ˢ { y : RPlus | v ≤ y.val }) := by
      rw [hres_coe n κ,
        Measure.restrict_apply (measurableSet_Ici.prod (measurableSet_setOf_le_val v)),
        Set.inter_eq_left.mpr (hsub_W t hv)]
    have hmaxVal_res : maxVal (res n κ) = maxVal κ := by
      apply le_antisymm
      · refine sSup_le fun v ⟨hv, hge⟩ ↦ ?_
        refine le_sSup ⟨hv, hge.trans ?_⟩
        rw [hres_coe n κ]
        exact Measure.restrict_le_self _
      · rw [le_maxVal_iff (res n κ) hpos_mv]
        have huniv_eq : (Set.univ : Set I) = Set.Ici (0 : I) := by ext x; simp
        rw [huniv_eq, hmeas_eq 0 (by rwa [← hmax_val]), ← huniv_eq, ← le_maxVal_iff κ hpos_mv]
    have hmax_res : maxFunctional (res n κ) = maxFunctional κ := by
      rw [maxFunctional_of_pos (by rw [hmaxVal_res]; exact hpos_mv),
        maxFunctional_of_pos hpos_mv]
      ext1; exact hmaxVal_res
    rw [argmaxFunctional_def, argmaxFunctional_def, hmax_res]
    congr 1; ext t
    change 1 / 4 ≤ (res n κ : Measure (I × RPlus))
        (Set.Ici t ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val }) ↔
      1 / 4 ≤ (κ : Measure (I × RPlus))
        (Set.Ici t ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val })
    rw [hmeas_eq t hof_le]
  let Good : ℕ → Set (LocallyFiniteMeasure (I × RPlus)) := fun N ↦
    { κ | ∀ n ≥ N, argmaxFunctional (res n κ) = argmaxFunctional κ }
  have hGood_anti : Antitone (fun N ↦ (Good N)ᶜ) := fun N₁ N₂ hN κ hnot hok ↦
    hnot fun n hn ↦ hok n (hN.trans hn)
  have hGood_meas (N : ℕ) : MeasurableSet (Good N) := by
    have heq : Good N = ⋂ (n : ℕ) (_ : N ≤ n),
        { κ | argmaxFunctional (res n κ) = argmaxFunctional κ } := by
      ext κ; simp [Good]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact isClosed_diagonal.measurableSet.preimage
      ((measurable_argmaxFunctional.comp (hres_meas n)).prodMk measurable_argmaxFunctional)
  have hGood_compl_tend : Tendsto (fun N ↦ P_poi (Good N)ᶜ) atTop (𝓝 0) := by
    have hinter : (⋂ N : ℕ, (Good N)ᶜ) = (⋃ N : ℕ, Good N)ᶜ := by ext κ; simp
    have h0 : P_poi (⋃ N : ℕ, Good N)ᶜ = 0 :=
      ae_iff.mp (hres_eq_eventually.mono fun κ hκ ↦ Set.mem_iUnion.mpr hκ)
    rw [← h0, ← hinter]
    exact tendsto_measure_iInter_atTop (fun N ↦ (hGood_meas N).compl.nullMeasurableSet)
      hGood_anti ⟨0, measure_ne_top P_poi _⟩
  have hGood_compl_real_tend : Tendsto (fun N ↦ (P_poi (Good N)ᶜ).toReal) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hGood_compl_tend
    rw [ENNReal.toReal_zero] at h1
    exact h1
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map (poissonPointProcessLaw μ γ)]
  ext B hB
  rw [Measure.map_apply measurable_argmaxFunctional hB]
  have hfin_lhs : P_poi (argmaxFunctional ⁻¹' B) ≠ ⊤ := measure_ne_top P_poi _
  have hfin_rhs : (μ : Measure I) B ≠ ⊤ := measure_ne_top (μ : Measure I) _
  rw [← ENNReal.ofReal_toReal hfin_lhs, ← ENNReal.ofReal_toReal hfin_rhs]
  congr 1
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hGood_compl_real_tend.eventually_lt_const (half_pos hε))
  have hmix_tend : Tendsto (fun n ↦
      Real.exp (-((γ : Measure RPlus) (T n)).toReal) * (Measure.dirac (0 : I) B).toReal +
        (1 - Real.exp (-((γ : Measure RPlus) (T n)).toReal)) * ((μ : Measure I) B).toReal)
      atTop (𝓝 ((μ : Measure I) B).toReal) := by
    have h1 := ((hexp_zero.mul_const (Measure.dirac (0 : I) B).toReal).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero).mul_const ((μ : Measure I) B).toReal))
    simpa using h1
  obtain ⟨n, hnN, hn_pos, hn_close⟩ :=
    ((eventually_ge_atTop N).and
      (hγT_pos.and ((hmix_tend.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).and
        ((tendsto_const_nhds (x := ((μ : Measure I) B).toReal - ε / 2)).eventually_lt hmix_tend
          (sub_lt_self _ (half_pos hε)))))).exists
  have hγn_univ_eq : (γn n : Measure RPlus) Set.univ = (γ : Measure RPlus) (T n) := by
    change ((γ : Measure RPlus).restrict (T n)) Set.univ = _
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hn_pos' : 0 < (γn n : Measure RPlus) Set.univ := by rwa [hγn_univ_eq]
  have hn_fin' : (γn n : Measure RPlus) Set.univ < ∞ := by
    rw [hγn_univ_eq]
    exact hγT_fin n
  have hn_atom' : NullSingletonClass (γn n : Measure RPlus) := ⟨fun y ↦ by
    change ((γ : Measure RPlus).restrict (T n)) {y} = 0
    rw [Measure.restrict_apply (measurableSet_singleton y)]
    exact measure_mono_null Set.inter_subset_left (hγ_atomless.measure_singleton y)⟩
  have hN_real : (P_poi (Good N)ᶜ).toReal < ε / 2 := hN N le_rfl
  have hlaw_n := law_argmaxFunctional_of_finite μ (γn n) hn_pos' hn_fin' hn_atom'
  have hPn_eq : P_poi ((argmaxFunctional ∘ res n) ⁻¹' B) =
      ((poissonPointProcessLaw μ (γn n) : Measure (LocallyFiniteMeasure (I × RPlus))).map
        argmaxFunctional) B := by
    rw [← hmap_res n, Measure.map_map measurable_argmaxFunctional (hres_meas n),
      Measure.map_apply (measurable_argmaxFunctional.comp (hres_meas n)) hB]
  have hγn_univ :
      ((γn n : Measure RPlus) Set.univ).toReal = ((γ : Measure RPlus) (T n)).toReal :=
    congrArg ENNReal.toReal hγn_univ_eq
  have hPn_real : (P_poi ((argmaxFunctional ∘ res n) ⁻¹' B)).toReal =
      Real.exp (-((γ : Measure RPlus) (T n)).toReal) * (Measure.dirac (0 : I) B).toReal +
        (1 - Real.exp (-((γ : Measure RPlus) (T n)).toReal)) * ((μ : Measure I) B).toReal := by
    rw [hPn_eq, hlaw_n, hγn_univ]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr ENNReal.toReal_nonneg)))]
  have hGood_eq :
      Good N ∩ (argmaxFunctional ⁻¹' B) = Good N ∩ ((argmaxFunctional ∘ res n) ⁻¹' B) := by
    ext κ
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply]
    exact ⟨fun ⟨hκ, hBκ⟩ ↦ ⟨hκ, by rwa [hκ n hnN]⟩, fun ⟨hκ, hBκ⟩ ↦ ⟨hκ, by rwa [← hκ n hnN]⟩⟩
  have hle1 : P_poi (argmaxFunctional ⁻¹' B) ≤
      P_poi ((argmaxFunctional ∘ res n) ⁻¹' B) + P_poi (Good N)ᶜ := by
    calc P_poi (argmaxFunctional ⁻¹' B)
        ≤ P_poi (Good N ∩ argmaxFunctional ⁻¹' B ∪ (Good N)ᶜ) :=
          measure_mono fun κ hκ ↦ by
            by_cases hg : κ ∈ Good N
            · exact Or.inl ⟨hg, hκ⟩
            · exact Or.inr hg
      _ ≤ P_poi (Good N ∩ argmaxFunctional ⁻¹' B) + P_poi (Good N)ᶜ := measure_union_le _ _
      _ = P_poi (Good N ∩ (argmaxFunctional ∘ res n) ⁻¹' B) + P_poi (Good N)ᶜ := by rw [hGood_eq]
      _ ≤ P_poi ((argmaxFunctional ∘ res n) ⁻¹' B) + P_poi (Good N)ᶜ :=
          add_le_add (measure_mono Set.inter_subset_right) le_rfl
  have hle2 : P_poi ((argmaxFunctional ∘ res n) ⁻¹' B) ≤
      P_poi (argmaxFunctional ⁻¹' B) + P_poi (Good N)ᶜ := by
    calc P_poi ((argmaxFunctional ∘ res n) ⁻¹' B)
        ≤ P_poi (Good N ∩ (argmaxFunctional ∘ res n) ⁻¹' B ∪ (Good N)ᶜ) :=
          measure_mono fun κ hκ ↦ by
            by_cases hg : κ ∈ Good N
            · exact Or.inl ⟨hg, hκ⟩
            · exact Or.inr hg
      _ ≤ P_poi (Good N ∩ (argmaxFunctional ∘ res n) ⁻¹' B) + P_poi (Good N)ᶜ :=
          measure_union_le _ _
      _ = P_poi (Good N ∩ argmaxFunctional ⁻¹' B) + P_poi (Good N)ᶜ := by rw [← hGood_eq]
      _ ≤ P_poi (argmaxFunctional ⁻¹' B) + P_poi (Good N)ᶜ :=
          add_le_add (measure_mono Set.inter_subset_right) le_rfl
  have hfin_n : P_poi ((argmaxFunctional ∘ res n) ⁻¹' B) ≠ ⊤ := measure_ne_top P_poi _
  have hfin_c : P_poi (Good N)ᶜ ≠ ⊤ := measure_ne_top P_poi _
  have hr1 : (P_poi (argmaxFunctional ⁻¹' B)).toReal ≤
      (P_poi ((argmaxFunctional ∘ res n) ⁻¹' B)).toReal + (P_poi (Good N)ᶜ).toReal := by
    rw [← ENNReal.toReal_add hfin_n hfin_c]
    exact (ENNReal.toReal_le_toReal hfin_lhs (ENNReal.add_ne_top.mpr ⟨hfin_n, hfin_c⟩)).mpr hle1
  have hr2 : (P_poi ((argmaxFunctional ∘ res n) ⁻¹' B)).toReal ≤
      (P_poi (argmaxFunctional ⁻¹' B)).toReal + (P_poi (Good N)ᶜ).toReal := by
    rw [← ENNReal.toReal_add hfin_lhs hfin_c]
    exact (ENNReal.toReal_le_toReal hfin_n (ENNReal.add_ne_top.mpr ⟨hfin_lhs, hfin_c⟩)).mpr hle2
  rw [Real.dist_eq, abs_le]
  rw [← hPn_real] at hn_close
  exact ⟨by linarith [hn_close.1, hn_close.2], by linarith [hn_close.1, hn_close.2]⟩

end Proposition3

end Papers.arxiv_2503_02473
