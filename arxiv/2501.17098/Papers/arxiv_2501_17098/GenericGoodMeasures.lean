module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2501_17098.GoodMeasures
public import Papers.arxiv_2501_17098.GoodMeasureHelpers
public import Papers.arxiv_2501_17098.Ultrahomogeneous
public import Papers.arxiv_2501_17098.FraisseMeasure

import PaperLib.MeasureTheory.Constructions.Basic
import PaperLib.SetTheory.Descriptive.CantorEngelking
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete

/-!
# Descriptive Complexity and Generic Orbits in `Full(V)`

This module formalizes **Proposition 3.7** (`\label{pro:PN-generic-measure}`) of Section 3 of
Doucha, Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`):

1. **Weak* characterization on clopen sets**: `continuous_clopenMeas` and
   `tendsto_iff_forall_clopen_tendsto`, showing weak* convergence in
   `ProbabilityMeasure (ℕ → Bool)` is equivalent to convergence of `clopenMeas · U` for every
   clopen `U`.
2. **Space `Full(V)` and its strong topology**: `FullValuesSet V` and `strongFullTopology V`
   (the topology of pointwise convergence on clopen sets with respect to the discrete topology on
   `V`), together with the strong neighborhood basis `strongBasisSet ν P`.
3. **Proposition 3.7(a)**: `polishSpace_strongFullTopology` and `strongFullTopology_le_induced`
   (the strong topology on `Full(V)` is Polish and finer than the weak* topology).
4. **Proposition 3.7(b)**: `isFSigmaDelta_fullValuesSet` (`Full(V)` is $\mathbf{F}_{\sigma\delta}$,
   i.e. `IsFSigmaDelta`, in `ProbabilityMeasure (ℕ → Bool)`).
5. **Proposition 3.7(c)–(d)**: for a good measure `μ` with `clopenValuesSet μ = V`, its
   `Homeo(2^ℕ)`-conjugacy class `homeoConjugacyClass μ` is $\mathbf{F}_{\sigma\delta}$ and dense
   in `Full(V)` for the weak* topology (`isFSigmaDelta_conjugacyClass_weakStar`,
   `dense_conjugacyClass_weakStar`), and is the unique dense $\mathbf{G}_\delta$ conjugacy class
   in `Full(V)` for the strong topology (`isGδ_conjugacyClass_strongFullTopology`,
   `dense_conjugacyClass_strongFullTopology`, `unique_dense_Gδ_orbit_strongFullTopology`).
-/

public section

namespace Papers.arxiv_2501_17098

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

section WeakStarClopens

private noncomputable def clopenIndicatorMap (U : TopologicalSpace.Clopens CantorSpace) :
    C(CantorSpace, ℝ) where
  toFun x := by classical exact if x ∈ (U : Set CantorSpace) then 1 else 0
  continuous_toFun := by
    classical
    refine Continuous.if (fun x hx ↦ ?_) continuous_const continuous_const
    have hx' : x ∈ frontier (U : Set CantorSpace) := hx
    rw [U.isClopen.frontier_eq] at hx'
    exact False.elim hx'

private lemma clopenIndicatorMap_apply (U : TopologicalSpace.Clopens CantorSpace)
    (x : CantorSpace) :
    clopenIndicatorMap U x = by classical exact if x ∈ (U : Set CantorSpace) then 1 else 0 :=
  rfl

private lemma integral_clopenIndicatorMap (ν : ProbabilityMeasure CantorSpace)
    (U : TopologicalSpace.Clopens CantorSpace) :
    ∫ x, clopenIndicatorMap U x ∂(ν : Measure CantorSpace) = clopenMeas ν U := by
  classical
  have hind : (fun x : CantorSpace ↦ clopenIndicatorMap U x) =
      (U : Set CantorSpace).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    simp [clopenIndicatorMap_apply, Set.indicator]
  rw [hind, integral_indicator U.isClopen.isClosed.measurableSet, setIntegral_const, smul_eq_mul,
    mul_one, Measure.real, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.coe_toReal]
  rfl

/-- Evaluation of `clopenMeas · U` is continuous in the weak* topology on
`ProbabilityMeasure CantorSpace`. -/
theorem continuous_clopenMeas (U : TopologicalSpace.Clopens CantorSpace) :
    Continuous (fun μ : ProbabilityMeasure CantorSpace ↦ clopenMeas μ U) := by
  have heq : (fun μ : ProbabilityMeasure CantorSpace ↦ clopenMeas μ U) =
      fun μ : ProbabilityMeasure CantorSpace ↦
        ∫ x, clopenIndicatorMap U x ∂(μ : Measure CantorSpace) :=
    funext fun μ ↦ (integral_clopenIndicatorMap μ U).symm
  rw [heq]
  exact ProbabilityMeasure.continuous_integral_continuousMap (clopenIndicatorMap U)

private lemma prefixClopen_subset_of_le {m n : ℕ} (hmn : m ≤ n)
    (s : ∀ _ : Finset.Iic n, Bool) :
    (prefixClopen n s : Set CantorSpace) ⊆
      (prefixClopen m (Preorder.frestrictLe₂ (π := fun _ ↦ Bool) hmn s) : Set CantorSpace) := by
  intro x hx
  rw [mem_prefixClopen_iff] at hx ⊢
  intro i
  exact hx ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans hmn)⟩

private lemma exists_prefixPartition_refines_finset
    (T : Finset (TopologicalSpace.Clopens CantorSpace)) :
    ∃ N : ℕ, ∀ U ∈ T, ∀ p : (prefixPartition N).cells,
      (p.1 : Set CantorSpace) ⊆ (U : Set CantorSpace) ∨
        Disjoint (p.1 : Set CantorSpace) (U : Set CantorSpace) := by
  classical
  have href : ∀ U : TopologicalSpace.Clopens CantorSpace,
      ∃ n : ℕ, ∀ p : (prefixPartition n).cells,
        (p.1 : Set CantorSpace) ⊆ (U : Set CantorSpace) ∨
          Disjoint (p.1 : Set CantorSpace) (U : Set CantorSpace) :=
    exists_prefixPartition_refines_clopen
  choose nU hnU using href
  let N := T.sup nU
  refine ⟨N, fun U hUT p ↦ ?_⟩
  obtain ⟨s, -, hps⟩ := Finset.mem_image.mp p.2
  rw [← hps]
  have hle : nU U ≤ N := Finset.le_sup (f := nU) hUT
  let s₀ : ∀ _ : Finset.Iic (nU U), Bool :=
    Preorder.frestrictLe₂ (π := fun _ ↦ Bool) hle s
  have hsub : (prefixClopen N s : Set CantorSpace) ⊆ (prefixClopen (nU U) s₀ : Set CantorSpace) :=
    prefixClopen_subset_of_le hle s
  rcases hnU U ⟨prefixClopen (nU U) s₀, Finset.mem_image.mpr ⟨s₀, Finset.mem_univ _, rfl⟩⟩ with
    h1 | h2
  · exact Or.inl (hsub.trans h1)
  · exact Or.inr (h2.mono_left hsub)

private lemma prefixClopen_subset_wordCylinder (m : ℕ) (x : CantorSpace) :
    (prefixClopen m (fun i ↦ x i.1) : Set CantorSpace) ⊆
      PiNat.wordCylinder (List.ofFn fun i : Fin m ↦ x i) := by
  intro z hz
  rw [mem_prefixClopen_iff] at hz
  rw [PiNat.mem_wordCylinder_iff]
  intro i hi
  rw [List.length_ofFn] at hi
  simp only [List.getElem_ofFn]
  exact hz ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt hi)⟩

/-- Weak* convergence of probability measures on `CantorSpace` holds if and only if the measures
of every clopen set converge. -/
theorem tendsto_iff_forall_clopen_tendsto {ι : Type*} {F : Filter ι}
    {μs : ι → ProbabilityMeasure CantorSpace} {μ : ProbabilityMeasure CantorSpace} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ U : TopologicalSpace.Clopens CantorSpace,
        Tendsto (fun i ↦ clopenMeas (μs i) U) F (𝓝 (clopenMeas μ U)) := by
  classical
  refine ⟨fun h U ↦ (continuous_clopenMeas U).continuousAt.tendsto.comp h, fun hcl ↦ ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 5
  have hδ : 0 < δ := by positivity
  have hcov_ball : ∀ x : CantorSpace,
      ∃ n : ℕ, (prefixClopen n (fun i ↦ x i.1) : Set CantorSpace) ⊆
        f ⁻¹' Metric.ball (f x) δ := by
    intro x
    have hopen : IsOpen (f ⁻¹' Metric.ball (f x) δ) :=
      Metric.isOpen_ball.preimage f.continuous
    obtain ⟨m, hcyl⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen hopen
      (Metric.mem_ball_self hδ)
    exact ⟨m, (prefixClopen_subset_wordCylinder m x).trans hcyl⟩
  choose nx hnx using hcov_ball
  have huniv_cov : (Set.univ : Set CantorSpace) ⊆
      ⋃ x : CantorSpace, (prefixClopen (nx x) (fun i ↦ x i.1) : Set CantorSpace) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, (mem_prefixClopen_iff (nx x) _ x).mpr fun _ ↦ rfl⟩
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : CantorSpace ↦ (prefixClopen (nx x) (fun i ↦ x i.1) : Set CantorSpace))
    (fun x ↦ (prefixClopen (nx x) _).isClopen.isOpen) huniv_cov
  let N : ℕ := S.sup nx
  have hy_ex : ∀ p : (prefixPartition N).cells,
      ∃ y : CantorSpace, y ∈ (p.1 : Set CantorSpace) :=
    fun p ↦ (prefixPartition N).nonempty_cells p.1 p.2
  choose y hy_mem using hy_ex
  have hcell_osc : ∀ (p : (prefixPartition N).cells) (z : CantorSpace),
      z ∈ (p.1 : Set CantorSpace) → |f z - f (y p)| < 2 * δ := by
    intro p z hzp
    obtain ⟨s, -, hps⟩ := Finset.mem_image.mp p.2
    have hyS : y p ∈ ⋃ x ∈ S, (prefixClopen (nx x) (fun i ↦ x i.1) : Set CantorSpace) :=
      hScov (mem_univ (y p))
    obtain ⟨x, hxS, hyx⟩ := mem_iUnion₂.mp hyS
    have hxN : nx x ≤ N := Finset.le_sup (f := nx) hxS
    have hrest_eq : Preorder.frestrictLe₂ (π := fun _ ↦ Bool) hxN s =
        fun i : Finset.Iic (nx x) ↦ x i.1 := by
      funext i
      have hys : y p ∈ (prefixClopen N s : Set CantorSpace) := hps.symm ▸ hy_mem p
      rw [mem_prefixClopen_iff] at hys hyx
      have hy_eq : (y p) i.1 = x i.1 := hyx i
      have hys_eq := hys ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans hxN)⟩
      exact hys_eq.symm.trans hy_eq
    have hp_sub : (p.1 : Set CantorSpace) ⊆
        (prefixClopen (nx x) (fun i ↦ x i.1) : Set CantorSpace) := by
      rw [← hps, ← hrest_eq]
      exact prefixClopen_subset_of_le hxN s
    have hz1 : |f z - f x| < δ := by
      simpa [Real.dist_eq] using hnx x (hp_sub hzp)
    have hy1 : |f (y p) - f x| < δ := by
      simpa [Real.dist_eq] using hnx x (hp_sub (hy_mem p))
    have htri := abs_sub_le (f z) (f x) (f (y p))
    rw [abs_sub_comm (f x) (f (y p))] at htri
    linarith
  let g : CantorSpace → ℝ :=
    fun z ↦ ∑ p : (prefixPartition N).cells, f (y p) * clopenIndicatorMap p.1 z
  have hg_cont : Continuous g :=
    continuous_finsetSum _ fun p _ ↦ continuous_const.mul (clopenIndicatorMap p.1).continuous
  have hdist_fg : ∀ z : CantorSpace, |f z - g z| < 2 * δ := by
    intro z
    obtain ⟨p₀, hzp₀, -⟩ := (prefixPartition N).existsUnique_mem z
    have hgz : g z = f (y p₀) := by
      dsimp only [g]
      rw [Finset.sum_eq_single p₀]
      · simp [clopenIndicatorMap_apply, hzp₀]
      · intro p _ hpne
        have hnot : z ∉ (p.1 : Set CantorSpace) :=
          Set.disjoint_left.mp
            ((prefixPartition N).pairwiseDisjoint p₀.2 p.2 (Subtype.coe_ne_coe.mpr hpne.symm))
            hzp₀
        simp [clopenIndicatorMap_apply, hnot]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hgz]
    exact hcell_osc p₀ z hzp₀
  have hint_g : ∀ ν : ProbabilityMeasure CantorSpace,
      ∫ z, g z ∂(ν : Measure CantorSpace) =
        ∑ p : (prefixPartition N).cells, f (y p) * clopenMeas ν p.1 := by
    intro ν
    have hint_term : ∀ p : (prefixPartition N).cells,
        Integrable (fun z ↦ f (y p) * clopenIndicatorMap p.1 z) (ν : Measure CantorSpace) :=
      fun p ↦ (continuous_const.mul
          (clopenIndicatorMap p.1).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only [g]
    rw [integral_finsetSum _ fun p _ ↦ hint_term p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_const_mul, integral_clopenIndicatorMap]
  have herr_fg : ∀ ν : ProbabilityMeasure CantorSpace,
      |∫ z, f z ∂(ν : Measure CantorSpace) - ∫ z, g z ∂(ν : Measure CantorSpace)| ≤ 2 * δ := by
    intro ν
    have hf_int : Integrable (fun z ↦ f z) (ν : Measure CantorSpace) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable g (ν : Measure CantorSpace) :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hf_int hg_int]
    have hnorm := norm_integral_le_integral_norm (μ := (ν : Measure CantorSpace))
      (fun z ↦ f z - g z)
    have hmono : (∫ z, ‖f z - g z‖ ∂(ν : Measure CantorSpace)) ≤
        ∫ _, (2 * δ) ∂(ν : Measure CantorSpace) :=
      integral_mono (hf_int.sub hg_int).norm (integrable_const _) fun z ↦ by
        rw [Real.norm_eq_abs]; exact (hdist_fg z).le
    have hconst : (∫ _, (2 * δ) ∂(ν : Measure CantorSpace)) = 2 * δ := by
      simp [integral_const]
    rw [Real.norm_eq_abs] at hnorm
    linarith
  have htend_g : Tendsto (fun i ↦ ∫ z, g z ∂(μs i : Measure CantorSpace)) F
      (𝓝 (∫ z, g z ∂(μ : Measure CantorSpace))) := by
    simp_rw [hint_g]
    exact tendsto_finsetSum _ fun p _ ↦ (hcl p.1).const_mul (f (y p))
  have hev : ∀ᶠ i in F,
      |∫ z, g z ∂(μs i : Measure CantorSpace) - ∫ z, g z ∂(μ : Measure CantorSpace)| < δ := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp htend_g) δ hδ
  refine hev.mono fun i hi ↦ ?_
  have h1 := herr_fg (μs i)
  have h2 := herr_fg μ
  have htri1 := abs_sub_le
    (∫ z, f z ∂(μs i : Measure CantorSpace))
    (∫ z, g z ∂(μs i : Measure CantorSpace))
    (∫ z, f z ∂(μ : Measure CantorSpace))
  have htri2 := abs_sub_le
    (∫ z, g z ∂(μs i : Measure CantorSpace))
    (∫ z, g z ∂(μ : Measure CantorSpace))
    (∫ z, f z ∂(μ : Measure CantorSpace))
  rw [abs_sub_comm (∫ z, g z ∂(μ : Measure CantorSpace))
    (∫ z, f z ∂(μ : Measure CantorSpace))] at htri2
  rw [Real.dist_eq]
  have h5δ : 5 * δ = ε := by dsimp only [δ]; ring
  linarith

end WeakStarClopens

section StrongFullSpace

/-- The set `Full(V)` of all full Borel probability measures on `CantorSpace` whose clopen values
set is contained in `V` (`Proposition 3.7`, `\label{pro:PN-generic-measure}`). -/
@[expose]
def FullValuesSet (V : Set ℝ) : Set (ProbabilityMeasure CantorSpace) :=
  { μ : ProbabilityMeasure CantorSpace |
    Measure.IsOpenPosMeasure (μ : Measure CantorSpace) ∧ clopenValuesSet μ ⊆ V }

@[simp]
lemma mem_fullValuesSet_iff {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace} :
    μ ∈ FullValuesSet V ↔
      Measure.IsOpenPosMeasure (μ : Measure CantorSpace) ∧ clopenValuesSet μ ⊆ V :=
  Iff.rfl

/-- Coordinate evaluation of `ν ∈ FullValuesSet V` on clopen subsets of `CantorSpace`, taking
values in `V`. -/
@[expose]
noncomputable def evalClopen (V : Set ℝ) :
    FullValuesSet V → (TopologicalSpace.Clopens CantorSpace → V) :=
  fun ν U ↦ ⟨clopenMeas ν.1 U, ν.2.2 ⟨U, rfl⟩⟩

private lemma evalClopen_injective (V : Set ℝ) : Function.Injective (evalClopen V) := by
  intro ν₁ ν₂ h
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  refine measure_ext_of_wordCylinder fun w ↦ ?_
  let U : TopologicalSpace.Clopens CantorSpace :=
    ⟨PiNat.wordCylinder w, PiNat.isClopen_wordCylinder w⟩
  have hval : clopenMeas ν₁.1 U = clopenMeas ν₂.1 U :=
    congrArg (fun f : TopologicalSpace.Clopens CantorSpace → V ↦ (f U : ℝ)) h
  have hnn : ν₁.1 (U : Set CantorSpace) = ν₂.1 (U : Set CantorSpace) :=
    NNReal.coe_injective hval
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact congrArg ENNReal.ofNNReal hnn

/-- The **strong topology** on `Full(V)`: the topology of pointwise convergence on clopen sets
with respect to the discrete topology on `V`. -/
@[expose, instance_reducible]
noncomputable def strongFullTopology (V : Set ℝ) : TopologicalSpace (FullValuesSet V) :=
  TopologicalSpace.induced (evalClopen V)
    (@Pi.topologicalSpace (TopologicalSpace.Clopens CantorSpace) (fun _ ↦ V) (fun _ ↦ ⊥))

/-- Convergence in the strong topology on `Full(V)` is eventual equality on every clopen set. -/
theorem tendsto_strongFullTopology_iff {V : Set ℝ} {ι : Type*} {F : Filter ι}
    {νs : ι → FullValuesSet V} {ν : FullValuesSet V} :
    Tendsto νs F (@nhds _ (strongFullTopology V) ν) ↔
      ∀ U : TopologicalSpace.Clopens CantorSpace,
        ∀ᶠ i in F, clopenMeas (νs i).1 U = clopenMeas ν.1 U := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  rw [strongFullTopology, nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
  refine forall_congr' fun U ↦ ?_
  rw [nhds_discrete, tendsto_pure]
  refine eventually_congr (Eventually.of_forall fun i ↦ ?_)
  exact ⟨fun h ↦ congrArg (fun x : V ↦ (x : ℝ)) h, fun h ↦ Subtype.ext h⟩

/-- Strong basic open neighborhood `B(ν, P) = { ρ ∈ Full(V) | ∀ p ∈ P, ρ(p) = ν(p) }` around
`ν ∈ Full(V)` determined by a clopen partition `P`. -/
@[expose]
def strongBasisSet {V : Set ℝ} (ν : FullValuesSet V) (P : ClopenPartition) :
    Set (FullValuesSet V) :=
  { ρ : FullValuesSet V | ∀ p : P.cells, clopenMeas ρ.1 p.1 = clopenMeas ν.1 p.1 }

lemma mem_strongBasisSet_self {V : Set ℝ} (ν : FullValuesSet V) (P : ClopenPartition) :
    ν ∈ strongBasisSet ν P :=
  fun _ ↦ rfl

lemma isOpen_strongBasisSet {V : Set ℝ} (ν : FullValuesSet V) (P : ClopenPartition) :
    @IsOpen (FullValuesSet V) (strongFullTopology V) (strongBasisSet ν P) := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  let S : Set (TopologicalSpace.Clopens CantorSpace → V) :=
    ⋂ p : P.cells, { f | f p.1 = evalClopen V ν p.1 }
  have hSo : IsOpen S := isOpen_iInter_of_finite fun p ↦ by
    change IsOpen ((fun f : TopologicalSpace.Clopens CantorSpace → V ↦ f p.1) ⁻¹'
      {evalClopen V ν p.1})
    exact (isOpen_discrete _).preimage (continuous_apply p.1)
  have hpre : strongBasisSet ν P = evalClopen V ⁻¹' S := by
    ext ρ
    simp only [strongBasisSet, S, mem_preimage, mem_iInter, mem_ofPred_eq, evalClopen,
      Subtype.ext_iff]
  exact ⟨S, hSo, hpre.symm⟩

lemma mem_nhds_strongFullTopology_iff_exists_strongBasisSet {V : Set ℝ}
    {ν : FullValuesSet V} {S : Set (FullValuesSet V)} :
    S ∈ @nhds _ (strongFullTopology V) ν ↔
      ∃ P : ClopenPartition, strongBasisSet ν P ⊆ S := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  refine ⟨fun hS ↦ ?_, fun ⟨P, hPS⟩ ↦ ?_⟩
  · rw [strongFullTopology, nhds_induced, Filter.mem_comap] at hS
    rcases hS with ⟨W, hW, hWS⟩
    rw [nhds_pi, Filter.mem_pi] at hW
    rcases hW with ⟨I, hI, t, ht, htW⟩
    let T : Finset (TopologicalSpace.Clopens CantorSpace) := hI.toFinset
    obtain ⟨N, hN⟩ := exists_prefixPartition_refines_finset T
    refine ⟨prefixPartition N, fun ρ hρ ↦ hWS (htW fun U hUI ↦ ?_)⟩
    have hUT : U ∈ T := hI.mem_toFinset.mpr hUI
    have heq_U : clopenMeas ρ.1 U = clopenMeas ν.1 U := by
      classical
      rw [clopenMeas_eq_sum_prefix_of_refines ρ.1 (hN U hUT),
        clopenMeas_eq_sum_prefix_of_refines ν.1 (hN U hUT)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact hρ ⟨prefixClopen N s, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
    have heval_eq : evalClopen V ρ U = evalClopen V ν U := Subtype.ext heq_U
    have hmem : evalClopen V ν U ∈ t U := mem_of_mem_nhds (ht U)
    rwa [heval_eq]
  · let _ : TopologicalSpace (FullValuesSet V) := strongFullTopology V
    exact Filter.mem_of_superset
      ((isOpen_strongBasisSet ν P).mem_nhds (mem_strongBasisSet_self ν P)) hPS

/-- **Proposition 3.7(a)** (`\label{pro:PN-generic-measure}`): When `V` is group-like, `Full(V)`
equipped with the strong topology is a Polish space. -/
theorem polishSpace_strongFullTopology {V : Set ℝ} (hV : IsGroupLike V) :
    @PolishSpace (FullValuesSet V) (strongFullTopology V) := by
  classical
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  have _ : Countable V := hV.countable.to_subtype
  have _ : Countable (TopologicalSpace.Clopens CantorSpace) := countable_clopens_cantorSpace
  have _ : SecondCountableTopology V := inferInstance
  have _ : PolishSpace (TopologicalSpace.Clopens CantorSpace → V) := inferInstance
  let _ : TopologicalSpace (FullValuesSet V) := strongFullTopology V
  have hind : IsInducing (evalClopen V) := ⟨rfl⟩
  have hclosed : IsClosed (Set.range (evalClopen V)) := by
    rw [← closure_subset_iff_isClosed]
    intro f hf
    have hfin_agree : ∀ S : Finset (TopologicalSpace.Clopens CantorSpace),
        ∃ ν : FullValuesSet V, ∀ U ∈ S, clopenMeas ν.1 U = (f U).1 := by
      intro S
      let O : Set (TopologicalSpace.Clopens CantorSpace → V) :=
        ⋂ U ∈ S, { g | g U = f U }
      have hOo : IsOpen O := isOpen_biInter_finset fun U _ ↦ by
        change IsOpen ((fun g : TopologicalSpace.Clopens CantorSpace → V ↦ g U) ⁻¹' {f U})
        exact (isOpen_discrete _).preimage (continuous_apply U)
      have hfO : f ∈ O := mem_iInter₂.mpr fun _ _ ↦ rfl
      obtain ⟨g, hgO, ν, rfl⟩ := mem_closure_iff.mp hf O hOo hfO
      refine ⟨ν, fun U hUS ↦ ?_⟩
      exact congrArg Subtype.val (mem_iInter₂.mp hgO U hUS)
    let w : ∀ n, (∀ _ : Finset.Iic n, Bool) → ℝ := fun n s ↦ (f (prefixClopen n s)).1
    have hw_nonneg : ∀ n s, 0 ≤ w n s := fun n s ↦ hV.nonneg (f (prefixClopen n s)).2
    have hw_sum : ∀ n, ∑ s : ∀ _ : Finset.Iic n, Bool, w n s = 1 := by
      intro n
      obtain ⟨ν, hν⟩ := hfin_agree (Finset.univ.image (prefixClopen n))
      have hsum_cells : ∑ p : (prefixPartition n).cells, clopenMeas ν.1 p.1 = 1 := by
        have hm := clopenMeas_biUnion_finset ν.1 (prefixPartition n).cells _root_.id
          (prefixPartition n).pairwiseDisjoint
        have hun : (⋃ p ∈ (prefixPartition n).cells, (p : Set CantorSpace)) =
            ((⊤ : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) :=
          (prefixPartition n).iUnion_eq_univ
        change ((ν.1 (⋃ p ∈ (prefixPartition n).cells, (p : Set CantorSpace)) : ℝ≥0) : ℝ) =
          ∑ p ∈ (prefixPartition n).cells, clopenMeas ν.1 p at hm
        rw [hun, show ((ν.1 ((⊤ : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) : ℝ≥0) :
          ℝ) = clopenMeas ν.1 ⊤ from rfl, clopenMeas_top] at hm
        rw [Finset.sum_coe_sort (prefixPartition n).cells (fun p ↦ clopenMeas ν.1 p)]
        exact hm.symm
      let e : (∀ _ : Finset.Iic n, Bool) ≃ (prefixPartition n).cells :=
        { toFun := fun s ↦ ⟨prefixClopen n s, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩⟩
          invFun := fun p ↦ (Finset.mem_image.mp p.2).choose
          left_inv := fun s ↦ prefixClopen_inj n
            (Finset.mem_image.mp (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)).choose_spec.2
          right_inv := fun p ↦ Subtype.ext (Finset.mem_image.mp p.2).choose_spec.2 }
      rw [← hsum_cells, ← e.sum_comp]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact (hν (prefixClopen n s) (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)).symm
    have hw_coh : ∀ n s, w n s =
        w (n + 1) (snocBool n s false) + w (n + 1) (snocBool n s true) := by
      intro n s
      let U := prefixClopen n s
      let U₀ := prefixClopen (n + 1) (snocBool n s false)
      let U₁ := prefixClopen (n + 1) (snocBool n s true)
      obtain ⟨ν, hν⟩ := hfin_agree {U, U₀, U₁}
      have hsnoc_lt : ∀ (b : Bool) (i : Finset.Iic (n + 1)) (hi : i.1 ≤ n),
          snocBool n s b i = s ⟨i.1, Finset.mem_Iic.mpr hi⟩ := by
        intro b i hi
        change (if h : i.1 ≤ n then s ⟨i.1, Finset.mem_Iic.mpr h⟩ else b) =
          s ⟨i.1, Finset.mem_Iic.mpr hi⟩
        split_ifs
        rfl
      have hsnoc_last : ∀ (b : Bool),
          snocBool n s b ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ = b := by
        intro b
        change (if h : n + 1 ≤ n then s ⟨n + 1, Finset.mem_Iic.mpr h⟩ else b) = b
        split_ifs with hle
        · exact absurd hle (Nat.not_succ_le_self n)
        · rfl
      have hdisj : Disjoint (U₀ : Set CantorSpace) (U₁ : Set CantorSpace) := by
        rw [Set.disjoint_left]
        intro x hx0 hx1
        rw [mem_prefixClopen_iff] at hx0 hx1
        have hf0 := hx0 ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
        have ht1 := hx1 ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
        rw [hsnoc_last] at hf0 ht1
        rw [hf0] at ht1
        contradiction
      have hunion : U₀ ⊔ U₁ = U := by
        apply TopologicalSpace.Clopens.ext
        ext x
        dsimp only [U, U₀, U₁]
        simp only [TopologicalSpace.Clopens.coe_sup, mem_union, mem_prefixClopen_iff]
        refine ⟨?_, fun hx ↦ ?_⟩
        · rintro (hx0 | hx1) i
          · have hi := hx0 ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans n.le_succ)⟩
            rw [hsnoc_lt false _ (Finset.mem_Iic.mp i.2)] at hi
            exact hi
          · have hi := hx1 ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans n.le_succ)⟩
            rw [hsnoc_lt true _ (Finset.mem_Iic.mp i.2)] at hi
            exact hi
        · cases hxn : x (n + 1) with
          | false =>
            left; intro i
            by_cases hi : i.1 ≤ n
            · rw [hsnoc_lt false i hi]
              exact hx ⟨i.1, Finset.mem_Iic.mpr hi⟩
            · have hi_le : i.1 ≤ n + 1 := Finset.mem_Iic.mp i.2
              have hi_eq : i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ :=
                Subtype.ext (show i.1 = n + 1 by omega)
              subst hi_eq
              rw [hsnoc_last]
              exact hxn
          | true =>
            right; intro i
            by_cases hi : i.1 ≤ n
            · rw [hsnoc_lt true i hi]
              exact hx ⟨i.1, Finset.mem_Iic.mpr hi⟩
            · have hi_le : i.1 ≤ n + 1 := Finset.mem_Iic.mp i.2
              have hi_eq : i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ :=
                Subtype.ext (show i.1 = n + 1 by omega)
              subst hi_eq
              rw [hsnoc_last]
              exact hxn
      have hadd := clopenMeas_sup_of_disjoint ν.1 hdisj
      rw [hunion] at hadd
      dsimp only [w]
      rw [← hν U (by simp), ← hν U₀ (by simp), ← hν U₁ (by simp)]
      exact hadd
    obtain ⟨μ, hμw⟩ := exists_measure_of_cylinder_weights w hw_nonneg hw_sum hw_coh
    have hμ_eq : ∀ U : TopologicalSpace.Clopens CantorSpace, clopenMeas μ U = (f U).1 := by
      intro U
      obtain ⟨N, hN⟩ := exists_prefixPartition_refines_clopen U
      obtain ⟨ν, hν⟩ := hfin_agree (insert U (Finset.univ.image (prefixClopen N)))
      rw [clopenMeas_eq_sum_prefix_of_refines μ hN]
      have hsum_ν : ∑ s ∈ Finset.univ.filter (fun s : ∀ _ : Finset.Iic N, Bool ↦
            (prefixClopen N s : Set CantorSpace) ⊆ (U : Set CantorSpace)),
          clopenMeas μ (prefixClopen N s) =
          ∑ s ∈ Finset.univ.filter (fun s : ∀ _ : Finset.Iic N, Bool ↦
            (prefixClopen N s : Set CantorSpace) ⊆ (U : Set CantorSpace)),
          clopenMeas ν.1 (prefixClopen N s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hμw N s]
        exact (hν (prefixClopen N s)
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩))).symm
      rw [hsum_ν, ← clopenMeas_eq_sum_prefix_of_refines ν.1 hN]
      exact hν U (Finset.mem_insert_self _ _)
    have hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace) := by
      refine ⟨fun O hOo ⟨x, hxO⟩ ↦ ?_⟩
      obtain ⟨m, hcyl⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen hOo hxO
      let s : ∀ _ : Finset.Iic m, Bool := fun i ↦ x i.1
      let C := prefixClopen m s
      have hCO : (C : Set CantorSpace) ⊆ O :=
        (prefixClopen_subset_wordCylinder m x).trans hcyl
      obtain ⟨ν, hν⟩ := hfin_agree {C}
      have hC_pos : 0 < clopenMeas ν.1 C :=
        clopenMeas_pos_of_nonempty ν.2.1 (PiNat.wordCylinder_nonempty _)
      have hC_pos' : 0 < clopenMeas μ C := by
        rw [hμ_eq C, ← hν C (Finset.mem_singleton_self C)]
        exact hC_pos
      have hle : (μ : Measure CantorSpace) (C : Set CantorSpace) ≤ (μ : Measure CantorSpace) O :=
        measure_mono hCO
      intro h0
      rw [h0, nonpos_iff_eq_zero, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ENNReal.coe_eq_zero] at hle
      have hC0 : clopenMeas μ C = 0 := by
        change ((μ (C : Set CantorSpace) : ℝ≥0) : ℝ) = 0
        simp [hle]
      linarith
    have hsubV : clopenValuesSet μ ⊆ V := by
      rintro _ ⟨U, rfl⟩
      change clopenMeas μ U ∈ V
      rw [hμ_eq U]
      exact (f U).2
    refine ⟨⟨μ, hfull, hsubV⟩, funext fun U ↦ Subtype.ext (hμ_eq U)⟩
  have hce : IsClosedEmbedding (evalClopen V) :=
    { toIsInducing := hind
      injective := evalClopen_injective V
      isClosed_range := hclosed }
  exact hce.polishSpace

/-- **Proposition 3.7(a)** (`\label{pro:PN-generic-measure}`): The strong topology on `Full(V)` is
finer (`≤`) than the weak* subspace topology induced from `ProbabilityMeasure CantorSpace`. -/
theorem strongFullTopology_le_induced (V : Set ℝ) :
    strongFullTopology V ≤ (inferInstance : TopologicalSpace (FullValuesSet V)) := by
  rw [← continuous_id_iff_le]
  refine (continuous_induced_rng (f := Subtype.val) (g := id) (t₁ := strongFullTopology V)).mpr ?_
  rw [@continuous_iff_continuousAt (FullValuesSet V) (ProbabilityMeasure CantorSpace)
    (strongFullTopology V) _]
  intro ν
  change Tendsto Subtype.val (@nhds _ (strongFullTopology V) ν) (𝓝 ν.1)
  rw [tendsto_iff_forall_clopen_tendsto]
  intro U
  have hev := (tendsto_strongFullTopology_iff (F := @nhds _ (strongFullTopology V) ν)
    (νs := id) (ν := ν)).mp tendsto_id U
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end StrongFullSpace

section DescriptiveAndGeneric

private lemma continuous_evalClopenReal_weakStar {V : Set ℝ}
    (U : TopologicalSpace.Clopens CantorSpace) :
    Continuous (fun ν : FullValuesSet V ↦ clopenMeas ν.1 U) :=
  (continuous_clopenMeas U).comp continuous_subtype_val

/-- A subset of a topological space is $\mathbf{F}_\sigma$ if it is a countable union of closed
sets. -/
def IsFSigma {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (F : ι → Set X), (∀ i, IsClosed (F i)) ∧ S = ⋃ i, F i

/-- A subset of a topological space is $\mathbf{F}_{\sigma\delta}$ if it is a countable
intersection of $\mathbf{F}_\sigma$ sets. -/
def IsFSigmaDelta {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (A : ι → Set X), (∀ i, IsFSigma (A i)) ∧ S = ⋂ i, A i

/-- **Proposition 3.7(b)** (`\label{pro:PN-generic-measure}`): When `V` is group-like, `Full(V)`
is an $\mathbf{F}_{\sigma\delta}$ (`IsFSigmaDelta`) subset of
`ProbabilityMeasure CantorSpace` in the weak* topology. -/
theorem isFSigmaDelta_fullValuesSet {V : Set ℝ} (hV : IsGroupLike V) :
    IsFSigmaDelta (FullValuesSet V) := by
  let K (U : TopologicalSpace.Clopens CantorSpace) (v : ℝ) : Set (ProbabilityMeasure CantorSpace) :=
    { ν : ProbabilityMeasure CantorSpace | clopenMeas ν U = v }
  have hK_closed : ∀ U v, IsClosed (K U v) := fun U v ↦
    isClosed_singleton.preimage (continuous_clopenMeas U)
  have heq : FullValuesSet V =
      ⋂ U ∈ { U : TopologicalSpace.Clopens CantorSpace | (U : Set CantorSpace).Nonempty },
        ⋃ v ∈ { v ∈ V | 0 < v }, K U v := by
    ext ν
    simp only [mem_fullValuesSet_iff, mem_iInter, mem_ofPred_eq, mem_iUnion, exists_prop, K]
    refine ⟨fun ⟨hfull, hsub⟩ U hU ↦ ⟨clopenMeas ν U,
      ⟨hsub ⟨U, rfl⟩, clopenMeas_pos_of_nonempty hfull hU⟩, rfl⟩, fun h ↦ ⟨?_, ?_⟩⟩
    · refine ⟨fun O hOo ⟨x, hxO⟩ ↦ ?_⟩
      obtain ⟨m, hcyl⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen hOo hxO
      let s : ∀ _ : Finset.Iic m, Bool := fun i ↦ x i.1
      let C := prefixClopen m s
      have hC_ne : (C : Set CantorSpace).Nonempty := PiNat.wordCylinder_nonempty _
      have hCO : (C : Set CantorSpace) ⊆ O :=
        (prefixClopen_subset_wordCylinder m x).trans hcyl
      obtain ⟨v, ⟨_, hvpos⟩, hCv⟩ := h C hC_ne
      have hle : (ν : Measure CantorSpace) (C : Set CantorSpace) ≤ (ν : Measure CantorSpace) O :=
        measure_mono hCO
      intro h0
      rw [h0, nonpos_iff_eq_zero, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ENNReal.coe_eq_zero] at hle
      have hC0 : clopenMeas ν C = 0 := by
        change ((ν (C : Set CantorSpace) : ℝ≥0) : ℝ) = 0
        simp [hle]
      linarith
    · rintro _ ⟨U, rfl⟩
      change clopenMeas ν U ∈ V
      by_cases hUne : (U : Set CantorSpace).Nonempty
      · obtain ⟨v, ⟨hvV, _⟩, hUv⟩ := h U hUne
        rwa [hUv]
      · rw [Set.not_nonempty_iff_eq_empty] at hUne
        rw [show U = ⊥ from TopologicalSpace.Clopens.ext hUne, clopenMeas_bot]
        exact hV.zero_mem
  rw [heq]
  have : Countable (TopologicalSpace.Clopens CantorSpace) := countable_clopens_cantorSpace
  let ι₁ := { U : TopologicalSpace.Clopens CantorSpace // (U : Set CantorSpace).Nonempty }
  have _ : Countable ι₁ := Subtype.countable
  refine ⟨ι₁, inferInstance, fun U ↦ ⋃ v ∈ { v ∈ V | 0 < v }, K U.1 v, fun U ↦ ?_, ?_⟩
  · let ι₂ := { v : ℝ // v ∈ V ∧ 0 < v }
    have hcntV : { v : ℝ | v ∈ V ∧ 0 < v }.Countable :=
      hV.countable.mono fun _ hv ↦ hv.1
    have _ : Countable ι₂ := hcntV.to_subtype
    refine ⟨ι₂, inferInstance, fun v ↦ K U.1 v.1, fun v ↦ hK_closed U.1 v.1, ?_⟩
    ext ν
    simp only [mem_iUnion, exists_prop, Subtype.exists, mem_ofPred_eq, ι₂]
  · ext ν
    simp only [mem_iInter, Subtype.forall, mem_ofPred_eq, ι₁]

/-- The `Homeo(2^ℕ)`-conjugacy class `H = { φ^* μ | φ : CantorSpace ≃ₜ CantorSpace }` of a Borel
probability measure `μ` on `CantorSpace`. -/
@[expose]
noncomputable def homeoConjugacyClass (μ : ProbabilityMeasure CantorSpace) :
    Set (ProbabilityMeasure CantorSpace) :=
  Set.range (fun φ : CantorSpace ≃ₜ CantorSpace ↦ mapHomeomorph φ μ)

lemma mem_homeoConjugacyClass_iff {μ ν : ProbabilityMeasure CantorSpace} :
    ν ∈ homeoConjugacyClass μ ↔
      ∃ φ : CantorSpace ≃ₜ CantorSpace, mapHomeomorph φ μ = ν :=
  Iff.rfl

lemma homeoConjugacyClass_subset_fullValuesSet {V : Set ℝ}
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hVμ : clopenValuesSet μ ⊆ V) :
    homeoConjugacyClass μ ⊆ FullValuesSet V := by
  rintro _ ⟨φ, rfl⟩
  refine ⟨isOpenPosMeasure_mapHomeomorph φ hfull, ?_⟩
  rw [clopenValuesSet_mapHomeomorph]
  exact hVμ

private lemma conjugacyClass_eq_biInter_biUnion {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace} (hμ : IsGoodMeasure μ)
    (hVμ : clopenValuesSet μ = V) :
    (Subtype.val ⁻¹' homeoConjugacyClass μ : Set (FullValuesSet V)) =
      ⋂ p ∈ { p : TopologicalSpace.Clopens CantorSpace × ℝ |
          (p.1 : Set CantorSpace).Nonempty ∧ p.2 ∈ V ∧ 0 < p.2 },
        ⋃ W ∈ { W : TopologicalSpace.Clopens CantorSpace |
          (W : Set CantorSpace).Nonempty ∧ (W : Set CantorSpace) ⊆ (p.1 : Set CantorSpace) },
          { ν : FullValuesSet V | clopenMeas ν.1 p.1 ≤ p.2 ∨ clopenMeas ν.1 W = p.2 } := by
  ext σ
  simp only [mem_preimage, mem_homeoConjugacyClass_iff, mem_iInter, mem_ofPred_eq, mem_iUnion,
    exists_prop, Prod.forall]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨φ, hφ⟩ U v ⟨hUne, hvV, hvpos⟩
    have hgoodσ : IsGoodMeasure σ.1 := hφ ▸ isGoodMeasure_mapHomeomorph φ hμ
    have hVσ : clopenValuesSet σ.1 = V := by
      rw [← hφ, clopenValuesSet_mapHomeomorph, hVμ]
    by_cases hle : clopenMeas σ.1 U ≤ v
    · exact ⟨U, ⟨hUne, Subset.rfl⟩, Or.inl hle⟩
    · push Not at hle
      obtain ⟨A, hA⟩ := hVσ ▸ hvV
      have hlt : clopenMeas σ.1 A < clopenMeas σ.1 U := by
        change clopenMeas σ.1 A = v at hA
        linarith
      obtain ⟨W, hWU, hWA⟩ := hgoodσ.2.2 A U hlt
      have hW_meas : clopenMeas σ.1 W = v := by
        change ((σ.1 (W : Set CantorSpace) : ℝ≥0) : ℝ) = v
        rw [hWA]; exact hA
      have hWne : (W : Set CantorSpace).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hW0 : clopenMeas σ.1 W = 0 := by
          rw [show W = ⊥ from TopologicalSpace.Clopens.ext hemp, clopenMeas_bot]
        linarith
      exact ⟨W, ⟨hWne, hWU⟩, Or.inr hW_meas⟩
  · have hsub_cond : HasSubsetCondition σ.1 := by
      intro A B hlt
      change clopenMeas σ.1 A < clopenMeas σ.1 B at hlt
      by_cases hA0 : clopenMeas σ.1 A = 0
      · have hAbot : A = ⊥ := (clopenMeas_eq_zero_iff σ.2.1 A).mp hA0
        exact ⟨⊥, Set.empty_subset _, by simp [hAbot]⟩
      · have hApos : 0 < clopenMeas σ.1 A :=
          lt_of_le_of_ne (clopenMeas_nonneg σ.1 A) (Ne.symm hA0)
        have hBne : (B : Set CantorSpace).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hB0 : clopenMeas σ.1 B = 0 := by
            rw [show B = ⊥ from TopologicalSpace.Clopens.ext hemp, clopenMeas_bot]
          linarith [hApos.trans hlt]
        obtain ⟨W, ⟨_, hWB⟩, hcase⟩ :=
          h B (clopenMeas σ.1 A) ⟨hBne, σ.2.2 ⟨A, rfl⟩, hApos⟩
        rcases hcase with hle | hWeq
        · linarith
        · exact ⟨W, hWB, NNReal.coe_injective hWeq⟩
    have hgoodσ : IsGoodMeasure σ.1 :=
      isGoodMeasure_of_isOpenPosMeasure_and_hasSubsetCondition σ.2.1 hsub_cond
    have hVσ : clopenValuesSet σ.1 = V := by
      refine Subset.antisymm σ.2.2 fun v hvV ↦ ?_
      rcases eq_or_lt_of_le (hV.nonneg hvV) with rfl | hvpos
      · exact zero_mem_clopenValuesSet σ.1
      · rcases eq_or_lt_of_le (hV.le_one hvV) with hv1 | hvlt1
        · rw [hv1]; exact one_mem_clopenValuesSet σ.1
        · obtain ⟨W, _, hcase⟩ := h ⊤ v ⟨⟨fun _ ↦ false, mem_univ _⟩, hvV, hvpos⟩
          rcases hcase with hle | hWeq
          · rw [clopenMeas_top] at hle; linarith
          · exact ⟨W, hWeq⟩
    exact exists_homeomorph_map_eq_of_isGoodMeasure hμ hgoodσ (hVμ.trans hVσ.symm)

/-- **Proposition 3.7(c)** (`\label{pro:PN-generic-measure}`): In the weak* topology on `Full(V)`,
the `Homeo(2^ℕ)`-conjugacy class of a good measure `μ` with `clopenValuesSet μ = V` is an
$\mathbf{F}_{\sigma\delta}$ (`IsFSigmaDelta`) subset of `Full(V)`. -/
theorem isFSigmaDelta_conjugacyClass_weakStar {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace} (hμ : IsGoodMeasure μ)
    (hVμ : clopenValuesSet μ = V) :
    IsFSigmaDelta
      (Subtype.val ⁻¹' homeoConjugacyClass μ : Set (FullValuesSet V)) := by
  rw [conjugacyClass_eq_biInter_biUnion hV hμ hVμ]
  have : Countable (TopologicalSpace.Clopens CantorSpace) := countable_clopens_cantorSpace
  have hcnt_idx :
      { p : TopologicalSpace.Clopens CantorSpace × ℝ |
        (p.1 : Set CantorSpace).Nonempty ∧ p.2 ∈ V ∧ 0 < p.2 }.Countable := by
    have hsub : { p : TopologicalSpace.Clopens CantorSpace × ℝ |
        (p.1 : Set CantorSpace).Nonempty ∧ p.2 ∈ V ∧ 0 < p.2 } ⊆
        (Set.univ : Set (TopologicalSpace.Clopens CantorSpace)) ×ˢ V :=
      fun p hp ↦ ⟨mem_univ _, hp.2.1⟩
    exact ((Set.to_countable _).prod hV.countable).mono hsub
  let ι₁ := { p : TopologicalSpace.Clopens CantorSpace × ℝ //
    (p.1 : Set CantorSpace).Nonempty ∧ p.2 ∈ V ∧ 0 < p.2 }
  have _ : Countable ι₁ := hcnt_idx.to_subtype
  refine ⟨ι₁, inferInstance, fun p ↦
    ⋃ W ∈ { W : TopologicalSpace.Clopens CantorSpace |
      (W : Set CantorSpace).Nonempty ∧ (W : Set CantorSpace) ⊆ (p.1.1 : Set CantorSpace) },
      { ν : FullValuesSet V | clopenMeas ν.1 p.1.1 ≤ p.1.2 ∨ clopenMeas ν.1 W = p.1.2 },
    fun p ↦ ?_, ?_⟩
  · let ι₂ := { W : TopologicalSpace.Clopens CantorSpace //
      (W : Set CantorSpace).Nonempty ∧ (W : Set CantorSpace) ⊆ (p.1.1 : Set CantorSpace) }
    have _ : Countable ι₂ := Subtype.countable
    refine ⟨ι₂, inferInstance, fun W ↦
      { ν : FullValuesSet V | clopenMeas ν.1 p.1.1 ≤ p.1.2 ∨ clopenMeas ν.1 W.1 = p.1.2 },
      fun W ↦ ?_, ?_⟩
    · have h1 : IsClosed { ν : FullValuesSet V | clopenMeas ν.1 p.1.1 ≤ p.1.2 } :=
        isClosed_Iic.preimage (continuous_evalClopenReal_weakStar p.1.1)
      have h2 : IsClosed { ν : FullValuesSet V | clopenMeas ν.1 W.1 = p.1.2 } :=
        isClosed_singleton.preimage (continuous_evalClopenReal_weakStar W.1)
      exact h1.union h2
    · ext ν
      simp only [mem_iUnion, exists_prop, Subtype.exists, mem_ofPred_eq, ι₂]
  · ext ν
    simp only [mem_iInter, Subtype.forall, mem_ofPred_eq, ι₁]

/-- **Proposition 3.7(d)** (`\label{pro:PN-generic-measure}`): In the strong topology on `Full(V)`,
the `Homeo(2^ℕ)`-conjugacy class of a good measure `μ` with `clopenValuesSet μ = V` is a
$\mathbf{G}_\delta$ subset of `Full(V)`. -/
theorem isGδ_conjugacyClass_strongFullTopology {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace} (hμ : IsGoodMeasure μ)
    (hVμ : clopenValuesSet μ = V) :
    @IsGδ (FullValuesSet V) (strongFullTopology V)
      (Subtype.val ⁻¹' homeoConjugacyClass μ) := by
  let _ : TopologicalSpace (FullValuesSet V) := strongFullTopology V
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  rw [conjugacyClass_eq_biInter_biUnion hV hμ hVμ]
  have : Countable (TopologicalSpace.Clopens CantorSpace) := countable_clopens_cantorSpace
  have hcnt_idx :
      { p : TopologicalSpace.Clopens CantorSpace × ℝ |
        (p.1 : Set CantorSpace).Nonempty ∧ p.2 ∈ V ∧ 0 < p.2 }.Countable := by
    have hsub : { p : TopologicalSpace.Clopens CantorSpace × ℝ |
        (p.1 : Set CantorSpace).Nonempty ∧ p.2 ∈ V ∧ 0 < p.2 } ⊆
        (Set.univ : Set (TopologicalSpace.Clopens CantorSpace)) ×ˢ V :=
      fun p hp ↦ ⟨mem_univ _, hp.2.1⟩
    exact ((Set.to_countable _).prod hV.countable).mono hsub
  refine IsGδ.biInter_of_isOpen hcnt_idx fun p _ ↦ ?_
  refine isOpen_biUnion fun W _ ↦ ?_
  have heval_cont : ∀ C : TopologicalSpace.Clopens CantorSpace,
      Continuous (fun ν : FullValuesSet V ↦ evalClopen V ν C) :=
    fun C ↦ (continuous_apply C).comp (continuous_induced_dom (f := evalClopen V))
  have h1 : IsOpen { ν : FullValuesSet V | clopenMeas ν.1 p.1 ≤ p.2 } := by
    change IsOpen ((fun ν : FullValuesSet V ↦ evalClopen V ν p.1) ⁻¹'
      { v : V | (v : ℝ) ≤ p.2 })
    exact (isOpen_discrete _).preimage (heval_cont p.1)
  have h2 : IsOpen { ν : FullValuesSet V | clopenMeas ν.1 W = p.2 } := by
    change IsOpen ((fun ν : FullValuesSet V ↦ evalClopen V ν W) ⁻¹'
      { v : V | (v : ℝ) = p.2 })
    exact (isOpen_discrete _).preimage (heval_cont W)
  exact h1.union h2

private lemma isCantorSet_of_nonempty_clopen (U : TopologicalSpace.Clopens CantorSpace)
    (hU : (U : Set CantorSpace).Nonempty) :
    Descriptive.IsCantorSet (U : Set CantorSpace) := by
  have hprep : Preperfect (U : Set CantorSpace) := by
    rw [preperfect_iff_nhds]
    intro x hxU O hO
    obtain ⟨V, hVO, hVo, hxV⟩ := mem_nhds_iff.mp hO
    have hopen : IsOpen (V ∩ (U : Set CantorSpace)) := hVo.inter U.isClopen.isOpen
    obtain ⟨n, hcyl⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen hopen ⟨hxV, hxU⟩
    let w : List Bool := List.ofFn fun i : Fin n ↦ x i
    let y : CantorSpace := fun k ↦ if k = n then !(x n) else x k
    have hyw : y ∈ PiNat.wordCylinder w := by
      rw [PiNat.mem_wordCylinder_iff]
      intro i hi
      rw [List.length_ofFn] at hi
      simp only [w, List.getElem_ofFn, y, Nat.ne_of_lt hi, ↓reduceIte]
    have hyVU := hcyl hyw
    refine ⟨y, ⟨hVO hyVU.1, hyVU.2⟩, fun hyx ↦ ?_⟩
    have hyn := congrFun hyx n
    simp [y] at hyn
  exact ⟨hU, U.isClopen.isClosed.isCompact, ⟨U.isClopen.isClosed, hprep⟩,
    isTotallyDisconnected_of_totallyDisconnectedSpace _⟩

private lemma exists_homeomorph_of_clopenPartition_equiv (R P : ClopenPartition)
    (f : R.cells ≃ P.cells) :
    ∃ h : CantorSpace ≃ₜ CantorSpace,
      ∀ r : R.cells, (h : CantorSpace → CantorSpace) '' (r.1 : Set CantorSpace) =
        ((f r).1 : Set CantorSpace) := by
  classical
  have hcell_homeo : ∀ r : R.cells,
      Nonempty ((r.1 : Set CantorSpace) ≃ₜ ((f r).1 : Set CantorSpace)) := by
    intro r
    obtain ⟨er⟩ := (isCantorSet_of_nonempty_clopen r.1
      (R.nonempty_cells r.1 r.2)).nonempty_homeomorph_cantorSpace
    obtain ⟨ep⟩ := (isCantorSet_of_nonempty_clopen (f r).1
      (P.nonempty_cells (f r).1 (f r).2)).nonempty_homeomorph_cantorSpace
    exact ⟨er.trans ep.symm⟩
  let φ : ∀ r : R.cells, (r.1 : Set CantorSpace) ≃ₜ ((f r).1 : Set CantorSpace) :=
    fun r ↦ (hcell_homeo r).some
  let cellR (x : CantorSpace) : R.cells := (R.existsUnique_mem x).choose
  have hx_cellR : ∀ x, x ∈ ((cellR x).1 : Set CantorSpace) :=
    fun x ↦ (R.existsUnique_mem x).choose_spec.1
  have cellR_eq : ∀ {x} {r : R.cells}, x ∈ (r.1 : Set CantorSpace) → cellR x = r :=
    fun hxr ↦ (R.existsUnique_mem _).unique (hx_cellR _) hxr
  let cellP (y : CantorSpace) : P.cells := (P.existsUnique_mem y).choose
  have hy_cellP : ∀ y, y ∈ ((cellP y).1 : Set CantorSpace) :=
    fun y ↦ (P.existsUnique_mem y).choose_spec.1
  have cellP_eq : ∀ {y} {p : P.cells}, y ∈ (p.1 : Set CantorSpace) → cellP y = p :=
    fun hyp ↦ (P.existsUnique_mem _).unique (hy_cellP _) hyp
  let toFun (x : CantorSpace) : CantorSpace := (φ (cellR x) ⟨x, hx_cellR x⟩).1
  let invFun (y : CantorSpace) : CantorSpace :=
    ((φ (f.symm (cellP y))).symm ⟨y, by simpa using hy_cellP y⟩).1
  have hto_mem : ∀ (r : R.cells) {x : CantorSpace} (hx : x ∈ (r.1 : Set CantorSpace)),
      toFun x = (φ r ⟨x, hx⟩).1 := by
    intro r x hx
    have hr : cellR x = r := cellR_eq hx
    subst hr; rfl
  have hinv_mem : ∀ (p : P.cells) {y : CantorSpace} (hy : y ∈ (p.1 : Set CantorSpace)),
      invFun y = ((φ (f.symm p)).symm ⟨y, by simpa using hy⟩).1 := by
    intro p y hy
    have hp : cellP y = p := cellP_eq hy
    subst hp; rfl
  have hleft : LeftInverse invFun toFun := by
    intro x
    let r := cellR x
    have hfx : toFun x ∈ ((f r).1 : Set CantorSpace) := (φ r ⟨x, hx_cellR x⟩).2
    rw [hinv_mem (f r) hfx]
    have hcongr : ∀ (r' : R.cells) (hr' : r' = r)
        (z : ((f r').1 : Set CantorSpace)),
        (z : CantorSpace) = (φ r ⟨x, hx_cellR x⟩).1 →
        ((φ r').symm z : CantorSpace) = x := by
      rintro _ rfl z hz
      have hz' : z = φ r ⟨x, hx_cellR x⟩ := Subtype.ext hz
      rw [hz', Homeomorph.symm_apply_apply]
    exact hcongr (f.symm (f r)) (f.symm_apply_apply r) _ rfl
  have hright : RightInverse invFun toFun := by
    intro y
    let p := cellP y
    let r := f.symm p
    have hinv_r : invFun y ∈ (r.1 : Set CantorSpace) :=
      ((φ r).symm ⟨y, by simpa [r] using hy_cellP y⟩).2
    rw [hto_mem r hinv_r]
    have hy' : (invFun y) = ((φ r).symm ⟨y, by simpa [r] using hy_cellP y⟩).1 := rfl
    have hsub : (⟨invFun y, hinv_r⟩ : (r.1 : Set CantorSpace)) =
        (φ r).symm ⟨y, by simpa [r] using hy_cellP y⟩ := Subtype.ext hy'
    rw [hsub, Homeomorph.apply_symm_apply]
  have hto_cont : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    let r := cellR x
    have hcont_res : Continuous (Set.domRestrict (r.1 : Set CantorSpace) toFun) := by
      have heq : Set.domRestrict (r.1 : Set CantorSpace) toFun = fun z ↦ (φ r z).1 :=
        funext fun z ↦ hto_mem r z.2
      rw [heq]
      exact continuous_subtype_val.comp (φ r).continuous
    have hcont_on : ContinuousOn toFun (r.1 : Set CantorSpace) :=
      continuousOn_iff_continuous_domRestrict.mpr hcont_res
    exact hcont_on.continuousAt (r.1.isClopen.isOpen.mem_nhds (hx_cellR x))
  have hinv_cont : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    intro y
    let p := cellP y
    have hcont_res : Continuous (Set.domRestrict (p.1 : Set CantorSpace) invFun) := by
      have heq : Set.domRestrict (p.1 : Set CantorSpace) invFun =
          fun z : (p.1 : Set CantorSpace) ↦
            ((φ (f.symm p)).symm ⟨z.1, by simp⟩).1 :=
        funext fun z ↦ hinv_mem p z.2
      rw [heq]
      have hsub : Continuous (fun z : (p.1 : Set CantorSpace) ↦
          (⟨z.1, by simp⟩ : ((f (f.symm p)).1 : Set CantorSpace))) :=
        continuous_subtype_val.subtype_mk _
      exact continuous_subtype_val.comp ((φ (f.symm p)).symm.continuous.comp hsub)
    have hcont_on : ContinuousOn invFun (p.1 : Set CantorSpace) :=
      continuousOn_iff_continuous_domRestrict.mpr hcont_res
    exact hcont_on.continuousAt (p.1.isClopen.isOpen.mem_nhds (hy_cellP y))
  refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, hto_cont, hinv_cont⟩, fun r ↦ ?_⟩
  ext y
  change y ∈ toFun '' (r.1 : Set CantorSpace) ↔ y ∈ ((f r).1 : Set CantorSpace)
  simp only [mem_image]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hto_mem r hx]
    exact (φ r ⟨x, hx⟩).2
  · refine ⟨invFun y, ?_, hright y⟩
    rw [hinv_mem (f r) hy]
    have hcongr : ∀ (r' : R.cells) (hr' : r' = r)
        (z : ((f r').1 : Set CantorSpace)),
        ((φ r').symm z : CantorSpace) ∈ (r.1 : Set CantorSpace) := by
      rintro r' rfl z
      exact ((φ r').symm z).2
    exact hcongr (f.symm (f r)) (f.symm_apply_apply r) _

/-- **Proposition 3.7(d)** (`\label{pro:PN-generic-measure}`): In the strong topology on `Full(V)`,
the `Homeo(2^ℕ)`-conjugacy class of a good measure `μ` with `clopenValuesSet μ = V` (which is
automatically group-like by `isGroupLike_clopenValuesSet`) is dense in `Full(V)`. -/
theorem dense_conjugacyClass_strongFullTopology {V : Set ℝ}
    {μ : ProbabilityMeasure CantorSpace} (hμ : IsGoodMeasure μ)
    (hVμ : clopenValuesSet μ = V) :
    @Dense (FullValuesSet V) (strongFullTopology V)
      (Subtype.val ⁻¹' homeoConjugacyClass μ) := by
  let _ : TopologicalSpace (FullValuesSet V) := strongFullTopology V
  rw [dense_iff_inter_open]
  intro S hSo ⟨ν, hνS⟩
  obtain ⟨P, hPS⟩ := mem_nhds_strongFullTopology_iff_exists_strongBasisSet.mp (hSo.mem_nhds hνS)
  have hP_pos : 0 < P.cells.card := by
    obtain ⟨p, -, -⟩ := P.existsUnique_mem (fun _ ↦ false)
    exact Finset.card_pos.mpr ⟨p.1, p.2⟩
  let eP : Fin P.cells.card ≃ P.cells := (Finset.equivFin P.cells).symm
  let v : Fin P.cells.card → ℝ := fun i ↦ clopenMeas ν.1 (eP i).1
  have hv_prop : ∀ i, v i ∈ clopenValuesSet μ ∧ 0 < v i := fun i ↦
    ⟨hVμ ▸ ν.2.2 ⟨(eP i).1, rfl⟩,
      clopenMeas_pos_of_nonempty ν.2.1 (P.nonempty_cells _ (eP i).2)⟩
  have hv_sum : ∑ i : Fin P.cells.card, v i = 1 := by
    rw [eP.sum_comp (fun p : P.cells ↦ clopenMeas ν.1 p.1)]
    have hm := clopenMeas_biUnion_finset ν.1 P.cells _root_.id P.pairwiseDisjoint
    have hun : (⋃ p ∈ P.cells, (p : Set CantorSpace)) =
        ((⊤ : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) :=
      P.iUnion_eq_univ
    change ((ν.1 (⋃ p ∈ P.cells, (p : Set CantorSpace)) : ℝ≥0) : ℝ) =
      ∑ p ∈ P.cells, clopenMeas ν.1 p at hm
    rw [hun, show ((ν.1 ((⊤ : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) : ℝ≥0) :
      ℝ) = clopenMeas ν.1 ⊤ from rfl, clopenMeas_top] at hm
    rw [Finset.sum_coe_sort P.cells (fun p ↦ clopenMeas ν.1 p)]
    exact hm.symm
  obtain ⟨R, eR, heR⟩ := (isMaximalMeasure_of_isGoodMeasure hμ).1 P.cells.card v hP_pos
    hv_prop hv_sum
  let f : R.cells ≃ P.cells := eR.symm.trans eP
  obtain ⟨h, hh⟩ := exists_homeomorph_of_clopenPartition_equiv R P f
  let ρ : FullValuesSet V :=
    ⟨mapHomeomorph h μ, isOpenPosMeasure_mapHomeomorph h hμ.1,
      (clopenValuesSet_mapHomeomorph h μ).le.trans hVμ.le⟩
  have hρB : ρ ∈ strongBasisSet ν P := by
    intro p
    let r := f.symm p
    have himg : (h : CantorSpace → CantorSpace) '' (r.1 : Set CantorSpace) =
        (p.1 : Set CantorSpace) := by
      have h1 := hh r
      dsimp only [r] at h1 ⊢
      rwa [f.apply_symm_apply] at h1
    have hpre : (h.symm : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace) =
        (r.1 : Set CantorSpace) := by
      rw [← himg]
      ext x
      simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
        fun hx ↦ ⟨h x, ⟨x, hx, rfl⟩, h.symm_apply_apply x⟩⟩
    have hmeas : clopenMeas ρ.1 p.1 = clopenMeas μ r.1 := by
      change ((mapHomeomorph h μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
        ((μ (r.1 : Set CantorSpace) : ℝ≥0) : ℝ)
      rw [mapHomeomorph_apply, hpre]
    rw [hmeas]
    have hr_eq : r = eR (eP.symm p) := by
      simp only [r, f, Equiv.symm_trans_apply, Equiv.symm_symm]
    rw [hr_eq]
    change ((μ ((eR (eP.symm p)).1 : Set CantorSpace) : ℝ≥0) : ℝ) = clopenMeas ν.1 p.1
    rw [heR (eP.symm p)]
    simp [v]
  exact ⟨ρ, hPS hρB, h, rfl⟩

/-- **Proposition 3.7(c)** (`\label{pro:PN-generic-measure}`): In the weak* topology on `Full(V)`,
the `Homeo(2^ℕ)`-conjugacy class of a good measure `μ` with `clopenValuesSet μ = V` (group-like by
`isGroupLike_clopenValuesSet`) is dense in `Full(V)`. -/
theorem dense_conjugacyClass_weakStar {V : Set ℝ}
    {μ : ProbabilityMeasure CantorSpace} (hμ : IsGoodMeasure μ)
    (hVμ : clopenValuesSet μ = V) :
    Dense (Subtype.val ⁻¹' homeoConjugacyClass μ : Set (FullValuesSet V)) := by
  have hstrong := dense_conjugacyClass_strongFullTopology hμ hVμ
  rw [dense_iff_inter_open]
  intro U hUo hUne
  exact ((@dense_iff_inter_open (FullValuesSet V) (strongFullTopology V)).mp hstrong) U
    (strongFullTopology_le_induced V U hUo) hUne

/-- **Proposition 3.7(d)** (`\label{pro:PN-generic-measure}`): In the strong topology on `Full(V)`,
the `Homeo(2^ℕ)`-conjugacy class of a good measure `μ` with `clopenValuesSet μ = V` is the unique
dense $\mathbf{G}_\delta$ conjugacy class in `Full(V)`. -/
theorem unique_dense_Gδ_orbit_strongFullTopology {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace} (hμ : IsGoodMeasure μ)
    (hVμ : clopenValuesSet μ = V)
    {ν : ProbabilityMeasure CantorSpace}
    (hdense : @Dense (FullValuesSet V) (strongFullTopology V)
      (Subtype.val ⁻¹' homeoConjugacyClass ν))
    (hgdelta : @IsGδ (FullValuesSet V) (strongFullTopology V)
      (Subtype.val ⁻¹' homeoConjugacyClass ν)) :
    homeoConjugacyClass ν = homeoConjugacyClass μ := by
  let _ : TopologicalSpace (FullValuesSet V) := strongFullTopology V
  have : PolishSpace (FullValuesSet V) := polishSpace_strongFullTopology hV
  have : BaireSpace (FullValuesSet V) := BaireSpace.of_completelyPseudoMetrizable
  have : Nonempty (FullValuesSet V) := ⟨⟨μ, hμ.1, hVμ.le⟩⟩
  have hGμ := isGδ_conjugacyClass_strongFullTopology hV hμ hVμ
  have hDμ := dense_conjugacyClass_strongFullTopology hμ hVμ
  have hinter : Dense ((Subtype.val ⁻¹' homeoConjugacyClass ν : Set (FullValuesSet V)) ∩
      (Subtype.val ⁻¹' homeoConjugacyClass μ : Set (FullValuesSet V))) :=
    hdense.inter_of_Gδ hgdelta hGμ hDμ
  obtain ⟨ρ, ⟨φ₂, hφ₂⟩, ⟨φ₁, hφ₁⟩⟩ := hinter.nonempty
  dsimp only at hφ₁ hφ₂
  have hmap_comp : ∀ (ψ₁ ψ₂ : CantorSpace ≃ₜ CantorSpace) (σ : ProbabilityMeasure CantorSpace),
      mapHomeomorph ψ₁ (mapHomeomorph ψ₂ σ) = mapHomeomorph (ψ₂.trans ψ₁) σ := by
    intro ψ₁ ψ₂ σ
    apply ProbabilityMeasure.toMeasure_injective
    have h1 : ((mapHomeomorph ψ₁ (mapHomeomorph ψ₂ σ) : ProbabilityMeasure CantorSpace) :
        Measure CantorSpace) =
        ((mapHomeomorph ψ₂ σ : ProbabilityMeasure CantorSpace) : Measure CantorSpace).map ψ₁ :=
      ProbabilityMeasure.toMeasure_map _
    have h2 : ((mapHomeomorph ψ₂ σ : ProbabilityMeasure CantorSpace) : Measure CantorSpace) =
        (σ : Measure CantorSpace).map ψ₂ := ProbabilityMeasure.toMeasure_map σ
    have h3 : ((mapHomeomorph (ψ₂.trans ψ₁) σ : ProbabilityMeasure CantorSpace) :
        Measure CantorSpace) = (σ : Measure CantorSpace).map (ψ₂.trans ψ₁) :=
      ProbabilityMeasure.toMeasure_map σ
    rw [h1, h2, h3, Measure.map_map ψ₁.continuous.measurable ψ₂.continuous.measurable]
    rfl
  have hmap_one : ∀ (σ : ProbabilityMeasure CantorSpace),
      mapHomeomorph (Homeomorph.refl CantorSpace) σ = σ := by
    intro σ
    apply ProbabilityMeasure.toMeasure_injective
    have h1 : ((mapHomeomorph (Homeomorph.refl CantorSpace) σ : ProbabilityMeasure CantorSpace) :
        Measure CantorSpace) =
        (σ : Measure CantorSpace).map (Homeomorph.refl CantorSpace) :=
      ProbabilityMeasure.toMeasure_map σ
    rw [h1]
    simp
  have hν_to_μ : mapHomeomorph (φ₂.trans φ₁.symm) ν = μ := by
    rw [← hmap_comp, hφ₂, ← hφ₁, hmap_comp, Homeomorph.self_trans_symm, hmap_one]
  have hμ_to_ν : mapHomeomorph (φ₁.trans φ₂.symm) μ = ν := by
    rw [← hmap_comp, hφ₁, ← hφ₂, hmap_comp, Homeomorph.self_trans_symm, hmap_one]
  ext σ
  simp only [mem_homeoConjugacyClass_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ψ, rfl⟩
    refine ⟨(φ₁.trans φ₂.symm).trans ψ, ?_⟩
    rw [← hmap_comp, hμ_to_ν]
  · rintro ⟨ψ, rfl⟩
    refine ⟨(φ₂.trans φ₁.symm).trans ψ, ?_⟩
    rw [← hmap_comp, hν_to_μ]

end DescriptiveAndGeneric

end Papers.arxiv_2501_17098
