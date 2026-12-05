module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, Syed Abbas, "Set-Valued
   Riemann-Liouville integral and some Regular Selections", arXiv:2512.23584 (v2),
   https://arxiv.org/abs/2512.23584. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.FuzzyNumber.Metric
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Preliminaries on Set-Valued Maps, Hausdorff Distance, Variation, and Boundedness

Formalizes the first part of Section 2 (`\section{Preliminaries}`,
`New_Arxiv_Version.tex:121-236`) of Subhash Chandra and Syed Abbas, *Set-valued Riemann-Liouville
integral and some regular selections* (`arXiv:2512.23584v2`):

- **Definition 2.1 (`New_Arxiv_Version.tex:124-133`)**: Left-sided Riemann–Liouville fractional
  integral ${}_a J^\alpha f(u) = \frac{1}{\Gamma(\alpha)} \int_a^u (u - t)^{\alpha - 1}
  f(t)\,\mathrm{d}t$ via the canonical shared operator `MeasureTheory.riemannLiouvilleIntegral` and
  its compact-interval and oriented-interval integral bridges
  `riemannLiouvilleIntegral_eq_setIntegral_Icc` and `riemannLiouvilleIntegral_eq_intervalIntegral`.
- **Definition 2.2 (`New_Arxiv_Version.tex:134-138`)**: Graph
  $\mathrm{Gr}(F) = \{(u, w) : u \in [a, b] \text{ and } w \in F(u)\}$ (`setValuedGraphOn`) and its
  bridge to `SetValuedMap.graph`.
- **Definition 2.3 (`New_Arxiv_Version.tex:139-153`)**: Nonempty compact subsets
  $\mathcal{K}(\mathbb{R})$ via `TopologicalSpace.NonemptyCompacts ℝ`, Hausdorff distance
  $H_d(A, B)$ via `Metric.hausdorffDist`, and `hausdorffDist_eq_max_sSup_infDist`.
- **Definition 2.4 (`New_Arxiv_Version.tex:155-169`)**: Continuity of set-valued maps with
  respect to $H_d$ at a point (`IsHausdorffContinuousAtOn`) and on $[a, b]$
  (`IsHausdorffContinuousOn`), together with the $\varepsilon$-$\delta$ characterization
  `isHausdorffContinuousAtOn_iff_eps_delta`.
- **Definition 2.5 (`New_Arxiv_Version.tex:170-181`)**: Lipschitz continuity of set-valued maps on
  $[a, b]$ with respect to $H_d$ (`IsHausdorffLipschitzWithOn`, `IsHausdorffLipschitzOn`).
- **Definition 2.6 (`New_Arxiv_Version.tex:182-200`)**: Partition variation $V(F, \mathcal{P})$
  (`partitionVariation`), total variation $V(F, [a, b])$ (`setValuedEVariationOn`), and bounded
  variation with respect to $H_d$ (`IsHausdorffBoundedVariationOn`).
- **Definition 2.7 (`New_Arxiv_Version.tex:201-202`)**: Non-negative set-valued mappings
  (`IsNonnegSetValuedOn`).
- **Definition 2.8 (`\label{Bound}`, `New_Arxiv_Version.tex:206-209`), Note 2.9
  (`\label{nt2.8}`, `210-221`), and Remark 2.10 (`223-227`)**: Bounded set-valued maps
  (`IsBoundedSetValuedOn`), singleton Hausdorff distance identity
  `hausdorffDist_singleton_zero_eq_sSup_abs`, supremum equivalence
  `isBoundedSetValuedOn_iff_exists_abs_le`, and the unbounded constant multifunction
  $F(u) = [0, \infty)$ on $[0, 1]$ (`not_isBoundedSetValuedOn_const_Ici`).
- **Definition 2.11 (`New_Arxiv_Version.tex:228-236`)**: Lebesgue-measurable and integrable
  almost-everywhere selections on $[a, b]$ (`IsMeasurableSelectionOn`, `IsIntegrableAESelectionOn`),
  and everywhere pointwise selections (`IsSelectionOn`) used for regular selections in Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23584

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Definition 2.1: Riemann–Liouville fractional integral bridges -/

/-- Bridge from `MeasureTheory.riemannLiouvilleIntegral` to the compact-interval representation
$\frac{1}{\Gamma(\rho)} \int_{[a, u]} (u - t)^{\rho - 1} f(t)\,\mathrm{d}t$ of Definition 2.1
(`New_Arxiv_Version.tex:124-133`). -/
theorem riemannLiouvilleIntegral_eq_setIntegral_Icc (ρ a : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    riemannLiouvilleIntegral ρ a f u =
      (Real.Gamma ρ)⁻¹ * ∫ t in Icc a u, (u - t) ^ (ρ - 1) * f t := by
  rw [riemannLiouvilleIntegral_def, ← integral_Icc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [smul_eq_mul, div_eq_inv_mul, mul_assoc]

/-- For $a \le u$, `MeasureTheory.riemannLiouvilleIntegral` coincides with the oriented interval
integral $\frac{1}{\Gamma(\rho)} \int_a^u (u - t)^{\rho - 1} f(t)\,\mathrm{d}t$ of Definition 2.1
(`New_Arxiv_Version.tex:124-133`). -/
theorem riemannLiouvilleIntegral_eq_intervalIntegral {ρ a u : ℝ} (hau : a ≤ u) (f : ℝ → ℝ) :
    riemannLiouvilleIntegral ρ a f u =
      (Real.Gamma ρ)⁻¹ * ∫ t in a..u, (u - t) ^ (ρ - 1) * f t := by
  rw [riemannLiouvilleIntegral_eq_setIntegral_Icc, intervalIntegral.integral_of_le hau,
    integral_Icc_eq_integral_Ioc]

/-! ### Definition 2.2: Graph of a set-valued mapping on $[a, b]$ -/

/-- Definition 2.2 (`New_Arxiv_Version.tex:134-138`): the graph
$\mathrm{Gr}(F) = \{(u, w) \in [a, b] \times \mathbb{R} : u \in [a, b] \text{ and } w \in F(u)\}$
of a set-valued mapping $F : [a, b] \rightrightarrows \mathbb{R}$. -/
def setValuedGraphOn (F : ℝ → Set ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ F p.1}

lemma setValuedGraphOn_def (F : ℝ → Set ℝ) (a b : ℝ) :
    setValuedGraphOn F a b = {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ F p.1} := by rfl

@[simp]
theorem mem_setValuedGraphOn_iff {F : ℝ → Set ℝ} {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ setValuedGraphOn F a b ↔ p.1 ∈ Icc a b ∧ p.2 ∈ F p.1 := by rfl

/-- `setValuedGraphOn F a b` is the intersection of the global graph `SetValuedMap.graph F` with
the strip $[a, b] \times \mathbb{R}$. -/
theorem setValuedGraphOn_eq_graph_inter (F : ℝ → Set ℝ) (a b : ℝ) :
    setValuedGraphOn F a b = SetValuedMap.graph F ∩ (Icc a b ×ˢ univ) := by
  ext ⟨u, w⟩
  simp [And.comm]

/-! ### Definition 2.3: Nonempty compact sets $\mathcal{K}(\mathbb{R})$ and Hausdorff distance -/

/-- Definition 2.3 (`New_Arxiv_Version.tex:139-153`): for nonempty bounded subsets
$A, B \subseteq \mathbb{R}$, the Hausdorff distance `Metric.hausdorffDist A B` satisfies
$$H_d(A, B) = \max\left\{\sup_{a \in A} \inf_{b \in B} |a - b|,\;
  \sup_{b \in B} \inf_{a \in A} |a - b|\right\}.$$ -/
theorem hausdorffDist_eq_max_sSup_infDist {A B : Set ℝ} (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B) :
    hausdorffDist A B = max (sSup ((fun a ↦ infDist a B) '' A))
      (sSup ((fun b ↦ infDist b A) '' B)) := by
  have hfin : hausdorffEDist A B ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA_bdd hB_bdd
  have hfin' : hausdorffEDist B A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have h1 : BddAbove ((fun a ↦ infDist a B) '' A) := by
    refine ⟨hausdorffDist A B, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact infDist_le_hausdorffDist_of_mem ha hfin
  have h2 : BddAbove ((fun b ↦ infDist b A) '' B) := by
    refine ⟨hausdorffDist A B, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    rw [hausdorffDist_comm]
    exact infDist_le_hausdorffDist_of_mem hb hfin'
  apply le_antisymm
  · refine hausdorffDist_le_of_infDist (le_max_of_le_left
      (Real.sSup_nonneg' ⟨_, ⟨hA_ne.some, hA_ne.some_mem, rfl⟩, infDist_nonneg⟩)) ?_ ?_
    · intro a ha
      exact (le_csSup h1 ⟨a, ha, rfl⟩).trans (le_max_left _ _)
    · intro b hb
      exact (le_csSup h2 ⟨b, hb, rfl⟩).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · refine csSup_le (hA_ne.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact infDist_le_hausdorffDist_of_mem ha hfin
    · refine csSup_le (hB_ne.image _) ?_
      rintro _ ⟨b, hb, rfl⟩
      rw [hausdorffDist_comm]
      exact infDist_le_hausdorffDist_of_mem hb hfin'

/-! ### Definition 2.4: Continuity of set-valued maps with respect to $H_d$ -/

/-- Definition 2.4 (`New_Arxiv_Version.tex:155-161`): a set-valued map
$F : [a, b] \rightrightarrows \mathbb{R}$ is continuous at $u_0 \in [a, b]$ with respect to the
Hausdorff distance $H_d$ if $\lim_{u \to u_0,\, u \in [a, b]} H_d(F(u), F(u_0)) = 0$. -/
def IsHausdorffContinuousAtOn (F : ℝ → Set ℝ) (a b u₀ : ℝ) : Prop :=
  Tendsto (fun u ↦ hausdorffDist (F u) (F u₀)) (𝓝[Icc a b] u₀) (𝓝 0)

lemma isHausdorffContinuousAtOn_def (F : ℝ → Set ℝ) (a b u₀ : ℝ) :
    IsHausdorffContinuousAtOn F a b u₀ =
      Tendsto (fun u ↦ hausdorffDist (F u) (F u₀)) (𝓝[Icc a b] u₀) (𝓝 0) := by rfl

@[simp]
theorem isHausdorffContinuousAtOn_iff {F : ℝ → Set ℝ} {a b u₀ : ℝ} :
    IsHausdorffContinuousAtOn F a b u₀ ↔
      Tendsto (fun u ↦ hausdorffDist (F u) (F u₀)) (𝓝[Icc a b] u₀) (𝓝 0) := by rfl

/-- Definition 2.4 (`New_Arxiv_Version.tex:162-167`): $\varepsilon$-$\delta$ characterization of
continuity of $F$ at $u_0 \in [a, b]$ with respect to $H_d$. -/
theorem isHausdorffContinuousAtOn_iff_eps_delta {F : ℝ → Set ℝ} {a b u₀ : ℝ} :
    IsHausdorffContinuousAtOn F a b u₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ u ∈ Icc a b, |u - u₀| < δ → hausdorffDist (F u) (F u₀) < ε := by
  rw [isHausdorffContinuousAtOn_iff, Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun u _ ↦ ?_
  simp [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg]

/-- Definition 2.4 (`New_Arxiv_Version.tex:168`): a set-valued map
$F : [a, b] \rightrightarrows \mathbb{R}$ is continuous on $[a, b]$ with respect to $H_d$ if it is
continuous at every $u_0 \in [a, b]$. -/
def IsHausdorffContinuousOn (F : ℝ → Set ℝ) (a b : ℝ) : Prop :=
  ∀ u₀ ∈ Icc a b, IsHausdorffContinuousAtOn F a b u₀

lemma isHausdorffContinuousOn_def (F : ℝ → Set ℝ) (a b : ℝ) :
    IsHausdorffContinuousOn F a b = ∀ u₀ ∈ Icc a b, IsHausdorffContinuousAtOn F a b u₀ := by rfl

@[simp]
theorem isHausdorffContinuousOn_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsHausdorffContinuousOn F a b ↔ ∀ u₀ ∈ Icc a b, IsHausdorffContinuousAtOn F a b u₀ := by rfl

/-! ### Definition 2.6: Total variation and bounded variation with respect to $H_d$ -/

/-- Definition 2.6 (`New_Arxiv_Version.tex:184-190`): variation
$V(F, \mathcal{P}) = \sum_{i=1}^n H_d(F(u_i), F(u_{i-1}))$ of a set-valued map $F$ along a
partition sequence $u : \mathbb{N} \to \mathbb{R}$ of length $n$. -/
def partitionVariation (F : ℝ → Set ℝ) (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, hausdorffDist (F (u (i + 1))) (F (u i))

lemma partitionVariation_def (F : ℝ → Set ℝ) (n : ℕ) (u : ℕ → ℝ) :
    partitionVariation F n u =
      ∑ i ∈ Finset.range n, hausdorffDist (F (u (i + 1))) (F (u i)) := by rfl

/-- Definition 2.6 (`New_Arxiv_Version.tex:191-197`): total variation $V(F, s) \in [0, \infty]$ of
a set-valued map $F : \mathbb{R} \rightrightarrows \mathbb{R}$ on a domain $s \subseteq \mathbb{R}$
with respect to the extended Hausdorff distance `Metric.hausdorffEDist`. -/
def setValuedEVariationOn (F : ℝ → Set ℝ) (s : Set ℝ) : ℝ≥0∞ :=
  ⨆ p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s },
    ∑ i ∈ Finset.range p.1, hausdorffEDist (F (p.2.1 (i + 1))) (F (p.2.1 i))

lemma setValuedEVariationOn_def (F : ℝ → Set ℝ) (s : Set ℝ) :
    setValuedEVariationOn F s =
      ⨆ p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s },
        ∑ i ∈ Finset.range p.1, hausdorffEDist (F (p.2.1 (i + 1))) (F (p.2.1 i)) := by rfl

/-- Definition 2.6 (`New_Arxiv_Version.tex:198-199`): a set-valued map
$F : [a, b] \rightrightarrows \mathbb{R}$ is of bounded variation on $[a, b]$ with respect to
$H_d$ if $V(F, [a, b]) < \infty$. -/
def IsHausdorffBoundedVariationOn (F : ℝ → Set ℝ) (a b : ℝ) : Prop :=
  setValuedEVariationOn F (Icc a b) ≠ ⊤

lemma isHausdorffBoundedVariationOn_def (F : ℝ → Set ℝ) (a b : ℝ) :
    IsHausdorffBoundedVariationOn F a b = (setValuedEVariationOn F (Icc a b) ≠ ⊤) := by rfl

@[simp]
theorem isHausdorffBoundedVariationOn_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsHausdorffBoundedVariationOn F a b ↔ setValuedEVariationOn F (Icc a b) ≠ ⊤ := by rfl

/-- Any partition sum $\sum_{i=0}^{n-1} H_d(F(u_{i+1}), F(u_i))$ over a monotone sequence in $s$ is
bounded by `setValuedEVariationOn F s`. -/
theorem ofReal_partitionVariation_le_setValuedEVariationOn {F : ℝ → Set ℝ} {s : Set ℝ}
    {n : ℕ} {u : ℕ → ℝ} (hu : Monotone u) (hus : ∀ i, u i ∈ s) :
    ENNReal.ofReal (partitionVariation F n u) ≤ setValuedEVariationOn F s := by
  rw [partitionVariation_def, setValuedEVariationOn_def,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hausdorffDist_nonneg]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (le_iSup (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s } ↦
      ∑ i ∈ Finset.range p.1, hausdorffEDist (F (p.2.1 (i + 1))) (F (p.2.1 i))) ⟨n, u, hu, hus⟩)
  exact ENNReal.ofReal_toReal_le

/-- Pairwise Hausdorff edistance between two points in $s$ is bounded by
`setValuedEVariationOn F s`. -/
theorem hausdorffEDist_le_setValuedEVariationOn {F : ℝ → Set ℝ} {s : Set ℝ} {u v : ℝ}
    (hu : u ∈ s) (hv : v ∈ s) :
    hausdorffEDist (F u) (F v) ≤ setValuedEVariationOn F s := by
  wlog huv : u ≤ v generalizing u v
  · rw [hausdorffEDist_comm]
    exact this hv hu (le_of_not_ge huv)
  rw [setValuedEVariationOn_def]
  let seq : ℕ → ℝ := fun i ↦ if i = 0 then u else v
  have hmono : Monotone seq := by
    intro i j hij
    dsimp only [seq]
    split_ifs with hi hj hj
    · exact le_rfl
    · exact huv
    · omega
    · exact le_rfl
  have hmem : ∀ i, seq i ∈ s := by
    intro i
    dsimp only [seq]
    split_ifs <;> assumption
  have hle := le_iSup (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s } ↦
    ∑ i ∈ Finset.range p.1, hausdorffEDist (F (p.2.1 (i + 1))) (F (p.2.1 i)))
    ⟨1, seq, hmono, hmem⟩
  simpa [seq, hausdorffEDist_comm] using hle

/-- Canonical `NonemptyCompacts ℝ` wrapper for a set-valued map $F : \mathbb{R} \to \mathrm{Set}\
\mathbb{R}$ with nonempty compact values on $[a, b]$. -/
def toNonemptyCompactsOn (F : ℝ → Set ℝ) {a b : ℝ}
    (h_ne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (h_comp : ∀ t ∈ Icc a b, IsCompact (F t))
    (x₀ : ℝ) (t : ℝ) : NonemptyCompacts ℝ :=
  if ht : t ∈ Icc a b then
    ⟨⟨F t, h_comp t ht⟩, h_ne t ht⟩
  else
    ⟨⟨{x₀}, isCompact_singleton⟩, singleton_nonempty x₀⟩

lemma toNonemptyCompactsOn_def (F : ℝ → Set ℝ) {a b : ℝ}
    (h_ne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (h_comp : ∀ t ∈ Icc a b, IsCompact (F t)) (x₀ : ℝ) :
    toNonemptyCompactsOn F h_ne h_comp x₀ =
      fun t : ℝ ↦ if ht : t ∈ Icc a b then
        ⟨⟨F t, h_comp t ht⟩, h_ne t ht⟩
      else
        ⟨⟨{x₀}, isCompact_singleton⟩, singleton_nonempty x₀⟩ := by rfl

@[simp]
theorem coe_toNonemptyCompactsOn_of_mem {F : ℝ → Set ℝ} {a b : ℝ}
    {h_ne : ∀ t ∈ Icc a b, (F t).Nonempty} {h_comp : ∀ t ∈ Icc a b, IsCompact (F t)}
    {x₀ t : ℝ} (ht : t ∈ Icc a b) :
    (toNonemptyCompactsOn F h_ne h_comp x₀ t : Set ℝ) = F t := by
  simp [toNonemptyCompactsOn, ht]

/-- On $[a, b]$, `setValuedEVariationOn F (Icc a b)` coincides with the Mathlib total variation
`eVariationOn` of `toNonemptyCompactsOn F h_ne h_comp x₀`. -/
theorem setValuedEVariationOn_eq_eVariationOn {F : ℝ → Set ℝ} {a b : ℝ}
    (h_ne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (h_comp : ∀ t ∈ Icc a b, IsCompact (F t)) (x₀ : ℝ) :
    setValuedEVariationOn F (Icc a b) =
      eVariationOn (toNonemptyCompactsOn F h_ne h_comp x₀) (Icc a b) := by
  rw [setValuedEVariationOn_def, eVariationOn]
  congr 1
  ext ⟨n, u, hu_mono, hu_mem⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change hausdorffEDist (F (u (i + 1))) (F (u i)) =
    hausdorffEDist (toNonemptyCompactsOn F h_ne h_comp x₀ (u (i + 1)) : Set ℝ)
      (toNonemptyCompactsOn F h_ne h_comp x₀ (u i) : Set ℝ)
  rw [coe_toNonemptyCompactsOn_of_mem (hu_mem (i + 1)),
    coe_toNonemptyCompactsOn_of_mem (hu_mem i)]

/-- On $[a, b]$, `IsHausdorffBoundedVariationOn F a b` is equivalent to `BoundedVariationOn` of
`toNonemptyCompactsOn F h_ne h_comp x₀`. -/
theorem isHausdorffBoundedVariationOn_iff_boundedVariationOn {F : ℝ → Set ℝ} {a b : ℝ}
    (h_ne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (h_comp : ∀ t ∈ Icc a b, IsCompact (F t)) (x₀ : ℝ) :
    IsHausdorffBoundedVariationOn F a b ↔
      BoundedVariationOn (toNonemptyCompactsOn F h_ne h_comp x₀) (Icc a b) := by
  rw [isHausdorffBoundedVariationOn_iff, BoundedVariationOn,
    setValuedEVariationOn_eq_eVariationOn h_ne h_comp x₀]

/-- On $[a, b]$, `IsHausdorffContinuousOn F a b` is equivalent to `ContinuousOn` of
`toNonemptyCompactsOn F h_ne h_comp x₀`. -/
theorem isHausdorffContinuousOn_iff_continuousOn {F : ℝ → Set ℝ} {a b : ℝ}
    (h_ne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (h_comp : ∀ t ∈ Icc a b, IsCompact (F t)) (x₀ : ℝ) :
    IsHausdorffContinuousOn F a b ↔
      ContinuousOn (toNonemptyCompactsOn F h_ne h_comp x₀) (Icc a b) := by
  rw [isHausdorffContinuousOn_iff, ContinuousOn]
  refine forall₂_congr fun u₀ hu₀ ↦ ?_
  rw [isHausdorffContinuousAtOn_iff_eps_delta, Metric.continuousWithinAt_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun u hu ↦ ?_
  rw [Real.dist_eq, TopologicalSpace.NonemptyCompacts.dist_eq,
    coe_toNonemptyCompactsOn_of_mem hu, coe_toNonemptyCompactsOn_of_mem hu₀]

/-! ### Definition 2.5: Lipschitz set-valued maps with respect to $H_d$ -/

/-- Definition 2.5 (`New_Arxiv_Version.tex:170-181`): a set-valued map
$F : [a, b] \rightrightarrows \mathbb{R}$ is Lipschitz on $[a, b]$ with Lipschitz constant
$L \ge 0$ (with respect to $H_d$) if $H_d(F(u), F(v)) \le L |u - v|$ for all $u, v \in [a, b]$. -/
def IsHausdorffLipschitzWithOn (L : ℝ) (F : ℝ → Set ℝ) (a b : ℝ) : Prop :=
  0 ≤ L ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, hausdorffDist (F u) (F v) ≤ L * |u - v|

lemma isHausdorffLipschitzWithOn_def (L : ℝ) (F : ℝ → Set ℝ) (a b : ℝ) :
    IsHausdorffLipschitzWithOn L F a b =
      (0 ≤ L ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, hausdorffDist (F u) (F v) ≤ L * |u - v|) := by rfl

@[simp]
theorem isHausdorffLipschitzWithOn_iff {L : ℝ} {F : ℝ → Set ℝ} {a b : ℝ} :
    IsHausdorffLipschitzWithOn L F a b ↔
      0 ≤ L ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, hausdorffDist (F u) (F v) ≤ L * |u - v| := by rfl

/-- Definition 2.5 (`New_Arxiv_Version.tex:170-181`): a set-valued map
$F : [a, b] \rightrightarrows \mathbb{R}$ is Lipschitz on $[a, b]$ with respect to $H_d$ if it
admits a Lipschitz constant $L \ge 0$. -/
def IsHausdorffLipschitzOn (F : ℝ → Set ℝ) (a b : ℝ) : Prop :=
  ∃ L : ℝ, IsHausdorffLipschitzWithOn L F a b

lemma isHausdorffLipschitzOn_def (F : ℝ → Set ℝ) (a b : ℝ) :
    IsHausdorffLipschitzOn F a b = ∃ L : ℝ, IsHausdorffLipschitzWithOn L F a b := by rfl

@[simp]
theorem isHausdorffLipschitzOn_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsHausdorffLipschitzOn F a b ↔ ∃ L : ℝ, IsHausdorffLipschitzWithOn L F a b := by rfl

/-- For nonempty compact-valued $F$ on $[a, b]$, `IsHausdorffLipschitzWithOn (K : ℝ) F a b` is
equivalent to `LipschitzOnWith K (toNonemptyCompactsOn F h_ne h_comp x₀) (Icc a b)`. -/
theorem isHausdorffLipschitzWithOn_iff_lipschitzOnWith {F : ℝ → Set ℝ} {a b : ℝ}
    (h_ne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (h_comp : ∀ t ∈ Icc a b, IsCompact (F t)) (x₀ : ℝ) (K : ℝ≥0) :
    IsHausdorffLipschitzWithOn (K : ℝ) F a b ↔
      LipschitzOnWith K (toNonemptyCompactsOn F h_ne h_comp x₀) (Icc a b) := by
  rw [isHausdorffLipschitzWithOn_iff, lipschitzOnWith_iff_dist_le_mul]
  simp only [NNReal.coe_nonneg, true_and]
  refine forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ ?_
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_toNonemptyCompactsOn_of_mem hu,
    coe_toNonemptyCompactsOn_of_mem hv, Real.dist_eq]

/-! ### Definition 2.7: Non-negative set-valued mappings -/

/-- Definition 2.7 (`New_Arxiv_Version.tex:201-202`): a set-valued mapping
$F : [a, b] \rightrightarrows \mathbb{R}$ is non-negative on $[a, b]$ if $w \ge 0$ for every
$u \in [a, b]$ and $w \in F(u)$. -/
def IsNonnegSetValuedOn (F : ℝ → Set ℝ) (a b : ℝ) : Prop :=
  ∀ u ∈ Icc a b, ∀ w ∈ F u, 0 ≤ w

lemma isNonnegSetValuedOn_def (F : ℝ → Set ℝ) (a b : ℝ) :
    IsNonnegSetValuedOn F a b = ∀ u ∈ Icc a b, ∀ w ∈ F u, 0 ≤ w := by rfl

@[simp]
theorem isNonnegSetValuedOn_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsNonnegSetValuedOn F a b ↔ ∀ u ∈ Icc a b, ∀ w ∈ F u, 0 ≤ w := by rfl

/-! ### Definition 2.8, Note 2.9, and Remark 2.10: Bounded set-valued maps -/

/-- Definition 2.8 (`\label{Bound}`, `New_Arxiv_Version.tex:206-209`): a set-valued map
$F : [a, b] \rightrightarrows \mathbb{R}$ is bounded on $[a, b]$ if
$\sup_{u \in [a, b]} H_d(F(u), \{0\}) < \infty$ (formulated with `Metric.hausdorffEDist` so that
unbounded fiber sets with `hausdorffEDist (F u) {0} = ⊤` are not conflated with `0` by
`ENNReal.toReal`). -/
def IsBoundedSetValuedOn (F : ℝ → Set ℝ) (a b : ℝ) : Prop :=
  (⨆ u ∈ Icc a b, hausdorffEDist (F u) {0}) < ⊤

lemma isBoundedSetValuedOn_def (F : ℝ → Set ℝ) (a b : ℝ) :
    IsBoundedSetValuedOn F a b = ((⨆ u ∈ Icc a b, hausdorffEDist (F u) {0}) < ⊤) := by rfl

@[simp]
theorem isBoundedSetValuedOn_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsBoundedSetValuedOn F a b ↔ (⨆ u ∈ Icc a b, hausdorffEDist (F u) {0}) < ⊤ := by rfl

/-- Boundedness of $F$ on $[a, b]$ (`IsBoundedSetValuedOn`) automatically entails nonemptiness of
$F(u)$ for every $u \in [a, b]$, matching v2 Definition 2.8 (`New_Arxiv_Version.tex:206-209`). -/
theorem IsBoundedSetValuedOn.nonempty_of_mem {F : ℝ → Set ℝ} {a b u : ℝ}
    (hbdd : IsBoundedSetValuedOn F a b) (hu : u ∈ Icc a b) : (F u).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have htop : hausdorffEDist (F u) {0} = ⊤ := by
    rw [h, hausdorffEDist_comm]
    exact hausdorffEDist_empty (singleton_nonempty 0)
  have hle : hausdorffEDist (F u) {0} ≤ ⨆ v ∈ Icc a b, hausdorffEDist (F v) {0} :=
    le_iSup₂ (f := fun v _ ↦ hausdorffEDist (F v) {0}) u hu
  rw [htop, top_le_iff] at hle
  exact (isBoundedSetValuedOn_iff.mp hbdd).ne hle

/-- Note 2.9 (`\label{nt2.8}`, `New_Arxiv_Version.tex:210-216`): for any nonempty subset
$A \subseteq \mathbb{R}$, `hausdorffEDist A {0} = ⨆ x ∈ A, ENNReal.ofReal |x|`. -/
theorem hausdorffEDist_singleton_zero {A : Set ℝ} (hA : A.Nonempty) :
    hausdorffEDist A {0} = ⨆ x ∈ A, ENNReal.ofReal |x| := by
  rw [hausdorffEDist_def]
  have h1 : (⨆ x ∈ A, infEDist x {(0 : ℝ)}) = ⨆ x ∈ A, ENNReal.ofReal |x| := by
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
    rw [infEDist_singleton, edist_dist, Real.dist_eq, sub_zero]
  have h2 : (⨆ y ∈ ({(0 : ℝ)} : Set ℝ), infEDist y A) ≤ ⨆ x ∈ A, ENNReal.ofReal |x| := by
    obtain ⟨x₀, hx₀⟩ := hA
    simp only [iSup_singleton]
    calc infEDist (0 : ℝ) A ≤ edist (0 : ℝ) x₀ := infEDist_le_edist_of_mem hx₀
      _ = ENNReal.ofReal |x₀| := by rw [edist_dist, Real.dist_eq, zero_sub, abs_neg]
      _ ≤ ⨆ x ∈ A, ENNReal.ofReal |x| := le_iSup₂ (f := fun x _ ↦ ENNReal.ofReal |x|) x₀ hx₀
  rw [h1, max_eq_left h2]

/-- Note 2.9 (`\label{nt2.8}`, `New_Arxiv_Version.tex:210-216`): for any nonempty bounded subset
$A \subseteq \mathbb{R}$, $H_d(A, \{0\}) = \sup_{x \in A} |x|$. -/
theorem hausdorffDist_singleton_zero_eq_sSup_abs {A : Set ℝ} (hA_ne : A.Nonempty)
    (hA_bdd : Bornology.IsBounded A) :
    hausdorffDist A {0} = sSup ((fun x : ℝ ↦ |x|) '' A) := by
  obtain ⟨M, hM⟩ := hA_bdd.subset_closedBall 0
  have hbdd : BddAbove ((fun x : ℝ ↦ |x|) '' A) := by
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxM : |x| ≤ M := by simpa [Metric.mem_closedBall, Real.dist_eq] using hM hx
    exact hxM.trans (le_max_left _ _)
  have hfin : hausdorffEDist A {0} ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne (singleton_nonempty 0) hA_bdd
      Bornology.isBounded_singleton
  apply le_antisymm
  · rw [hausdorffDist, hausdorffEDist_singleton_zero hA_ne]
    refine ENNReal.toReal_le_of_le_ofReal
      (Real.sSup_nonneg' ⟨|hA_ne.some|, ⟨hA_ne.some, hA_ne.some_mem, rfl⟩, abs_nonneg _⟩) ?_
    refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  · refine csSup_le (hA_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hinf : infDist x ({(0 : ℝ)} : Set ℝ) = |x| := by
      rw [infDist_singleton, Real.dist_eq, sub_zero]
    rw [← hinf]
    exact infDist_le_hausdorffDist_of_mem hx hfin

/-- Note 2.9, Equation (2.1) (`\label{Eq1}`, `New_Arxiv_Version.tex:217-220`): for a set-valued
map $F : [a, b] \rightrightarrows \mathbb{R}$ with nonempty values on $[a, b]$, $F$ is bounded on
$[a, b]$ if and only if there exists $M \ge 0$ such that $|x| \le M$ for all $u \in [a, b]$ and
$x \in F(u)$. -/
theorem isBoundedSetValuedOn_iff_exists_abs_le {F : ℝ → Set ℝ} {a b : ℝ}
    (hne : ∀ u ∈ Icc a b, (F u).Nonempty) :
    IsBoundedSetValuedOn F a b ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc a b, ∀ x ∈ F u, |x| ≤ M := by
  rw [isBoundedSetValuedOn_iff]
  constructor
  · intro hlt
    set S := ⨆ u ∈ Icc a b, hausdorffEDist (F u) {0}
    refine ⟨S.toReal, ENNReal.toReal_nonneg, fun u hu x hx ↦ ?_⟩
    have hu_le : hausdorffEDist (F u) {0} ≤ S :=
      le_iSup₂ (f := fun u _ ↦ hausdorffEDist (F u) {0}) u hu
    rw [hausdorffEDist_singleton_zero (hne u hu)] at hu_le
    have hx_le : ENNReal.ofReal |x| ≤ S :=
      (le_iSup₂ (f := fun x _ ↦ ENNReal.ofReal |x|) x hx).trans hu_le
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hx_le
  · rintro ⟨M, _, hM⟩
    refine lt_of_le_of_lt (b := ENNReal.ofReal M) ?_ ENNReal.ofReal_lt_top
    refine iSup₂_le fun u hu ↦ ?_
    rw [hausdorffEDist_singleton_zero (hne u hu)]
    exact iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (hM u hu x hx)

/-- For a set-valued map $F$ with nonempty values on $[a, b]$, if $F(u)$ is bounded by $M \ge 0$,
then $H_d(F(u), \{0\}) \le M$. -/
theorem hausdorffDist_singleton_zero_le_of_abs_le {F : ℝ → Set ℝ} {u M : ℝ}
    (hne : (F u).Nonempty) (hM_nn : 0 ≤ M) (hM : ∀ x ∈ F u, |x| ≤ M) :
    hausdorffDist (F u) {0} ≤ M := by
  rw [hausdorffDist, hausdorffEDist_singleton_zero hne]
  refine ENNReal.toReal_le_of_le_ofReal hM_nn ?_
  exact iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (hM x hx)

/-- Remark 2.10 (`New_Arxiv_Version.tex:223-227`): unlike a single-valued constant map, the
constant set-valued map $F : [0, 1] \rightrightarrows \mathbb{R}$ defined by $F(u) = [0, \infty)$
is not bounded on $[0, 1]$. -/
theorem not_isBoundedSetValuedOn_const_Ici :
    ¬ IsBoundedSetValuedOn (fun _ : ℝ ↦ Ici (0 : ℝ)) 0 1 := by
  rw [isBoundedSetValuedOn_iff_exists_abs_le fun _ _ ↦ nonempty_Ici]
  rintro ⟨M, hM_nn, hM⟩
  have hmem : M + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
  have h1 : |M + 1| ≤ M := hM 0 ⟨le_rfl, zero_le_one⟩ (M + 1) hmem
  rw [abs_of_pos (by linarith)] at h1
  linarith

/-! ### Definition 2.11: Measurable, integrable, and pointwise selections of set-valued maps -/

/-- Pointwise selection of a set-valued map $F$ on $[a, b]$: $f(u) \in F(u)$ for every
$u \in [a, b]$ (used for continuous, BV, and Lipschitz selections in Section 3). -/
def IsSelectionOn (F : ℝ → Set ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ u ∈ Icc a b, f u ∈ F u

lemma isSelectionOn_def (F : ℝ → Set ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    IsSelectionOn F f a b = ∀ u ∈ Icc a b, f u ∈ F u := by rfl

@[simp]
theorem isSelectionOn_iff {F : ℝ → Set ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    IsSelectionOn F f a b ↔ ∀ u ∈ Icc a b, f u ∈ F u := by rfl

/-- Definition 2.11 (`New_Arxiv_Version.tex:228-236`): a Lebesgue-measurable function
$f : [a, b] \to \mathbb{R}$ is a measurable selection of $F$ on $[a, b]$ if $f(t) \in F(t)$ for
almost every $t \in [a, b]$. -/
def IsMeasurableSelectionOn (F : ℝ → Set ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Icc a b)) ∧
    ∀ᵐ t ∂(volume.restrict (Icc a b)), f t ∈ F t

lemma isMeasurableSelectionOn_def (F : ℝ → Set ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    IsMeasurableSelectionOn F f a b =
      (AEStronglyMeasurable f (volume.restrict (Icc a b)) ∧
        ∀ᵐ t ∂(volume.restrict (Icc a b)), f t ∈ F t) := by rfl

@[simp]
theorem isMeasurableSelectionOn_iff {F : ℝ → Set ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    IsMeasurableSelectionOn F f a b ↔
      AEStronglyMeasurable f (volume.restrict (Icc a b)) ∧
        ∀ᵐ t ∂(volume.restrict (Icc a b)), f t ∈ F t := by rfl

/-- Definition 2.11 (`New_Arxiv_Version.tex:228-236`): an integrable selection of $F$ on $[a, b]$
is a measurable selection $f \in L^1([a, b])$, i.e., `IntegrableOn f (Icc a b) volume` and
$f(t) \in F(t)$ for almost every $t \in [a, b]$. -/
def IsIntegrableAESelectionOn (F : ℝ → Set ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  IntegrableOn f (Icc a b) volume ∧ ∀ᵐ t ∂(volume.restrict (Icc a b)), f t ∈ F t

lemma isIntegrableAESelectionOn_def (F : ℝ → Set ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    IsIntegrableAESelectionOn F f a b =
      (IntegrableOn f (Icc a b) volume ∧
        ∀ᵐ t ∂(volume.restrict (Icc a b)), f t ∈ F t) := by rfl

@[simp]
theorem isIntegrableAESelectionOn_iff {F : ℝ → Set ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    IsIntegrableAESelectionOn F f a b ↔
      IntegrableOn f (Icc a b) volume ∧
        ∀ᵐ t ∂(volume.restrict (Icc a b)), f t ∈ F t := by rfl

theorem IsIntegrableAESelectionOn.integrableOn {F : ℝ → Set ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsIntegrableAESelectionOn F f a b) : IntegrableOn f (Icc a b) volume :=
  hf.1

theorem IsIntegrableAESelectionOn.isMeasurableSelectionOn {F : ℝ → Set ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsIntegrableAESelectionOn F f a b) : IsMeasurableSelectionOn F f a b :=
  ⟨hf.1.aestronglyMeasurable, hf.2⟩

theorem IsIntegrableAESelectionOn.ae_mem {F : ℝ → Set ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsIntegrableAESelectionOn F f a b) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), f t ∈ F t :=
  hf.2

end Papers.arxiv_2512_23584

end
