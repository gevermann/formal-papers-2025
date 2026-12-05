module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Konstantin Avrachenkov,
   Carlos Hoppen, Hariprasad Manjunath, Lucas Siviero Sibemberg, "Multi-Community Spectral
   Clustering for Geometric Graphs", arXiv:2508.00893 (v1), https://arxiv.org/abs/2508.00893.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Soft Geometric Block Model Definitions and Canonical Carriers

Core definitions and foundational probability/spectral API for *Multi-Community Spectral Clustering
for Geometric Graphs* (`arXiv:2508.00893v1`):

* `UpperPair`, `EdgeConfig`, `edgeBit`, `graphOfEdges`, `adjMatrixOfEdges`: undirected simple
  graphs on `Fin n` parameterized by upper-triangular edge bits.
* `sgbmKernel`, `sgbmVertexMeasure`, `sgbmEdgeMeasure`, `sgbmEdgeKernel`, `sgbmJointMeasure`:
  the Soft Geometric Block Model (SGBM) on the flat torus `UnitAddTorus (Fin d)` built via
  `Measure.compProd` from uniform Haar measure and Bernoulli edge product measures.
* `hasLaw_starEdge`, `iIndepFun_starEdge`: unconditional joint independence of edges incident to a
  fixed vertex under the joint SGBM law, via Haar translation invariance.
* `realFourierCoeff`, `expectedDensity`, `spectralMeasureN`, `limitingSpectralMeasure`: torus
  Fourier coefficients, expected intra-community and inter-community edge densities `μ_in`/`μ_out`,
  normalized empirical spectral measure `μ_n`, and limiting counting measure `μ`.
* `IsBalancedAssignment`, `canonicalAssignment`, `expectedBlockMatrix`, `AssignmentEquiv`,
  `absClassificationError`, `hammingLossRate`, `kMeansWCSS`, `IsApproxKMeans`, `IsAlg1Output`,
  `localRefinement`, `TendstoAAS`: balanced community assignments, block expectation matrix `B_σ`,
  relabeling-invariant Hamming loss, approximate `k`-means, Algorithms 1 and 2, and `a.a.s.`.
* `example1LambdaStar_eq`: exact sanity check verifying `λ_* = 160` in Example 1.1.

## Source correspondence

- `main.tex:183-235`: SGBM edge law, GBM kernel, and Hamming loss.
- `main.tex:291-334`:
  Algorithms 1 and 2 (with neighbor-plurality refinement in Algorithm 2) and Example 1.1 setup.
- `main.tex:364-405`: Fourier modes, `μ_n`,
  and `μ`.
- `main.tex:451-458`: expected block matrix `B_σ`.
- `main.tex:1110-1119`: `(1 + ε)`-approximate
  `k`-means formulation.

## Formalization Notes

Algorithm 2 (`main.tex:323`) omits adjacency `A_{ij}` in its displayed formula, and Theorems
1.2(c) and 2.3(c) (`main.tex:281,436`) state "most neighbors" (`> 50%`) rather than neighbor
plurality (`k ≥ 3`). `localRefinement` formalizes the intended neighbor-plurality rule proved in
Section 5 (`main.tex:1333-1348`).
-/

public section

namespace Papers.arxiv_2508_00893

open MeasureTheory ProbabilityTheory SimpleGraph Matrix UnitAddTorus
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius

/-! ### Undirected graphs and upper-triangular edge configurations -/

/-- Upper-triangular vertex pairs `(i, j)` with `i < j` indexing undirected graph edges on
`Fin n`. -/
abbrev UpperPair (n : ℕ) : Type := { p : Fin n × Fin n // p.1 < p.2 }

/-- Configuration of undirected edge indicators on `Fin n`, carrying canonical discrete
product `MeasurableSpace` and `Fintype` instances. -/
abbrev EdgeConfig (n : ℕ) : Type := UpperPair n → Bool

/-- Lookup of the symmetric edge bit between `i` and `j` from an upper-triangular configuration `ω`,
returning `false` on the diagonal `i = j`. -/
def edgeBit {n : ℕ} (ω : EdgeConfig n) (i j : Fin n) : Bool :=
  if h₁ : i < j then ω ⟨(i, j), h₁⟩
  else if h₂ : j < i then ω ⟨(j, i), h₂⟩
  else false

theorem edgeBit_def {n : ℕ} (ω : EdgeConfig n) (i j : Fin n) :
    edgeBit ω i j =
      if h₁ : i < j then ω ⟨(i, j), h₁⟩
      else if h₂ : j < i then ω ⟨(j, i), h₂⟩
      else false := by rfl

@[simp]
theorem edgeBit_self {n : ℕ} (ω : EdgeConfig n) (i : Fin n) : edgeBit ω i i = false := by
  simp [edgeBit]

theorem edgeBit_symm {n : ℕ} (ω : EdgeConfig n) (i j : Fin n) :
    edgeBit ω i j = edgeBit ω j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [edgeBit, h, not_lt_of_gt h]
  · rfl
  · simp [edgeBit, h, not_lt_of_gt h]

theorem edgeBit_lt {n : ℕ} (ω : EdgeConfig n) {i j : Fin n} (hij : i < j) :
    edgeBit ω i j = ω ⟨(i, j), hij⟩ := by
  simp [edgeBit, hij]

theorem edgeBit_gt {n : ℕ} (ω : EdgeConfig n) {i j : Fin n} (hji : j < i) :
    edgeBit ω i j = ω ⟨(j, i), hji⟩ := by
  simp [edgeBit, hji, not_lt_of_gt hji]

/-- Simple graph on `Fin n` determined by an edge configuration `ω`. -/
def graphOfEdges {n : ℕ} (ω : EdgeConfig n) : SimpleGraph (Fin n) where
  Adj i j := edgeBit ω i j = true
  symm := ⟨fun _ _ h ↦ by simpa [edgeBit_symm] using h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

@[simp]
theorem graphOfEdges_adj_iff {n : ℕ} (ω : EdgeConfig n) (i j : Fin n) :
    (graphOfEdges ω).Adj i j ↔ edgeBit ω i j = true := by rfl

/-- Real `{0, 1}`-valued adjacency matrix of `graphOfEdges ω`. -/
noncomputable def adjMatrixOfEdges {n : ℕ} (ω : EdgeConfig n) : Matrix (Fin n) (Fin n) ℝ :=
  by classical exact (graphOfEdges ω).adjMatrix ℝ

theorem adjMatrixOfEdges_def {n : ℕ} (ω : EdgeConfig n) :
    adjMatrixOfEdges ω = by classical exact (graphOfEdges ω).adjMatrix ℝ := by rfl

@[simp]
theorem adjMatrixOfEdges_apply {n : ℕ} (ω : EdgeConfig n) (i j : Fin n) :
    adjMatrixOfEdges ω i j = if edgeBit ω i j then 1 else 0 := by
  classical
  rw [adjMatrixOfEdges_def, SimpleGraph.adjMatrix_apply]
  simp

theorem isHermitian_adjMatrixOfEdges {n : ℕ} (ω : EdgeConfig n) :
    (adjMatrixOfEdges ω).IsHermitian := by
  ext i j
  simp [edgeBit_symm]

theorem adjMatrixOfEdges_diag {n : ℕ} (ω : EdgeConfig n) (i : Fin n) :
    adjMatrixOfEdges ω i i = 0 := by
  simp

theorem adjMatrixOfEdges_mem_zero_one {n : ℕ} (ω : EdgeConfig n) (i j : Fin n) :
    adjMatrixOfEdges ω i j = 0 ∨ adjMatrixOfEdges ω i j = 1 := by
  cases h : edgeBit ω i j <;> simp [h]

theorem adjMatrixOfEdges_mem_Icc {n : ℕ} (ω : EdgeConfig n) (i j : Fin n) :
    adjMatrixOfEdges ω i j ∈ Set.Icc (0 : ℝ) 1 := by
  rcases adjMatrixOfEdges_mem_zero_one ω i j with h | h <;> rw [h] <;> norm_num

theorem measurable_edgeBit {n : ℕ} (i j : Fin n) :
    Measurable (fun ω : EdgeConfig n ↦ edgeBit ω i j) := by
  simp only [edgeBit_def]
  split_ifs with h₁ h₂
  · exact measurable_pi_apply (⟨(i, j), h₁⟩ : UpperPair n)
  · exact measurable_pi_apply (⟨(j, i), h₂⟩ : UpperPair n)
  · exact measurable_const

theorem measurable_adjMatrixOfEdges {n : ℕ} :
    Measurable (fun ω : EdgeConfig n ↦ adjMatrixOfEdges ω) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have hm : Measurable (fun ω : EdgeConfig n ↦ if edgeBit ω i j = true then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun (measurable_edgeBit i j) measurable_const)
      measurable_const measurable_const
  simpa using hm

/-! ### SGBM connectivity kernel and joint `(X, G)` probability space -/

/-- The SGBM edge connectivity probability `F(x, c₁, c₂)` defined by `F_in x` when `c₁ = c₂`
and `F_out x` otherwise. -/
def sgbmKernel {d k : ℕ} (F_in F_out : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (c₁ c₂ : Fin k) : ℝ :=
  if c₁ = c₂ then F_in x else F_out x

theorem sgbmKernel_def {d k : ℕ} (F_in F_out : UnitAddTorus (Fin d) → ℝ) :
    sgbmKernel (k := k) F_in F_out = fun x c₁ c₂ ↦ if c₁ = c₂ then F_in x else F_out x := by
  rfl

@[simp]
theorem sgbmKernel_self {d k : ℕ} (F_in F_out : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (c : Fin k) :
    sgbmKernel F_in F_out x c c = F_in x := by
  simp [sgbmKernel]

@[simp]
theorem sgbmKernel_of_ne {d k : ℕ} (F_in F_out : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) {c₁ c₂ : Fin k} (h : c₁ ≠ c₂) :
    sgbmKernel F_in F_out x c₁ c₂ = F_out x := by
  simp [sgbmKernel, h]

theorem sgbmKernel_symm_comm {d k : ℕ} (F_in F_out : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (c₁ c₂ : Fin k) :
    sgbmKernel F_in F_out x c₁ c₂ = sgbmKernel F_in F_out x c₂ c₁ := by
  by_cases h : c₁ = c₂
  · subst h; rfl
  · simp [sgbmKernel, h, Ne.symm h]

theorem sgbmKernel_mem_Icc {d k : ℕ} {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (x : UnitAddTorus (Fin d)) (c₁ c₂ : Fin k) :
    sgbmKernel F_in F_out x c₁ c₂ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : c₁ = c₂
  · simpa [sgbmKernel, h] using h_in x
  · simpa [sgbmKernel, h] using h_out x

theorem sgbmKernel_neg {d k : ℕ} {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in (-x) = F_in x) (h_out : ∀ x, F_out (-x) = F_out x)
    (x : UnitAddTorus (Fin d)) (c₁ c₂ : Fin k) :
    sgbmKernel F_in F_out (-x) c₁ c₂ = sgbmKernel F_in F_out x c₁ c₂ := by
  by_cases h : c₁ = c₂ <;> simp [sgbmKernel, h, h_in x, h_out x]

/-- Connectivity probability for an upper-triangular pair `(i, j)` wrapped in `unitInterval`. -/
def sgbmEdgeProb {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → UnitAddTorus (Fin d)) (p : UpperPair n) : unitInterval :=
  ⟨sgbmKernel F_in F_out (X p.1.1 - X p.1.2) (σ p.1.1) (σ p.1.2),
    sgbmKernel_mem_Icc h_in h_out _ _ _⟩

@[simp]
theorem sgbmEdgeProb_coe {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → UnitAddTorus (Fin d)) (p : UpperPair n) :
    (sgbmEdgeProb σ h_in h_out X p : ℝ) =
      sgbmKernel F_in F_out (X p.1.1 - X p.1.2) (σ p.1.1) (σ p.1.2) := by rfl

/-- Uniform Haar product measure for vertex positions `(X₁, ..., Xₙ)` on `(T^d)^n`. -/
noncomputable def sgbmVertexMeasure (d n : ℕ) : Measure (Fin n → UnitAddTorus (Fin d)) :=
  Measure.pi fun _ ↦ volume

theorem sgbmVertexMeasure_def (d n : ℕ) :
    sgbmVertexMeasure d n =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure (UnitAddTorus (Fin d)))) := by rfl

noncomputable instance instIsProbabilityMeasure_sgbmVertexMeasure (d n : ℕ) :
    IsProbabilityMeasure (sgbmVertexMeasure d n) := by
  rw [sgbmVertexMeasure_def]
  infer_instance

/-- Conditional distribution of the edge configuration `ω : EdgeConfig n` given vertex positions
`X : Fin n → UnitAddTorus (Fin d)`. -/
noncomputable def sgbmEdgeMeasure {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → UnitAddTorus (Fin d)) : Measure (EdgeConfig n) :=
  Measure.pi fun p ↦ ProbabilityTheory.bernoulliMeasure true false (sgbmEdgeProb σ h_in h_out X p)

theorem sgbmEdgeMeasure_def {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → UnitAddTorus (Fin d)) :
    sgbmEdgeMeasure σ h_in h_out X =
      Measure.pi fun p ↦ ProbabilityTheory.bernoulliMeasure true false
        (sgbmEdgeProb σ h_in h_out X p) := by rfl

noncomputable instance instIsProbabilityMeasure_sgbmEdgeMeasure {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → UnitAddTorus (Fin d)) :
    IsProbabilityMeasure (sgbmEdgeMeasure σ h_in h_out X) := by
  rw [sgbmEdgeMeasure_def]
  infer_instance

/-- Exact product probability formula `(1)` for a fixed graph `ω` given `X`. -/
theorem sgbmEdgeMeasure_singleton_real {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → UnitAddTorus (Fin d)) (ω : EdgeConfig n) :
    (sgbmEdgeMeasure σ h_in h_out X).real {ω} =
      ∏ p : UpperPair n,
        (if ω p then (sgbmEdgeProb σ h_in h_out X p : ℝ)
         else 1 - (sgbmEdgeProb σ h_in h_out X p : ℝ)) := by
  have hpi : {ω} = Set.univ.pi (fun p ↦ ({ω p} : Set Bool)) := by
    ext η; simp [funext_iff]
  rw [sgbmEdgeMeasure_def, Measure.real_def, hpi, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  cases h : ω p
  · simp only [← Measure.real_def, Bool.false_eq_true, ↓reduceIte]
    exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) rfl
  · simp only [← Measure.real_def, ↓reduceIte]
    exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by simp)

/-- Conditional on `X`, the real edge indicators `1_{ω p}` are jointly independent under
`sgbmEdgeMeasure`. -/
theorem iIndepFun_edgeBit_cond {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → UnitAddTorus (Fin d)) :
    iIndepFun (fun p (ω : EdgeConfig n) ↦ if ω p then (1 : ℝ) else 0)
      (sgbmEdgeMeasure σ h_in h_out X) := by
  rw [sgbmEdgeMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi
    (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0) fun _ ↦
      (measurable_of_countable _).aemeasurable

private lemma measurable_sgbmEdgeProb {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (p : UpperPair n) :
    Measurable (fun X : Fin n → UnitAddTorus (Fin d) ↦ (sgbmEdgeProb σ h_in h_out X p : ℝ)) := by
  have hsub : Measurable (fun X : Fin n → UnitAddTorus (Fin d) ↦ X p.1.1 - X p.1.2) :=
    (measurable_pi_apply p.1.1).sub (measurable_pi_apply p.1.2)
  by_cases h : σ p.1.1 = σ p.1.2
  · simpa [sgbmEdgeProb, sgbmKernel, h, Function.comp_def] using hm_in.comp hsub
  · simpa [sgbmEdgeProb, sgbmKernel, h, Function.comp_def] using hm_out.comp hsub

/-- Markov kernel from vertex positions `X` to undirected edge configurations `EdgeConfig n`. -/
noncomputable def sgbmEdgeKernel {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.Kernel (Fin n → UnitAddTorus (Fin d)) (EdgeConfig n) where
  toFun X := sgbmEdgeMeasure σ h_in h_out X
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hs : ∀ X, sgbmEdgeMeasure σ h_in h_out X s =
        ∑ ω ∈ Finset.univ.filter (· ∈ s),
          ENNReal.ofReal ((sgbmEdgeMeasure σ h_in h_out X).real {ω}) := by
      intro X
      have hf : (Finset.univ.filter (· ∈ s) : Set (EdgeConfig n)) = s := by
        ext ω; simp
      calc sgbmEdgeMeasure σ h_in h_out X s
          = sgbmEdgeMeasure σ h_in h_out X
              ((Finset.univ.filter (· ∈ s) : Finset (EdgeConfig n)) : Set (EdgeConfig n)) := by
              rw [hf]
        _ = ∑ ω ∈ Finset.univ.filter (· ∈ s), sgbmEdgeMeasure σ h_in h_out X {ω} :=
              (sum_measure_singleton).symm
        _ = ∑ ω ∈ Finset.univ.filter (· ∈ s),
              ENNReal.ofReal ((sgbmEdgeMeasure σ h_in h_out X).real {ω}) := by
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hs]
    refine Finset.measurable_sum _ fun ω _ ↦ Measurable.ennreal_ofReal ?_
    simp_rw [sgbmEdgeMeasure_singleton_real]
    refine Finset.measurable_prod _ fun p _ ↦ ?_
    have hm := measurable_sgbmEdgeProb σ hm_in hm_out h_in h_out p
    cases h : ω p
    · simpa [Pi.sub_def] using (measurable_const (a := (1 : ℝ))).sub hm
    · simpa using hm

@[simp]
theorem sgbmEdgeKernel_apply {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → UnitAddTorus (Fin d)) :
    sgbmEdgeKernel σ hm_in hm_out h_in h_out X = sgbmEdgeMeasure σ h_in h_out X := by rfl

noncomputable instance instIsMarkovKernel_sgbmEdgeKernel {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.IsMarkovKernel (sgbmEdgeKernel σ hm_in hm_out h_in h_out) :=
  ⟨fun X ↦ instIsProbabilityMeasure_sgbmEdgeMeasure σ h_in h_out X⟩

/-- Joint probability measure of `(X, ω)` for an `n`-vertex SGBM with community assignment `σ`. -/
noncomputable def sgbmJointMeasure {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    Measure ((Fin n → UnitAddTorus (Fin d)) × EdgeConfig n) :=
  sgbmVertexMeasure d n ⊗ₘ sgbmEdgeKernel σ hm_in hm_out h_in h_out

theorem sgbmJointMeasure_def {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    sgbmJointMeasure σ hm_in hm_out h_in h_out =
      sgbmVertexMeasure d n ⊗ₘ sgbmEdgeKernel σ hm_in hm_out h_in h_out := by rfl

noncomputable instance instIsProbabilityMeasure_sgbmJointMeasure {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (sgbmJointMeasure σ hm_in hm_out h_in h_out) := by
  rw [sgbmJointMeasure_def]
  infer_instance

theorem integral_sgbmJointMeasure {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n → E}
    (hf : Integrable f (sgbmJointMeasure σ hm_in hm_out h_in h_out)) :
    ∫ p, f p ∂sgbmJointMeasure σ hm_in hm_out h_in h_out =
      ∫ X, (∫ ω, f (X, ω) ∂sgbmEdgeMeasure σ h_in h_out X) ∂sgbmVertexMeasure d n := by
  rw [sgbmJointMeasure_def] at hf ⊢
  simpa using Measure.integral_compProd hf

theorem sgbmJointMeasure_fst {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    (sgbmJointMeasure σ hm_in hm_out h_in h_out).fst = sgbmVertexMeasure d n := by
  rw [sgbmJointMeasure_def]
  exact Measure.fst_compProd _ _

/-! ### Expected edge densities and unconditional star-edge independence -/

/-- Expected intra-community or inter-community edge density `∫ F` on `UnitAddTorus (Fin d)`. -/
noncomputable def expectedDensity {d : ℕ} (F : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∫ x, F x

theorem expectedDensity_def {d : ℕ} (F : UnitAddTorus (Fin d) → ℝ) :
    expectedDensity F = ∫ x, F x := by rfl

theorem expectedDensity_mem_Icc {d : ℕ} {F : UnitAddTorus (Fin d) → ℝ}
    (hm : Measurable F) (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) :
    expectedDensity F ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact integral_nonneg fun x ↦ (hF x).1
  · calc ∫ x, F x ≤ ∫ _ : UnitAddTorus (Fin d), (1 : ℝ) :=
          integral_mono (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hF x).1]; exact (hF x).2))
            (integrable_const 1) fun x ↦ (hF x).2
      _ = 1 := by simp

private def starPair {n : ℕ} (i : Fin n) (m : { j : Fin n // j ≠ i }) : UpperPair n :=
  if h : i < m.1 then ⟨(i, m.1), h⟩
  else ⟨(m.1, i), lt_of_le_of_ne (not_lt.mp h) m.2⟩

private lemma starPair_injective {n : ℕ} (i : Fin n) : Function.Injective (starPair i) := by
  intro a b hab
  dsimp [starPair] at hab
  split_ifs at hab with ha hb
  · exact Subtype.ext (congrArg (fun p : UpperPair n ↦ p.1.2) hab)
  · exfalso
    have h1 := congrArg (fun p : UpperPair n ↦ p.1.1) hab
    have h2 := congrArg (fun p : UpperPair n ↦ p.1.2) hab
    dsimp at h1 h2; omega
  · exfalso
    have h1 := congrArg (fun p : UpperPair n ↦ p.1.1) hab
    have h2 := congrArg (fun p : UpperPair n ↦ p.1.2) hab
    dsimp at h1 h2; omega
  · exact Subtype.ext (congrArg (fun p : UpperPair n ↦ p.1.1) hab)

private lemma edgeBit_starPair {n : ℕ} (ω : EdgeConfig n) (i : Fin n)
    (m : { j : Fin n // j ≠ i }) :
    edgeBit ω i m.1 = ω (starPair i m) := by
  dsimp [starPair]
  split_ifs with h
  · exact edgeBit_lt ω h
  · exact edgeBit_gt ω (lt_of_le_of_ne (not_lt.mp h) m.2)

private lemma lintegral_sub_haar {d : ℕ} (x₀ : UnitAddTorus (Fin d))
    (g : UnitAddTorus (Fin d) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y : UnitAddTorus (Fin d), g (x₀ - y) = ∫⁻ u : UnitAddTorus (Fin d), g u := by
  have h1 := Measure.measurePreserving_neg (volume : Measure (UnitAddTorus (Fin d)))
  have h2 := measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin d))) x₀
  have hsub : MeasurePreserving (fun y : UnitAddTorus (Fin d) ↦ x₀ - y) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using h2.comp h1
  exact hsub.lintegral_comp hg

private lemma lintegral_sub_right_haar {d : ℕ} (x₀ : UnitAddTorus (Fin d))
    (g : UnitAddTorus (Fin d) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y : UnitAddTorus (Fin d), g (y - x₀) = ∫⁻ u : UnitAddTorus (Fin d), g u := by
  have h2 := measurePreserving_add_right (volume : Measure (UnitAddTorus (Fin d))) (-x₀)
  simpa [sub_eq_add_neg] using h2.lintegral_comp hg

private lemma bernoulliMeasure_eq_add_ofReal (p : unitInterval) (S : Set Bool) :
    ProbabilityTheory.bernoulliMeasure true false p S =
      (by classical exact if true ∈ S then ENNReal.ofReal (p : ℝ) else 0) +
        (by classical exact if false ∈ S then ENNReal.ofReal (1 - (p : ℝ)) else 0) := by
  classical
  rw [ProbabilityTheory.bernoulliMeasure_apply p (MeasurableSet.of_discrete (s := S))]
  have hp1 : (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  have hp2 : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) =
      ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  by_cases hT : true ∈ S <;> by_cases hF : false ∈ S
  · simp [hT, hF, ← hp1, ← hp2, ← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm]
  · simp [hT, hF, hp1]
  · simp [hT, hF, hp2]
  · simp [hT, hF]

/-- Marginal edge probability `μ_in` or `μ_out` for edge `(i, m)` packaged in `unitInterval`. -/
noncomputable def starExpectedProb {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) (m : { j : Fin n // j ≠ i }) : unitInterval :=
  ⟨if σ i = σ m.1 then expectedDensity F_in else expectedDensity F_out, by
    split_ifs
    · exact expectedDensity_mem_Icc hm_in h_in
    · exact expectedDensity_mem_Icc hm_out h_out⟩

@[simp]
theorem starExpectedProb_coe {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) (m : { j : Fin n // j ≠ i }) :
    (starExpectedProb σ hm_in hm_out h_in h_out i m : ℝ) =
      if σ i = σ m.1 then expectedDensity F_in else expectedDensity F_out := by rfl

private lemma sgbmEdgeMeasure_star_rect {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) (s : { j : Fin n // j ≠ i } → Set Bool)
    (X : Fin n → UnitAddTorus (Fin d)) :
    sgbmEdgeMeasure σ h_in h_out X
        { ω : EdgeConfig n | ∀ m, edgeBit ω i m.1 ∈ s m } =
      ∏ m : { j : Fin n // j ≠ i },
        ProbabilityTheory.bernoulliMeasure true false (sgbmEdgeProb σ h_in h_out X (starPair i m))
          (s m) := by
  classical
  let t : UpperPair n → Set Bool := fun p ↦
    if h : p ∈ Set.range (starPair i) then s (Classical.choose h) else Set.univ
  have hrect : { ω : EdgeConfig n | ∀ m, edgeBit ω i m.1 ∈ s m } = Set.univ.pi t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, edgeBit_starPair]
    constructor
    · intro hω p
      dsimp [t]
      split_ifs with hp
      · have hspec : starPair i (Classical.choose hp) = p := Classical.choose_spec hp
        simpa [hspec] using hω (Classical.choose hp)
      · trivial
    · intro hω m
      have hm := hω (starPair i m)
      dsimp [t] at hm
      split_ifs at hm with hp
      · rwa [starPair_injective i (Classical.choose_spec hp)] at hm
      · exact absurd ⟨m, rfl⟩ hp
  rw [sgbmEdgeMeasure_def, hrect, Measure.pi_pi]
  have hprod :
      ∏ p : UpperPair n,
          ProbabilityTheory.bernoulliMeasure true false (sgbmEdgeProb σ h_in h_out X p) (t p) =
        ∏ p ∈ Finset.univ.image (starPair i),
          ProbabilityTheory.bernoulliMeasure true false (sgbmEdgeProb σ h_in h_out X p) (t p) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    have hnot : p ∉ Set.range (starPair i) := by simpa [Finset.mem_image] using hp
    dsimp [t]
    split_ifs with h
    · exact absurd h hnot
    · exact measure_univ
  rw [hprod, Finset.prod_image (fun a _ b _ h ↦ starPair_injective i h)]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  dsimp [t]
  split_ifs with hp
  · rw [starPair_injective i (Classical.choose_spec hp)]
  · exact absurd ⟨m, rfl⟩ hp

private lemma bernoulliMeasure_starPair_eq {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) (m : { j : Fin n // j ≠ i }) (S : Set Bool) (x₀ : UnitAddTorus (Fin d)) :
    ∫⁻ y : UnitAddTorus (Fin d),
        (ProbabilityTheory.bernoulliMeasure true false
          ⟨if i < m.1 then sgbmKernel F_in F_out (x₀ - y) (σ i) (σ m.1)
           else sgbmKernel F_in F_out (y - x₀) (σ m.1) (σ i), by
             split_ifs <;> exact sgbmKernel_mem_Icc h_in h_out _ _ _⟩) S =
      ProbabilityTheory.bernoulliMeasure true false
        (starExpectedProb σ hm_in hm_out h_in h_out i m) S := by
  classical
  let g : UnitAddTorus (Fin d) → ℝ := fun u ↦ if σ i = σ m.1 then F_in u else F_out u
  have hmg : Measurable g := by by_cases h : σ i = σ m.1 <;> simp [g, h, hm_in, hm_out]
  have hg : ∀ u, g u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦ by
    by_cases h : σ i = σ m.1 <;> simp [g, h, h_in u, h_out u]
  have hintg : Integrable g volume :=
    Integrable.of_bound hmg.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg u).1]; exact (hg u).2)
  have hint1g : Integrable (fun u ↦ 1 - g u) volume := (integrable_const 1).sub hintg
  let q : UnitAddTorus (Fin d) → ℝ := fun u ↦ if i < m.1 then g (x₀ - u) else g (u - x₀)
  have hmq : Measurable q := by
    dsimp [q]; split_ifs
    · exact hmg.comp (measurable_const.sub measurable_id)
    · exact hmg.comp (measurable_id.sub measurable_const)
  have hind : ∀ y : UnitAddTorus (Fin d),
      (ProbabilityTheory.bernoulliMeasure true false
        ⟨if i < m.1 then sgbmKernel F_in F_out (x₀ - y) (σ i) (σ m.1)
         else sgbmKernel F_in F_out (y - x₀) (σ m.1) (σ i), by
           split_ifs <;> exact sgbmKernel_mem_Icc h_in h_out _ _ _⟩) S =
      (if true ∈ S then ENNReal.ofReal (q y) else 0) +
        (if false ∈ S then ENNReal.ofReal (1 - q y) else 0) := by
    intro y
    rw [bernoulliMeasure_eq_add_ofReal]
    have hge : (if i < m.1 then sgbmKernel F_in F_out (x₀ - y) (σ i) (σ m.1)
        else sgbmKernel F_in F_out (y - x₀) (σ m.1) (σ i)) = q y := by
      dsimp [q, g]; split_ifs <;> simp [sgbmKernel, eq_comm, *]
    simp [hge]
  simp_rw [hind]
  have hm1 : Measurable (fun y ↦ if true ∈ S then ENNReal.ofReal (q y) else 0) := by
    by_cases hT : true ∈ S
    · simpa [hT] using hmq.ennreal_ofReal
    · simp [hT]
  rw [MeasureTheory.lintegral_add_left hm1]
  have hInt1 : ∫⁻ y, ENNReal.ofReal (q y) = ENNReal.ofReal (expectedDensity g) := by
    have hofReal : ∫⁻ u, ENNReal.ofReal (g u) = ENNReal.ofReal (expectedDensity g) := by
      rw [expectedDensity_def, ofReal_integral_eq_lintegral_ofReal hintg
        (ae_of_all _ fun u ↦ (hg u).1)]
    dsimp [q]; split_ifs
    · rw [lintegral_sub_haar x₀ (fun u ↦ ENNReal.ofReal (g u)) hmg.ennreal_ofReal, hofReal]
    · rw [lintegral_sub_right_haar x₀ (fun u ↦ ENNReal.ofReal (g u)) hmg.ennreal_ofReal, hofReal]
  have hInt2 : ∫⁻ y, ENNReal.ofReal (1 - q y) = ENNReal.ofReal (1 - expectedDensity g) := by
    have hm1g : Measurable (fun u ↦ ENNReal.ofReal (1 - g u)) := by
      have h1g : Measurable (fun u ↦ 1 - g u) := by
        simpa [Pi.sub_def] using (measurable_const (a := (1 : ℝ))).sub hmg
      exact h1g.ennreal_ofReal
    have hofReal : ∫⁻ u, ENNReal.ofReal (1 - g u) =
        ENNReal.ofReal (1 - expectedDensity g) := by
      have hsub : ∫ u, (1 - g u) ∂(volume : Measure (UnitAddTorus (Fin d))) =
          1 - expectedDensity g := by
        rw [integral_sub (integrable_const 1) hintg, integral_const, smul_eq_mul,
          MeasureTheory.probReal_univ, one_mul, expectedDensity_def]
      rw [← hsub, ofReal_integral_eq_lintegral_ofReal hint1g
        (ae_of_all _ fun u ↦ sub_nonneg.2 (hg u).2)]
    have hsubq : (fun y ↦ ENNReal.ofReal (1 - q y)) =
        (fun y ↦ if i < m.1 then ENNReal.ofReal (1 - g (x₀ - y))
          else ENNReal.ofReal (1 - g (y - x₀))) := by
      ext y; dsimp [q]; split_ifs <;> rfl
    rw [hsubq]; split_ifs
    · rw [lintegral_sub_haar x₀ (fun u ↦ ENNReal.ofReal (1 - g u)) hm1g, hofReal]
    · rw [lintegral_sub_right_haar x₀ (fun u ↦ ENNReal.ofReal (1 - g u)) hm1g, hofReal]
  have hden : expectedDensity g = (starExpectedProb σ hm_in hm_out h_in h_out i m : ℝ) := by
    by_cases h : σ i = σ m.1 <;> simp [g, h, starExpectedProb]
  rw [bernoulliMeasure_eq_add_ofReal]
  by_cases hT : true ∈ S <;> by_cases hF : false ∈ S <;> simp [hT, hF, hInt1, hInt2, hden]

/-- Under the unconditional joint SGBM distribution, all undirected edges incident to a fixed
vertex `i` are jointly independent Bernoulli random variables with success probability `μ_in` (same
community) or `μ_out` (different community). -/
theorem hasLaw_starEdge {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) :
    HasLaw
      (fun (p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n) (m : { j : Fin n // j ≠ i }) ↦
        edgeBit p.2 i m.1)
      (Measure.pi fun m ↦ ProbabilityTheory.bernoulliMeasure true false
        (starExpectedProb σ hm_in hm_out h_in h_out i m))
      (sgbmJointMeasure σ hm_in hm_out h_in h_out) := by
  classical
  let fMap : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n → ({ j : Fin n // j ≠ i } → Bool) :=
    fun p m ↦ edgeBit p.2 i m.1
  have hmMap : Measurable fMap :=
    Measurable.of_eval fun m ↦ (measurable_edgeBit i m.1).comp measurable_snd
  refine ⟨hmMap.aemeasurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmMap (MeasurableSet.univ_pi hs)]
  have hpre : fMap ⁻¹' Set.univ.pi s =
      { p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n |
        ∀ m : { j : Fin n // j ≠ i }, edgeBit p.2 i m.1 ∈ s m } := by
    ext p; simp [fMap]
  rw [hpre, sgbmJointMeasure_def, Measure.compProd_apply (hpre ▸ hmMap (MeasurableSet.univ_pi hs))]
  have hinner : ∀ X : Fin n → UnitAddTorus (Fin d),
      sgbmEdgeKernel σ hm_in hm_out h_in h_out X
        (Prod.mk X ⁻¹' { p | ∀ m, edgeBit p.2 i m.1 ∈ s m }) =
      ∏ m : { j : Fin n // j ≠ i },
        ProbabilityTheory.bernoulliMeasure true false (sgbmEdgeProb σ h_in h_out X (starPair i m))
          (s m) := fun X ↦ sgbmEdgeMeasure_star_rect σ h_in h_out i s X
  simp_rw [hinner]
  have hep := TauCeti.measurePreserving_piSplitAt
    (fun _ : Fin n ↦ (volume : Measure (UnitAddTorus (Fin d)))) i
  let gSplit : UnitAddTorus (Fin d) × ({ j : Fin n // j ≠ i } → UnitAddTorus (Fin d)) → ℝ≥0∞ :=
    fun q ↦ ∏ m : { j : Fin n // j ≠ i },
      (ProbabilityTheory.bernoulliMeasure true false
        ⟨if i < m.1 then sgbmKernel F_in F_out (q.1 - q.2 m) (σ i) (σ m.1)
         else sgbmKernel F_in F_out (q.2 m - q.1) (σ m.1) (σ i), by
           split_ifs <;> exact sgbmKernel_mem_Icc h_in h_out _ _ _⟩) (s m)
  have hsplit : (fun X : Fin n → UnitAddTorus (Fin d) ↦
      ∏ m : { j : Fin n // j ≠ i },
        ProbabilityTheory.bernoulliMeasure true false (sgbmEdgeProb σ h_in h_out X (starPair i m))
          (s m)) = fun X ↦ gSplit (Equiv.piSplitAt i (fun _ ↦ UnitAddTorus (Fin d)) X) := by
    ext X; simp only [gSplit, Equiv.piSplitAt_apply]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    dsimp [starPair]; split_ifs <;> rfl
  have hmCoord : ∀ (x₀ : UnitAddTorus (Fin d)) (m : { j : Fin n // j ≠ i }),
      Measurable (fun y : UnitAddTorus (Fin d) ↦ (ProbabilityTheory.bernoulliMeasure true false
        ⟨if i < m.1 then sgbmKernel F_in F_out (x₀ - y) (σ i) (σ m.1)
         else sgbmKernel F_in F_out (y - x₀) (σ m.1) (σ i), by
           split_ifs <;> exact sgbmKernel_mem_Icc h_in h_out _ _ _⟩) (s m)) := by
    intro x₀ m
    have hpm : Measurable (fun y : UnitAddTorus (Fin d) ↦
        if i < m.1 then sgbmKernel F_in F_out (x₀ - y) (σ i) (σ m.1)
        else sgbmKernel F_in F_out (y - x₀) (σ m.1) (σ i)) := by
      split_ifs
      · by_cases hc : σ i = σ m.1
        · simpa [sgbmKernel, hc, Function.comp_def] using
            hm_in.comp (measurable_const.sub measurable_id)
        · simpa [sgbmKernel, hc, Function.comp_def] using
            hm_out.comp (measurable_const.sub measurable_id)
      · by_cases hc : σ m.1 = σ i
        · simpa [sgbmKernel, hc, Function.comp_def] using
            hm_in.comp (measurable_id.sub measurable_const)
        · simpa [sgbmKernel, hc, Function.comp_def] using
            hm_out.comp (measurable_id.sub measurable_const)
    simp_rw [bernoulliMeasure_eq_add_ofReal]
    refine Measurable.add ?_ ?_
    · by_cases hT : true ∈ s m
      · simpa [hT] using hpm.ennreal_ofReal
      · simp [hT]
    · by_cases hF : false ∈ s m
      · simpa [hF, Function.comp_def, Pi.sub_def] using
          ((measurable_const (a := (1 : ℝ))).sub hpm).ennreal_ofReal
      · simp [hF]
  have hmGSplit : Measurable gSplit := by
    refine Finset.measurable_prod _ fun m _ ↦ ?_
    have hpm : Measurable (fun q : UnitAddTorus (Fin d) ×
        ({ j : Fin n // j ≠ i } → UnitAddTorus (Fin d)) ↦
        if i < m.1 then sgbmKernel F_in F_out (q.1 - q.2 m) (σ i) (σ m.1)
        else sgbmKernel F_in F_out (q.2 m - q.1) (σ m.1) (σ i)) := by
      have hm1 : Measurable (fun q : UnitAddTorus (Fin d) ×
          ({ j : Fin n // j ≠ i } → UnitAddTorus (Fin d)) ↦ q.1 - q.2 m) :=
        measurable_fst.sub ((measurable_pi_apply m).comp measurable_snd)
      have hm2 : Measurable (fun q : UnitAddTorus (Fin d) ×
          ({ j : Fin n // j ≠ i } → UnitAddTorus (Fin d)) ↦ q.2 m - q.1) :=
        ((measurable_pi_apply m).comp measurable_snd).sub measurable_fst
      split_ifs
      · by_cases hc : σ i = σ m.1
        · simpa [sgbmKernel, hc, Function.comp_def] using hm_in.comp hm1
        · simpa [sgbmKernel, hc, Function.comp_def] using hm_out.comp hm1
      · by_cases hc : σ m.1 = σ i
        · simpa [sgbmKernel, hc, Function.comp_def] using hm_in.comp hm2
        · simpa [sgbmKernel, hc, Function.comp_def] using hm_out.comp hm2
    simp_rw [bernoulliMeasure_eq_add_ofReal]
    refine Measurable.add ?_ ?_
    · by_cases hT : true ∈ s m
      · simpa [hT] using hpm.ennreal_ofReal
      · simp [hT]
    · by_cases hF : false ∈ s m
      · simpa [hF, Function.comp_def, Pi.sub_def] using
          ((measurable_const (a := (1 : ℝ))).sub hpm).ennreal_ofReal
      · simp [hF]
  rw [sgbmVertexMeasure_def, hsplit, hep.lintegral_comp hmGSplit,
    MeasureTheory.lintegral_prod _ hmGSplit.aemeasurable]
  have hinnerPi : ∀ x₀ : UnitAddTorus (Fin d),
      (∫⁻ y : { j : Fin n // j ≠ i } → UnitAddTorus (Fin d), gSplit (x₀, y)
        ∂Measure.pi fun _ ↦ (volume : Measure (UnitAddTorus (Fin d)))) =
      ∏ m : { j : Fin n // j ≠ i },
        ProbabilityTheory.bernoulliMeasure true false
          (starExpectedProb σ hm_in hm_out h_in h_out i m) (s m) := by
    intro x₀
    rw [show (fun y ↦ gSplit (x₀, y)) = fun y ↦ ∏ m, _ from rfl,
      TauCeti.lintegral_fintype_prod_eq_prod _ (hmCoord x₀)]
    exact Finset.prod_congr rfl fun m _ ↦
      bernoulliMeasure_starPair_eq σ hm_in hm_out h_in h_out i m (s m) x₀
  simp_rw [hinnerPi]
  simp

/-- Unconditional joint independence of the real `{0, 1}` indicators of all undirected edges
incident to a fixed vertex `i`. -/
theorem iIndepFun_starEdge {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) :
    iIndepFun
      (fun (m : { j : Fin n // j ≠ i })
        (p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n) ↦
          if edgeBit p.2 i m.1 then (1 : ℝ) else 0)
      (sgbmJointMeasure σ hm_in hm_out h_in h_out) := by
  have hl := hasLaw_starEdge σ hm_in hm_out h_in h_out i
  let fMap : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n → ({ j : Fin n // j ≠ i } → Bool) :=
    fun p m ↦ edgeBit p.2 i m.1
  have hmMap : Measurable fMap :=
    Measurable.of_eval fun m ↦ (measurable_edgeBit i m.1).comp measurable_snd
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hmg : Measurable g := measurable_of_countable g
  have hmCoord : ∀ m : { j : Fin n // j ≠ i },
      Measurable (fun p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n ↦ g (fMap p m)) :=
    fun m ↦ hmg.comp ((measurable_edgeBit i m.1).comp measurable_snd)
  refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun m ↦ (hmCoord m).aemeasurable)).2 ?_
  have hL : (sgbmJointMeasure σ hm_in hm_out h_in h_out).map (fun p m ↦ g (fMap p m)) =
      Measure.pi fun m ↦
        (ProbabilityTheory.bernoulliMeasure true false
          (starExpectedProb σ hm_in hm_out h_in h_out i m)).map g := by
    let post : ({ j : Fin n // j ≠ i } → Bool) → ({ j : Fin n // j ≠ i } → ℝ) := fun c m ↦ g (c m)
    have hpost : Measurable post := Measurable.of_eval fun m ↦ hmg.comp (measurable_pi_apply m)
    rw [show (fun p m ↦ g (fMap p m)) = post ∘ fMap from rfl,
      ← Measure.map_map hpost hmMap, hl.map_eq, Measure.pi_map_pi fun _ ↦ hmg.aemeasurable]
  have hR : ∀ m, (sgbmJointMeasure σ hm_in hm_out h_in h_out).map (fun p ↦ g (fMap p m)) =
      (ProbabilityTheory.bernoulliMeasure true false
        (starExpectedProb σ hm_in hm_out h_in h_out i m)).map g := by
    intro m
    let proj : ({ j : Fin n // j ≠ i } → Bool) → Bool := fun c ↦ c m
    have hproj : Measurable proj := measurable_pi_apply m
    rw [show (fun p ↦ g (fMap p m)) = (g ∘ proj) ∘ fMap from rfl,
      ← Measure.map_map (hmg.comp hproj) hmMap, hl.map_eq,
      ← Measure.map_map hmg hproj, (measurePreserving_eval _ m).map_eq]
  rw [hL]
  congr 1; funext m; exact (hR m).symm

/-! ### Torus Fourier coefficients, empirical spectral measure `μ_n`, and limiting measure `μ` -/

/-- Real part of the `z`-th Fourier coefficient of `f : UnitAddTorus (Fin d) → ℝ`. -/
noncomputable def realFourierCoeff {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) (z : Fin d → ℤ) : ℝ :=
  (UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) z).re

theorem realFourierCoeff_def {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) (z : Fin d → ℤ) :
    realFourierCoeff f z = (UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) z).re := by rfl

theorem mFourierCoeff_eq_realFourierCoeff_of_even {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (heven : ∀ x, f (-x) = f x) (z : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) z = (realFourierCoeff f z : ℂ) := by
  rw [realFourierCoeff_def]
  apply Complex.ext_iff.2
  refine ⟨rfl, ?_⟩
  have hmNeg : ∀ (w : Fin d → ℤ) (y : UnitAddTorus (Fin d)),
      mFourier (-w) (-y) = mFourier w y := by
    intro w y
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply,
      neg_smul_neg]
  have hconj : starRingEnd ℂ (UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) z) =
      UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) z := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
    have hpt : (fun x : UnitAddTorus (Fin d) ↦
          starRingEnd ℂ (mFourier (-z) x • (f x : ℂ))) =
        fun x ↦ mFourier (-z) (-x) • (f (-x) : ℂ) := by
      ext x
      simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg, neg_neg,
        hmNeg z x, heven x]
    simp_rw [hpt]
    have hsub := integral_sub_left_eq_self (fun x ↦ mFourier (-z) x • (f x : ℂ)) volume 0
    simp only [zero_sub] at hsub
    rw [hsub, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have him : -(UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) z).im =
      (UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) z).im := by
    simpa [Complex.conj_im] using congrArg Complex.im hconj
  simp [Complex.ofReal_im]; linarith

theorem realFourierCoeff_zero_eq_expectedDensity {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) :
    realFourierCoeff f 0 = expectedDensity f := by
  rw [realFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    expectedDensity_def]
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply,
    smul_eq_mul, one_mul]
  rw [show (∫ x : UnitAddTorus (Fin d), (f x : ℂ)) = ((∫ x, f x : ℝ) : ℂ) from
    integral_ofReal (𝕜 := ℂ), Complex.ofReal_re]

theorem abs_realFourierCoeff_le_one {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (z : Fin d → ℤ) :
    |realFourierCoeff f z| ≤ 1 := by
  rw [realFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  calc |(∫ x, mFourier (-z) x • (f x : ℂ)).re|
      ≤ ‖∫ x, mFourier (-z) x • (f x : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ x, ‖mFourier (-z) x • (f x : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : UnitAddTorus (Fin d), (1 : ℝ) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const 1)
          (ae_of_all _ fun x ↦ ?_)
        change ‖mFourier (-z) x * (f x : ℂ)‖ ≤ 1
        calc ‖mFourier (-z) x * (f x : ℂ)‖
            = ‖mFourier (-z) x‖ * ‖(f x : ℂ)‖ := norm_mul _ _
          _ ≤ ‖mFourier (-z)‖ * ‖(f x : ℝ)‖ := by
              gcongr
              · exact (mFourier (-z)).norm_coe_le_norm x
              · rw [Complex.norm_real]
          _ = 1 * |f x| := by rw [UnitAddTorus.mFourier_norm, Real.norm_eq_abs]
          _ ≤ 1 := by rw [one_mul, abs_of_nonneg (hf x).1]; exact (hf x).2
    _ = 1 := by simp

/-- Rescaling a real Hermitian matrix by `1 / n` preserves Hermitian symmetry. -/
theorem isHermitian_inv_nat_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ((1 / (n : ℝ)) • A).IsHermitian := by
  ext i j
  have hij : A j i = A i j := by simpa [star_trivial] using hA.apply i j
  simp only [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial, hij]

/-- Normalized empirical spectral measure `μ_n = ∑_{j=1}^n δ_{λ_j / n}` of a symmetric matrix `A`
of positive size `n`. -/
noncomputable def spectralMeasureN {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) : Measure ℝ :=
  (n : ℝ≥0∞) •
    (((1 / (n : ℝ)) • A).spectralMeasure (isHermitian_inv_nat_smul hA) : Measure ℝ)

theorem spectralMeasureN_def {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) :
    spectralMeasureN A hA =
      (n : ℝ≥0∞) • (((1 / (n : ℝ)) • A).spectralMeasure (isHermitian_inv_nat_smul hA) :
        Measure ℝ) := by rfl

theorem spectralMeasureN_apply {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) {s : Set ℝ} (hs : MeasurableSet s) :
    spectralMeasureN A hA s =
      ∑ i : Fin n, s.indicator 1 ((isHermitian_inv_nat_smul hA).eigenvalues i) := by
  rw [spectralMeasureN_def, smul_apply, smul_eq_mul,
    Matrix.spectralMeasure_apply _ _ hs, Fintype.card_fin]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hnTop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  rw [← mul_assoc, ENNReal.mul_inv_cancel hn0 hnTop, one_mul]

theorem integral_pow_spectralMeasureN {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (m : ℕ) :
    ∫ t, t ^ m ∂spectralMeasureN A hA = ((n : ℝ) ^ m)⁻¹ * (A ^ m).trace := by
  rw [spectralMeasureN_def, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
    Matrix.integral_pow_spectralMeasure _ _ m, Fintype.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [RCLike.re_to_real, smul_pow, Matrix.trace_smul, smul_eq_mul, one_div, inv_pow]
  field_simp [hn0]

/-- Limiting spectral counting measure `μ` of an SGBM with `k` balanced communities. -/
noncomputable def limitingSpectralMeasure {d : ℕ} (k : ℕ)
    (F_in F_out : UnitAddTorus (Fin d) → ℝ) : Measure ℝ :=
  Measure.sum fun z : Fin d → ℤ ↦
    Measure.dirac ((realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z) /
        (k : ℝ)) +
      ((k - 1 : ℕ) : ℝ≥0∞) •
        Measure.dirac ((realFourierCoeff F_in z - realFourierCoeff F_out z) / (k : ℝ))

theorem limitingSpectralMeasure_def {d : ℕ} (k : ℕ) (F_in F_out : UnitAddTorus (Fin d) → ℝ) :
    limitingSpectralMeasure k F_in F_out =
      Measure.sum fun z : Fin d → ℤ ↦
        Measure.dirac ((realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z) /
            (k : ℝ)) +
          ((k - 1 : ℕ) : ℝ≥0∞) •
            Measure.dirac ((realFourierCoeff F_in z - realFourierCoeff F_out z) / (k : ℝ)) := by rfl

theorem limitingSpectralMeasure_apply {d : ℕ} (k : ℕ) (F_in F_out : UnitAddTorus (Fin d) → ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    limitingSpectralMeasure k F_in F_out s =
      ∑' z : Fin d → ℤ,
        (s.indicator 1
            ((realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z) / (k : ℝ)) +
          ((k - 1 : ℕ) : ℝ≥0∞) * s.indicator 1
            ((realFourierCoeff F_in z - realFourierCoeff F_out z) / (k : ℝ))) := by
  rw [limitingSpectralMeasure_def, Measure.sum_apply _ hs]
  refine tsum_congr fun z ↦ ?_
  simp [Measure.dirac_apply' _ hs, smul_eq_mul]

/-! ### Balanced assignments, expected block matrix `B_σ`, and Hamming loss -/

/-- A community assignment `σ : Fin n → Fin k` is balanced if every community has size `n / k`. -/
def IsBalancedAssignment {n k : ℕ} (σ : Fin n → Fin k) : Prop :=
  ∀ c : Fin k, (Finset.univ.filter fun i : Fin n ↦ σ i = c).card * k = n

theorem isBalancedAssignment_def {n k : ℕ} (σ : Fin n → Fin k) :
    IsBalancedAssignment σ =
      ∀ c : Fin k, (Finset.univ.filter fun i : Fin n ↦ σ i = c).card * k = n := by rfl

theorem isBalancedAssignment_card_eq {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (c : Fin k) :
    (Finset.univ.filter fun i : Fin n ↦ σ i = c).card = n / k := by
  have hc := hσ c
  by_cases hk : k = 0
  · subst hk; exact absurd c.isLt (Nat.not_lt_zero _)
  · exact Nat.eq_div_of_mul_eq_left hk hc

/-- Canonical balanced assignment on `Fin (k * m) → Fin k` sending `q * m + r` to `q`. -/
def canonicalAssignment (k m : ℕ) (hm : 0 < m) : Fin (k * m) → Fin k :=
  fun i ↦ ⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm).2 i.isLt⟩

theorem isBalancedAssignment_canonicalAssignment (k m : ℕ) (hm : 0 < m) :
    IsBalancedAssignment (canonicalAssignment k m hm) := by
  intro c
  have hcard : (Finset.univ.filter fun i : Fin (k * m) ↦ canonicalAssignment k m hm i = c).card =
      m := by
    have hbij : Finset.univ.filter (fun i : Fin (k * m) ↦ canonicalAssignment k m hm i = c) =
        Finset.image (fun r : Fin m ↦
          (⟨c.1 * m + r.1, by nlinarith [c.isLt, r.isLt]⟩ : Fin (k * m))) Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        canonicalAssignment, Fin.ext_iff]
      constructor
      · intro hdiv
        refine ⟨⟨i.1 % m, Nat.mod_lt _ hm⟩, ?_⟩
        rw [← hdiv, Nat.div_add_mod']
      · rintro ⟨r, hr⟩
        rw [← hr, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt r.isLt, zero_add]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by
      have hv : c.1 * m + a.1 = c.1 * m + b.1 := congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel hv))]
    simp
  rw [hcard, mul_comm]

/-- Expected block adjacency matrix `B_σ` from `(14)` (`(B_σ)_{ij} = μ_in` if `σ i = σ j` else
`μ_out`). -/
def expectedBlockMatrix {n k : ℕ} (μ_in μ_out : ℝ) (σ : Fin n → Fin k) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if σ i = σ j then μ_in else μ_out

theorem expectedBlockMatrix_def {n k : ℕ} (μ_in μ_out : ℝ) (σ : Fin n → Fin k) :
    expectedBlockMatrix μ_in μ_out σ = Matrix.of fun i j ↦ if σ i = σ j then μ_in else μ_out :=
  by rfl

@[simp]
theorem expectedBlockMatrix_apply {n k : ℕ} (μ_in μ_out : ℝ) (σ : Fin n → Fin k) (i j : Fin n) :
    expectedBlockMatrix μ_in μ_out σ i j = if σ i = σ j then μ_in else μ_out := by rfl

theorem isHermitian_expectedBlockMatrix {n k : ℕ} (μ_in μ_out : ℝ) (σ : Fin n → Fin k) :
    (expectedBlockMatrix μ_in μ_out σ).IsHermitian := by
  ext i j
  by_cases h : σ i = σ j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Two labelings `σ₁, σ₂ : Fin n → Fin k` are equivalent if they induce the same partition
of `[n]`, i.e. `σ₁ i = σ₁ j ↔ σ₂ i = σ₂ j` for all `i, j`. -/
def AssignmentEquiv {n k : ℕ} (σ₁ σ₂ : Fin n → Fin k) : Prop :=
  ∀ i j : Fin n, σ₁ i = σ₁ j ↔ σ₂ i = σ₂ j

theorem assignmentEquiv_def {n k : ℕ} (σ₁ σ₂ : Fin n → Fin k) :
    AssignmentEquiv σ₁ σ₂ = ∀ i j : Fin n, σ₁ i = σ₁ j ↔ σ₂ i = σ₂ j := by rfl

theorem assignmentEquiv_refl {n k : ℕ} (σ : Fin n → Fin k) : AssignmentEquiv σ σ :=
  fun _ _ ↦ Iff.rfl

theorem assignmentEquiv_of_perm {n k : ℕ} (π : Equiv.Perm (Fin k)) (σ : Fin n → Fin k) :
    AssignmentEquiv σ (fun i ↦ π (σ i)) :=
  fun _ _ ↦ π.apply_eq_iff_eq.symm

/-- Absolute classification error `d_H*(σ, σ_hat) = min { d_H(σ, σ') : σ' ~ σ_hat }`. -/
noncomputable def absClassificationError {n k : ℕ} (σ σ_hat : Fin n → Fin k) : ℕ :=
  sInf { m : ℕ | ∃ σ' : Fin n → Fin k, AssignmentEquiv σ_hat σ' ∧ hammingDist σ σ' = m }

theorem absClassificationError_le_of_equiv {n k : ℕ} {σ σ_hat σ' : Fin n → Fin k}
    (h : AssignmentEquiv σ_hat σ') :
    absClassificationError σ σ_hat ≤ hammingDist σ σ' :=
  Nat.sInf_le ⟨σ', h, rfl⟩

theorem absClassificationError_le_of_perm {n k : ℕ} (σ σ_hat : Fin n → Fin k)
    (π : Equiv.Perm (Fin k)) :
    absClassificationError σ σ_hat ≤ hammingDist σ (fun i ↦ π (σ_hat i)) :=
  absClassificationError_le_of_equiv (assignmentEquiv_of_perm π σ_hat)

/-- Classification loss rate `ℓ(σ, σ_hat) = d_H*(σ, σ_hat) / n`. -/
noncomputable def hammingLossRate {n k : ℕ} (σ σ_hat : Fin n → Fin k) : ℝ :=
  (absClassificationError σ σ_hat : ℝ) / (n : ℝ)

theorem hammingLossRate_def {n k : ℕ} (σ σ_hat : Fin n → Fin k) :
    hammingLossRate σ σ_hat = (absClassificationError σ σ_hat : ℝ) / (n : ℝ) := by rfl

theorem hammingLossRate_nonneg {n k : ℕ} (σ σ_hat : Fin n → Fin k) :
    0 ≤ hammingLossRate σ σ_hat := by
  rw [hammingLossRate_def]; positivity

/-! ### `k`-means clustering objective and Algorithms 1 and 2 -/

/-- Within-cluster sum of squares `‖P X - V‖_F²` expressed via `PaperLib`'s `partitionWCSS`
using the Voronoi cluster partition induced by `σ : Fin n → Fin k`. -/
noncomputable def kMeansWCSS {n k r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ) (σ : Fin n → Fin k)
    (X : Fin k → EuclideanSpace ℝ (Fin r)) : ℝ :=
  ProbabilityTheory.partitionWCSS Finset.univ (ProbabilityTheory.voronoiCluster Finset.univ σ)
    (fun i ↦ WithLp.toLp 2 (V i)) X

theorem kMeansWCSS_def {n k r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ) (σ : Fin n → Fin k)
    (X : Fin k → EuclideanSpace ℝ (Fin r)) :
    kMeansWCSS V σ X =
      ProbabilityTheory.partitionWCSS Finset.univ
        (ProbabilityTheory.voronoiCluster Finset.univ σ)
        (fun i ↦ WithLp.toLp 2 (V i)) X := by rfl

theorem kMeansWCSS_eq_sum {n k r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ) (σ : Fin n → Fin k)
    (X : Fin k → EuclideanSpace ℝ (Fin r)) :
    kMeansWCSS V σ X = ∑ i : Fin n, ‖WithLp.toLp 2 (V i) - X (σ i)‖ ^ 2 := by
  rw [kMeansWCSS_def, ProbabilityTheory.partitionWCSS_apply]
  simp_rw [ProbabilityTheory.clusterWCSS_apply, ProbabilityTheory.voronoiCluster_apply]
  have hpart : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin k)) (ProbabilityTheory.voronoiCluster Finset.univ σ) :=
    ProbabilityTheory.isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _
  rw [hpart.sum_biUnion (fun i ↦ ‖WithLp.toLp 2 (V i) - X (σ i)‖ ^ 2)]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hic : σ i = c := (Finset.mem_filter.1 hi).2
  rw [hic]

theorem kMeansWCSS_eq_frobenius_sq {n k r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ) (σ : Fin n → Fin k)
    (X : Fin k → EuclideanSpace ℝ (Fin r)) :
    kMeansWCSS V σ X =
      ‖V - Matrix.of (fun i j ↦ (X (σ i)) j)‖ ^ 2 := by
  rw [kMeansWCSS_eq_sum]
  let M : Matrix (Fin n) (Fin r) ℝ := V - Matrix.of (fun i j ↦ (X (σ i)) j)
  have hM : ‖M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin r, (M i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hM]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [M, Real.norm_eq_abs, sq_abs]

/-- A `(1 + ε)`-approximate `k`-means solution `(σ_hat, X_hat)` for row embeddings of `V`. -/
def IsApproxKMeans {n k r : ℕ} (ε : ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (σ_hat : Fin n → Fin k) (X_hat : Fin k → EuclideanSpace ℝ (Fin r)) : Prop :=
  ∀ (σ' : Fin n → Fin k) (X' : Fin k → EuclideanSpace ℝ (Fin r)),
    kMeansWCSS V σ_hat X_hat ≤ (1 + ε) * kMeansWCSS V σ' X'

theorem isApproxKMeans_def {n k r : ℕ} (ε : ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (σ_hat : Fin n → Fin k) (X_hat : Fin k → EuclideanSpace ℝ (Fin r)) :
    IsApproxKMeans ε V σ_hat X_hat =
      ∀ (σ' : Fin n → Fin k) (X' : Fin k → EuclideanSpace ℝ (Fin r)),
        kMeansWCSS V σ_hat X_hat ≤ (1 + ε) * kMeansWCSS V σ' X' := by rfl

/-- Specification of Algorithm 1 (Higher-Order Spectral Clustering): `V ∈ ℝ^{n × (k-1)}` has
orthonormal eigenvector columns of `A` corresponding to the `k - 1` eigenvalues closest to
`λ_* = (μ_in - μ_out) * n / k`, and `σ_hat` is a `(1 + ε_km)`-approximate `k`-means clustering
of the rows of `V`. -/
def IsAlg1Output {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (μ_in μ_out ε_km : ℝ) (V : Matrix (Fin n) (Fin (k - 1)) ℝ)
    (σ_hat : Fin n → Fin k) : Prop :=
  let lamStar := (μ_in - μ_out) / (k : ℝ) * (n : ℝ)
  Vᵀ * V = 1 ∧
    (∃ idx : Fin (k - 1) ↪ Fin n,
      A * V = V * Matrix.diagonal (fun j ↦ hA.eigenvalues (idx j)) ∧
      ∀ j : Fin (k - 1), ∀ i : Fin n, i ∉ Set.range idx →
        |hA.eigenvalues (idx j) - lamStar| ≤ |hA.eigenvalues i - lamStar|) ∧
    ∃ X_hat : Fin k → EuclideanSpace ℝ (Fin (k - 1)), IsApproxKMeans ε_km V σ_hat X_hat

theorem isAlg1Output_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (μ_in μ_out ε_km : ℝ) (V : Matrix (Fin n) (Fin (k - 1)) ℝ)
    (σ_hat : Fin n → Fin k) :
    IsAlg1Output A hA μ_in μ_out ε_km V σ_hat =
      (Vᵀ * V = 1 ∧
        (∃ idx : Fin (k - 1) ↪ Fin n,
          A * V = V * Matrix.diagonal (fun j ↦ hA.eigenvalues (idx j)) ∧
          ∀ j : Fin (k - 1), ∀ i : Fin n, i ∉ Set.range idx →
            |hA.eigenvalues (idx j) - (μ_in - μ_out) / (k : ℝ) * (n : ℝ)| ≤
              |hA.eigenvalues i - (μ_in - μ_out) / (k : ℝ) * (n : ℝ)|) ∧
        ∃ X_hat : Fin k → EuclideanSpace ℝ (Fin (k - 1)), IsApproxKMeans ε_km V σ_hat X_hat) :=
  by rfl

theorem isAlg1Output_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (μ_in μ_out ε_km : ℝ) (V : Matrix (Fin n) (Fin (k - 1)) ℝ)
    (σ_hat : Fin n → Fin k) :
    IsAlg1Output A hA μ_in μ_out ε_km V σ_hat ↔
      Vᵀ * V = 1 ∧
        (∃ idx : Fin (k - 1) ↪ Fin n,
          A * V = V * Matrix.diagonal (fun j ↦ hA.eigenvalues (idx j)) ∧
          ∀ j : Fin (k - 1), ∀ i : Fin n, i ∉ Set.range idx →
            |hA.eigenvalues (idx j) - (μ_in - μ_out) / (k : ℝ) * (n : ℝ)| ≤
              |hA.eigenvalues i - (μ_in - μ_out) / (k : ℝ) * (n : ℝ)|) ∧
        ∃ X_hat : Fin k → EuclideanSpace ℝ (Fin (k - 1)), IsApproxKMeans ε_km V σ_hat X_hat :=
  Iff.rfl

/-- Number of neighbors of vertex `i` in graph `ω` assigned preliminary label `ℓ`. -/
def neighborCount {n k : ℕ} (ω : EdgeConfig n) (σ_tilde : Fin n → Fin k)
    (i : Fin n) (ℓ : Fin k) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ edgeBit ω i j = true ∧ σ_tilde j = ℓ).card

theorem neighborCount_def {n k : ℕ} (ω : EdgeConfig n) (σ_tilde : Fin n → Fin k)
    (i : Fin n) (ℓ : Fin k) :
    neighborCount ω σ_tilde i ℓ =
      (Finset.univ.filter fun j : Fin n ↦ edgeBit ω i j = true ∧ σ_tilde j = ℓ).card := by rfl

/-- Algorithm 2 local improvement step (neighbor-plurality rule): assigns vertex `i` to the
community label `ℓ` maximizing `neighborCount ω σ_tilde i ℓ`. -/
noncomputable def localRefinement {n k : ℕ} [NeZero k] (ω : EdgeConfig n)
    (σ_tilde : Fin n → Fin k) (i : Fin n) : Fin k :=
  Classical.choose <|
    Finset.univ.exists_max_image (fun ℓ : Fin k ↦ neighborCount ω σ_tilde i ℓ) Finset.univ_nonempty

theorem neighborCount_le_localRefinement {n k : ℕ} [NeZero k] (ω : EdgeConfig n)
    (σ_tilde : Fin n → Fin k) (i : Fin n) (ℓ : Fin k) :
    neighborCount ω σ_tilde i ℓ ≤
      neighborCount ω σ_tilde i (localRefinement ω σ_tilde i) :=
  (Classical.choose_spec
    (Finset.univ.exists_max_image (fun ℓ' : Fin k ↦ neighborCount ω σ_tilde i ℓ')
      Finset.univ_nonempty)).2 ℓ (Finset.mem_univ ℓ)

theorem localRefinement_eq_of_strict_plurality {n k : ℕ} [NeZero k] (ω : EdgeConfig n)
    (σ_tilde : Fin n → Fin k) (i : Fin n) {c : Fin k}
    (hc : ∀ ℓ : Fin k, ℓ ≠ c → neighborCount ω σ_tilde i ℓ < neighborCount ω σ_tilde i c) :
    localRefinement ω σ_tilde i = c := by
  by_contra hne
  exact absurd (neighborCount_le_localRefinement ω σ_tilde i c)
    (not_le_of_gt (hc _ hne))

/-- Asymptotically almost sure convergence: `P_m(E_m) → 1` as `m → ∞`. -/
def TendstoAAS {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m, Measure (Ω m)) (E : ∀ m, Set (Ω m)) : Prop :=
  Filter.Tendsto (fun m ↦ (P m).real (E m)) Filter.atTop (nhds 1)

theorem tendstoAAS_def {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m, Measure (Ω m)) (E : ∀ m, Set (Ω m)) :
    TendstoAAS P E = Filter.Tendsto (fun m ↦ (P m).real (E m)) Filter.atTop (nhds 1) := by rfl

/-- Exact parameter calculation for Example 1.1: for `k = 4`, `n = 1000`, `r_in = 0.43`,
`r_out = 0.11` (`μ_in = 2 r_in = 0.86`, `μ_out = 2 r_out = 0.22`), `λ_* = 160`. -/
theorem example1LambdaStar_eq :
    ((2 * (43 / 100 : ℝ) - 2 * (11 / 100 : ℝ)) / 4) * 1000 = 160 := by
  norm_num

end Papers.arxiv_2508_00893
