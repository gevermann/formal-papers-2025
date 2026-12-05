module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian Mixture Models, Discrete Optimal Mass Transport, and GMM-Wasserstein Distance

Formalization of Section 2 (Preliminaries, Definitions 1–2) from Balci and Bakolas,
*Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory*
(`arXiv:2501.02866v1`) under standard Lean axioms:

1. **Discrete optimal mass transport**: transportation polytope `transportPolytope px py`
   built on `MeasureTheory.IsDiscreteCoupling`, compactness, nonemptiness for simplex weights,
   and attainment of the minimum linear cost `discreteOMTVal C px py`.
2. **Gaussian mixture models**: `GaussianMixture r n` carrying simplex weights on `Fin r`, means
   in `EuclideanSpace ℝ (Fin n)`, and positive-semidefinite covariance matrices, bridged to
   `TauCeti.Probability.multivariateGaussianMixtureMeasure` and
   `TauCeti.Probability.multivariateGaussianMixturePDFReal`.
3. **Quadratic Wasserstein and GMM-Wasserstein distances**: exact $W_2^2$ on
   `EuclideanSpace ℝ (Fin n)`, Bures-Wasserstein identity for Gaussians via
   `TauCeti.gaussianWassersteinSq`, and `gmmWassersteinSq` / `gmmWasserstein` with attainment,
   nonnegativity, symmetry, and zero-diagonal identities.

## Main declarations

- `Papers.arxiv_2501_02866.transportPolytope`, `discreteOMTObj`, `discreteOMTVal`,
  `isCompact_transportPolytope`, `exists_isMinOn_discreteOMTObj`.
- `Papers.arxiv_2501_02866.GaussianMixture`, `GaussianMixture.toMeasure`,
  `GaussianMixture.pdfReal`, `GaussianMixture.IsPosDef`, `GaussianMixture.IsPosWeights`.
- `Papers.arxiv_2501_02866.wassersteinTwoSq`, `gaussianWassersteinSq_eq_wassersteinTwoSq`,
  `gmmCostMatrix`, `gmmWassersteinSq`, `gmmWasserstein`, `gmmWassersteinSq_nonneg`,
  `gmmWassersteinSq_comm`, `gmmWassersteinSq_self`, `exists_isMinOn_gmmWassersteinSq`.

## Source correspondence

- `\label{def:squared-wasserstein}`: `wassersteinTwoSq`, `wassersteinTwoSq_def`.
- `\label{eq:wasserstein-gaussian}`: `gaussianWassersteinSq_eq_wassersteinTwoSq`.
- `\label{eq:discrete-OMT-problem}`: `transportPolytope`, `discreteOMTObj`, `discreteOMTVal`,
  `exists_isMinOn_discreteOMTObj`.
- `\label{def:gmm-wasserstein}`: `GaussianMixture`, `gmmCostMatrix`, `gmmWassersteinSq`,
  `gmmWasserstein`, `exists_isMinOn_gmmWassersteinSq`.

## Formalization notes

None (minor notation typo on line 144 writing $\Delta_N$ instead of $\Delta_M$ is naturally
resolved by distinct finite index types).
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_02866

/-! ### 1. Discrete Optimal Mass Transport Polytope and Linear Program -/

section DiscreteOMT

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The transportation polytope $\mathcal{M}(p^x, p^y)$ of discrete couplings in `Matrix ι κ ℝ`
with row sums `px` and column sums `py`, defined directly via `MeasureTheory.IsDiscreteCoupling`. -/
def transportPolytope (px : ι → ℝ) (py : κ → ℝ) : Set (Matrix ι κ ℝ) :=
  {M | IsDiscreteCoupling px py M}

/-- Definitional unfolding of `transportPolytope`. -/
theorem transportPolytope_def (px : ι → ℝ) (py : κ → ℝ) :
    transportPolytope px py = {M | IsDiscreteCoupling px py M} := rfl

/-- Characterization of `transportPolytope` via `MeasureTheory.IsDiscreteCoupling`. -/
theorem mem_transportPolytope_iff_isDiscreteCoupling {px : ι → ℝ} {py : κ → ℝ} {M : Matrix ι κ ℝ} :
    M ∈ transportPolytope px py ↔ IsDiscreteCoupling px py M := by rfl

/-- Entrywise and marginal characterization for `transportPolytope`. -/
@[simp, grind =]
theorem mem_transportPolytope_iff {px : ι → ℝ} {py : κ → ℝ} {M : Matrix ι κ ℝ} :
    M ∈ transportPolytope px py ↔
      (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = px i) ∧ (∀ j, ∑ i, M i j = py j) := by rfl

/-- Product coupling `px i * py j` belongs to `transportPolytope px py` when `px` and `py` are
weight vectors. -/
theorem vecMulVec_mem_transportPolytope {px : ι → ℝ} {py : κ → ℝ}
    (hx : IsWeightVec px) (hy : IsWeightVec py) :
    Matrix.vecMulVec px py ∈ transportPolytope px py :=
  isDiscreteCoupling_mul hx hy

/-- Nonemptiness of `transportPolytope px py` for weight vectors `px`, `py`. -/
theorem transportPolytope_nonempty {px : ι → ℝ} {py : κ → ℝ}
    (hx : IsWeightVec px) (hy : IsWeightVec py) :
    (transportPolytope px py).Nonempty :=
  ⟨Matrix.vecMulVec px py, vecMulVec_mem_transportPolytope hx hy⟩

/-- Closedness of `transportPolytope px py` in `Matrix ι κ ℝ`. -/
theorem isClosed_transportPolytope (px : ι → ℝ) (py : κ → ℝ) :
    IsClosed (transportPolytope px py) :=
  (isCompact_setOf_isDiscreteCoupling px py).isClosed

/-- Convexity of `transportPolytope px py`. -/
theorem convex_transportPolytope (px : ι → ℝ) (py : κ → ℝ) :
    Convex ℝ (transportPolytope px py) := by
  intro M₁ hM₁ M₂ hM₂ a b ha hb hab
  rw [mem_transportPolytope_iff] at hM₁ hM₂ ⊢
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hM₁.1 i j)) (mul_nonneg hb (hM₂.1 i j)),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hM₁.2.1 i, hM₂.2.1 i]
    calc a * px i + b * px i = (a + b) * px i := by ring
      _ = px i := by rw [hab, one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hM₁.2.2 j, hM₂.2.2 j]
    calc a * py j + b * py j = (a + b) * py j := by ring
      _ = py j := by rw [hab, one_mul]

/-- Compactness of `transportPolytope px py` in `Matrix ι κ ℝ`. -/
theorem isCompact_transportPolytope (px : ι → ℝ) (py : κ → ℝ) :
    IsCompact (transportPolytope px py) :=
  isCompact_setOf_isDiscreteCoupling px py

/-- Linear discrete optimal mass transport objective $\sum_{i,j} M_{i,j} C_{i,j}$. -/
def discreteOMTObj (C M : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * C i j

/-- Definitional expansion of `discreteOMTObj`. -/
theorem discreteOMTObj_def (C M : Matrix ι κ ℝ) :
    discreteOMTObj C M = ∑ i, ∑ j, M i j * C i j := rfl

/-- Trace expression $\mathrm{tr}(C^\top M)$ for `discreteOMTObj C M`. -/
theorem discreteOMTObj_eq_trace_transpose_mul (C M : Matrix ι κ ℝ) :
    discreteOMTObj C M = (Cᵀ * M).trace := by
  simp only [discreteOMTObj_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Continuity of `discreteOMTObj C`. -/
theorem continuous_discreteOMTObj (C : Matrix ι κ ℝ) : Continuous (discreteOMTObj C) := by
  unfold discreteOMTObj
  fun_prop

/-- Optimal value of the discrete OMT linear program `\eqref{eq:discrete-OMT-problem}`. -/
def discreteOMTVal (C : Matrix ι κ ℝ) (px : ι → ℝ) (py : κ → ℝ) : ℝ :=
  sInf (discreteOMTObj C '' transportPolytope px py)

/-- Definitional unfolding of `discreteOMTVal`. -/
theorem discreteOMTVal_def (C : Matrix ι κ ℝ) (px : ι → ℝ) (py : κ → ℝ) :
    discreteOMTVal C px py = sInf (discreteOMTObj C '' transportPolytope px py) := rfl

/-- Attainment of the discrete OMT optimum over `transportPolytope px py`. -/
theorem exists_isMinOn_discreteOMTObj (C : Matrix ι κ ℝ) {px : ι → ℝ} {py : κ → ℝ}
    (hx : IsWeightVec px) (hy : IsWeightVec py) :
    ∃ M ∈ transportPolytope px py, IsMinOn (discreteOMTObj C) (transportPolytope px py) M :=
  (isCompact_transportPolytope px py).exists_isMinOn (transportPolytope_nonempty hx hy)
    (continuous_discreteOMTObj C).continuousOn

/-- Any feasible coupling matrix bounds `discreteOMTVal` from above. -/
theorem discreteOMTVal_le_of_mem {C : Matrix ι κ ℝ} {px : ι → ℝ} {py : κ → ℝ}
    {M : Matrix ι κ ℝ} (hM : M ∈ transportPolytope px py) :
    discreteOMTVal C px py ≤ discreteOMTObj C M := by
  have hbdd : BddBelow (discreteOMTObj C '' transportPolytope px py) :=
    ((isCompact_transportPolytope px py).image (continuous_discreteOMTObj C)).bddBelow
  exact csInf_le hbdd ⟨M, hM, rfl⟩

/-- Every minimizer attains `discreteOMTVal`. -/
theorem discreteOMTVal_eq_of_isMinOn {C : Matrix ι κ ℝ} {px : ι → ℝ} {py : κ → ℝ}
    {M : Matrix ι κ ℝ} (hM : M ∈ transportPolytope px py)
    (hmin : IsMinOn (discreteOMTObj C) (transportPolytope px py) M) :
    discreteOMTVal C px py = discreteOMTObj C M :=
  le_antisymm (discreteOMTVal_le_of_mem hM)
    (le_csInf (Set.Nonempty.image _ ⟨M, hM⟩) (by rintro _ ⟨M', hM', rfl⟩; exact hmin hM'))

/-- Nonnegativity of `discreteOMTVal` when cost entries are nonnegative. -/
theorem discreteOMTVal_nonneg {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {px : ι → ℝ} {py : κ → ℝ} (hx : IsWeightVec px) (hy : IsWeightVec py) :
    0 ≤ discreteOMTVal C px py := by
  obtain ⟨M, hM, hmin⟩ := exists_isMinOn_discreteOMTObj C hx hy
  rw [discreteOMTVal_eq_of_isMinOn hM hmin]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hM.1 i j) (hC i j)

/-- Symmetry of `discreteOMTVal` under matrix transpose. -/
theorem discreteOMTVal_transpose (C : Matrix ι κ ℝ) (px : ι → ℝ) (py : κ → ℝ) :
    discreteOMTVal Cᵀ py px = discreteOMTVal C px py := by
  have himg : discreteOMTObj Cᵀ '' transportPolytope py px =
      discreteOMTObj C '' transportPolytope px py := by
    ext v
    constructor
    · rintro ⟨M, hM, rfl⟩
      refine ⟨Mᵀ, ⟨fun i j ↦ hM.1 j i, hM.2.2, hM.2.1⟩, ?_⟩
      simp only [discreteOMTObj_def, Matrix.transpose_apply]
      exact Finset.sum_comm
    · rintro ⟨M, hM, rfl⟩
      refine ⟨Mᵀ, ⟨fun j i ↦ hM.1 i j, hM.2.2, hM.2.1⟩, ?_⟩
      simp only [discreteOMTObj_def, Matrix.transpose_apply]
      exact Finset.sum_comm
  simp only [discreteOMTVal_def, himg]

/-- On identical weight vectors with vanishing diagonal cost and nonnegative entries,
`discreteOMTVal C p p = 0`. -/
theorem discreteOMTVal_self_eq_zero {C : Matrix ι ι ℝ}
    (hC_nn : ∀ i j, 0 ≤ C i j) (hC_diag : ∀ i, C i i = 0)
    {p : ι → ℝ} (hp : IsWeightVec p) :
    discreteOMTVal C p p = 0 := by
  classical
  let D : Matrix ι ι ℝ := Matrix.diagonal p
  have hD : D ∈ transportPolytope p p := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; simp [D, hp.nonneg i]
      · simp [D, hij]
    · simp [D, Matrix.diagonal_apply]
    · simp [D, Matrix.diagonal_apply]
  have hobj : discreteOMTObj C D = 0 := by
    simp only [discreteOMTObj_def, D, Matrix.diagonal_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hC_diag i]
    · simp [hij]
  exact le_antisymm ((discreteOMTVal_le_of_mem hD).trans_eq hobj)
    (discreteOMTVal_nonneg hC_nn hp hp)

end DiscreteOMT

/-! ### 2. Gaussian Mixture Models and GMM-Wasserstein Distance -/

section GmmWasserstein

/-- Finite-component Gaussian mixture model
$\mathbf{GMM}(\{p_i, \mu_i, \Sigma_i\}_{i=0}^{r-1})$ on `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure GaussianMixture (r n : ℕ) where
  /-- Simplex mixing weights `p ∈ Δ_r`. -/
  weights : StdSimplex ℝ≥0 (Fin r)
  /-- Component mean vectors `μ_i ∈ ℝ^n`. -/
  means : Fin r → EuclideanSpace ℝ (Fin n)
  /-- Component covariance matrices `Σ_i ∈ S_n^+`. -/
  covs : Fin r → Matrix (Fin n) (Fin n) ℝ
  /-- Positive semidefiniteness of every component covariance matrix. -/
  posSemidef : ∀ i, (covs i).PosSemidef

namespace GaussianMixture

variable {r n : ℕ}

/-- Real-valued weight vector extracted from `GaussianMixture.weights`. -/
def realWeights (g : GaussianMixture r n) (i : Fin r) : ℝ :=
  (g.weights.weights i : ℝ)

/-- Definitional identity for `GaussianMixture.realWeights`. -/
theorem realWeights_def (g : GaussianMixture r n) :
    g.realWeights = fun i ↦ (g.weights.weights i : ℝ) := rfl

@[simp, grind =]
theorem realWeights_apply (g : GaussianMixture r n) (i : Fin r) :
    g.realWeights i = (g.weights.weights i : ℝ) := rfl

/-- `GaussianMixture.realWeights` forms a `MeasureTheory.IsWeightVec`. -/
theorem isWeightVec_realWeights (g : GaussianMixture r n) : IsWeightVec g.realWeights := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [realWeights_apply]; exact NNReal.coe_nonneg _
  · simp_rw [realWeights_apply]; exact_mod_cast g.weights.total_of_fintype

/-- Any `GaussianMixture r n` has at least one component (`0 < r`). -/
theorem r_pos (g : GaussianMixture r n) : 0 < r := by
  by_contra hr
  have h0 : r = 0 := by omega
  subst h0
  have hsum := g.isWeightVec_realWeights.sum_eq_one
  simp at hsum

/-- Predicate asserting every component covariance matrix is strictly positive definite
(`S_n^{++}`). -/
def IsPosDef (g : GaussianMixture r n) : Prop :=
  ∀ i, (g.covs i).PosDef

theorem isPosDef_def (g : GaussianMixture r n) : g.IsPosDef = ∀ i, (g.covs i).PosDef := by rfl

@[simp, grind =]
theorem isPosDef_iff {g : GaussianMixture r n} : g.IsPosDef ↔ ∀ i, (g.covs i).PosDef := by rfl

/-- Predicate asserting every mixture weight is strictly positive (`0 < p_i`). -/
def IsPosWeights (g : GaussianMixture r n) : Prop :=
  ∀ i, 0 < g.realWeights i

theorem isPosWeights_def (g : GaussianMixture r n) :
    g.IsPosWeights = ∀ i, 0 < g.realWeights i := rfl

@[simp, grind =]
theorem isPosWeights_iff {g : GaussianMixture r n} :
    g.IsPosWeights ↔ ∀ i, 0 < g.realWeights i := by rfl

/-- Underlying probability measure on `EuclideanSpace ℝ (Fin n)`. -/
def toMeasure (g : GaussianMixture r n) : Measure (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.Probability.multivariateGaussianMixtureMeasure g.weights g.means g.covs

theorem toMeasure_def (g : GaussianMixture r n) :
    g.toMeasure =
      TauCeti.Probability.multivariateGaussianMixtureMeasure g.weights g.means g.covs := rfl

instance instIsProbabilityMeasure (g : GaussianMixture r n) : IsProbabilityMeasure g.toMeasure := by
  unfold toMeasure
  infer_instance

/-- Finite moments of `g.toMeasure` (`MemLp id q g.toMeasure` for `q ≠ ∞`). -/
theorem memLp_id (g : GaussianMixture r n) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp id q g.toMeasure := by
  rw [toMeasure_def]
  exact TauCeti.Probability.memLp_id_multivariateGaussianMixtureMeasure g.weights g.means g.covs hq

/-- Real Lebesgue density of the absolutely continuous part of `g.toMeasure`. -/
def pdfReal (g : GaussianMixture r n) : EuclideanSpace ℝ (Fin n) → ℝ :=
  TauCeti.Probability.multivariateGaussianMixturePDFReal g.weights g.means g.covs

theorem pdfReal_def (g : GaussianMixture r n) :
    g.pdfReal =
      TauCeti.Probability.multivariateGaussianMixturePDFReal g.weights g.means g.covs := rfl

/-- Extended nonnegative Lebesgue density of `g.toMeasure`. -/
def pdfENNReal (g : GaussianMixture r n) : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
  TauCeti.Probability.multivariateGaussianMixturePDF g.weights g.means g.covs

theorem pdfENNReal_def (g : GaussianMixture r n) :
    g.pdfENNReal =
      TauCeti.Probability.multivariateGaussianMixturePDF g.weights g.means g.covs := rfl

/-- `g.pdfENNReal x` equals `ENNReal.ofReal (g.pdfReal x)`. -/
theorem pdfENNReal_eq_ofReal (g : GaussianMixture r n) (x : EuclideanSpace ℝ (Fin n)) :
    g.pdfENNReal x = ENNReal.ofReal (g.pdfReal x) := by
  rw [pdfENNReal_def, pdfReal_def]
  exact TauCeti.Probability.multivariateGaussianMixturePDF_eq_ofReal g.weights g.means g.covs x

/-- Nonnegativity of `g.pdfReal`. -/
theorem pdfReal_nonneg (g : GaussianMixture r n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ g.pdfReal x := by
  rw [pdfReal_def]
  exact TauCeti.Probability.multivariateGaussianMixturePDFReal_nonneg g.weights g.means g.covs x

/-- Measurability of `g.pdfReal`. -/
@[fun_prop]
theorem measurable_pdfReal (g : GaussianMixture r n) : Measurable g.pdfReal := by
  rw [pdfReal_def]
  exact TauCeti.Probability.measurable_multivariateGaussianMixturePDFReal g.weights g.means g.covs

/-- Measurability of `g.pdfENNReal`. -/
@[fun_prop]
theorem measurable_pdfENNReal (g : GaussianMixture r n) : Measurable g.pdfENNReal := by
  rw [pdfENNReal_def]
  exact TauCeti.Probability.measurable_multivariateGaussianMixturePDF g.weights g.means g.covs

/-- When every component covariance is positive definite, `g.toMeasure` has density
`g.pdfENNReal` with respect to Lebesgue measure. -/
theorem toMeasure_eq_withDensity {g : GaussianMixture r n} (hg : g.IsPosDef) :
    g.toMeasure = volume.withDensity g.pdfENNReal :=
  TauCeti.Probability.multivariateGaussianMixtureMeasure_eq_withDensity fun k _ ↦ hg k

/-- When every component covariance is positive definite, `g.pdfReal` is the weighted sum of all
component Gaussian densities. -/
theorem pdfReal_eq_sum {g : GaussianMixture r n} (hg : g.IsPosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    g.pdfReal x = ∑ i, g.realWeights i *
      TauCeti.Probability.multivariateGaussianPDFReal (g.means i) (g.covs i) x := by
  rw [pdfReal_def]
  exact TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef
    (fun k _ ↦ hg k) x

/-- When every component covariance is positive definite, `g.pdfReal x > 0` everywhere. -/
theorem pdfReal_pos {g : GaussianMixture r n} (hg : g.IsPosDef) (x : EuclideanSpace ℝ (Fin n)) :
    0 < g.pdfReal x := by
  have h1 : ∃ i, 0 < g.weights.weights i := by
    by_contra! hall
    have hsum : ∑ i : Fin r, (g.weights.weights i : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hi0 : g.weights.weights i = 0 := nonpos_iff_eq_zero.mp (hall i)
        simp [hi0]
    have hsum' := g.isWeightVec_realWeights.sum_eq_one
    simp_rw [realWeights_apply] at hsum'
    linarith
  obtain ⟨i, hi⟩ := h1
  rw [pdfReal_def]
  exact TauCeti.Probability.multivariateGaussianMixturePDFReal_pos ⟨i, hi, hg i⟩ x

end GaussianMixture

/-- Real-valued squared quadratic Wasserstein distance $W_2^2(\mu, \nu)$ between probability
measures on `EuclideanSpace ℝ (Fin n)` (Definition 1). -/
def wassersteinTwoSq {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2

/-- Definitional unfolding of `wassersteinTwoSq`. -/
theorem wassersteinTwoSq_def {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    wassersteinTwoSq μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := rfl

/-- Nonnegativity of `wassersteinTwoSq`. -/
theorem wassersteinTwoSq_nonneg {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    0 ≤ wassersteinTwoSq μ ν :=
  sq_nonneg _

/-- Exact Bures-Wasserstein identity `\eqref{eq:wasserstein-gaussian}` connecting
`TauCeti.gaussianWassersteinSq` with `wassersteinTwoSq` for arbitrary positive-semidefinite
multivariate Gaussians. -/
theorem gaussianWassersteinSq_eq_wassersteinTwoSq {n : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    TauCeti.gaussianWassersteinSq μ₁ μ₂ S₁ S₂ =
      wassersteinTwoSq (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) :=
  (MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef h₁ h₂ μ₁ μ₂).symm

/-- Pairwise Gaussian Bures-Wasserstein cost matrix $C_{i,j} = W_\mathcal{N}^2(\mu_i^1, \Sigma_i^1,
\mu_j^2, \Sigma_j^2)$ for Definition 2. -/
def gmmCostMatrix {r t n : ℕ} (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) :
    Matrix (Fin r) (Fin t) ℝ :=
  Matrix.of fun i j ↦
    TauCeti.gaussianWassersteinSq (g₁.means i) (g₂.means j) (g₁.covs i) (g₂.covs j)

/-- Definitional unfolding of `gmmCostMatrix`. -/
theorem gmmCostMatrix_def {r t n : ℕ} (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) :
    gmmCostMatrix g₁ g₂ = Matrix.of (fun i j ↦
      TauCeti.gaussianWassersteinSq (g₁.means i) (g₂.means j) (g₁.covs i) (g₂.covs j)) := rfl

/-- Entrywise evaluation of `gmmCostMatrix`. -/
@[simp, grind =]
theorem gmmCostMatrix_apply {r t n : ℕ} (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n)
    (i : Fin r) (j : Fin t) :
    gmmCostMatrix g₁ g₂ i j =
      TauCeti.gaussianWassersteinSq (g₁.means i) (g₂.means j) (g₁.covs i) (g₂.covs j) := rfl

/-- Nonnegativity of every entry of `gmmCostMatrix`. -/
theorem gmmCostMatrix_nonneg {r t n : ℕ} (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n)
    (i : Fin r) (j : Fin t) : 0 ≤ gmmCostMatrix g₁ g₂ i j :=
  MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef
    (g₁.posSemidef i) (g₂.posSemidef j) (g₁.means i) (g₂.means j)

/-- Squared GMM-Wasserstein distance $W_{\mathrm{GMM}}^2(g_1, g_2)$
(Definition 2). -/
def gmmWassersteinSq {r t n : ℕ} (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) : ℝ :=
  discreteOMTVal (gmmCostMatrix g₁ g₂) g₁.realWeights g₂.realWeights

/-- Definitional unfolding of `gmmWassersteinSq`. -/
theorem gmmWassersteinSq_def {r t n : ℕ} (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) :
    gmmWassersteinSq g₁ g₂ =
      discreteOMTVal (gmmCostMatrix g₁ g₂) g₁.realWeights g₂.realWeights := rfl

/-- GMM-Wasserstein distance $W_{\mathrm{GMM}}(g_1, g_2) = \sqrt{W_{\mathrm{GMM}}^2(g_1, g_2)}$
(Definition 2). -/
def gmmWasserstein {r t n : ℕ} (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) : ℝ :=
  Real.sqrt (gmmWassersteinSq g₁ g₂)

/-- Definitional unfolding of `gmmWasserstein`. -/
theorem gmmWasserstein_def {r t n : ℕ} (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) :
    gmmWasserstein g₁ g₂ = Real.sqrt (gmmWassersteinSq g₁ g₂) := rfl

/-- Attainment of an optimal transport plan `M⋆` for `gmmWassersteinSq g₁ g₂`. -/
theorem exists_isMinOn_gmmWassersteinSq {r t n : ℕ}
    (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) :
    ∃ M ∈ transportPolytope g₁.realWeights g₂.realWeights,
      IsMinOn (discreteOMTObj (gmmCostMatrix g₁ g₂))
        (transportPolytope g₁.realWeights g₂.realWeights) M ∧
      gmmWassersteinSq g₁ g₂ = discreteOMTObj (gmmCostMatrix g₁ g₂) M := by
  obtain ⟨M, hM, hmin⟩ := exists_isMinOn_discreteOMTObj (gmmCostMatrix g₁ g₂)
    g₁.isWeightVec_realWeights g₂.isWeightVec_realWeights
  exact ⟨M, hM, hmin, discreteOMTVal_eq_of_isMinOn hM hmin⟩

/-- Nonnegativity of `gmmWassersteinSq`. -/
theorem gmmWassersteinSq_nonneg {r t n : ℕ}
    (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) :
    0 ≤ gmmWassersteinSq g₁ g₂ :=
  discreteOMTVal_nonneg (gmmCostMatrix_nonneg g₁ g₂)
    g₁.isWeightVec_realWeights g₂.isWeightVec_realWeights

/-- Square of `gmmWasserstein` recovers `gmmWassersteinSq`. -/
@[simp, grind =]
theorem sq_gmmWasserstein {r t n : ℕ} (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) :
    gmmWasserstein g₁ g₂ ^ 2 = gmmWassersteinSq g₁ g₂ :=
  Real.sq_sqrt (gmmWassersteinSq_nonneg g₁ g₂)

/-- Symmetry of `gmmWassersteinSq`. -/
theorem gmmWassersteinSq_comm {r t n : ℕ} (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) :
    gmmWassersteinSq g₁ g₂ = gmmWassersteinSq g₂ g₁ := by
  have hC : (gmmCostMatrix g₁ g₂)ᵀ = gmmCostMatrix g₂ g₁ := by
    ext j i
    simp only [Matrix.transpose_apply, gmmCostMatrix_apply]
    exact MeasureTheory.gaussianWassersteinSq_comm
      (g₁.posSemidef i) (g₂.posSemidef j) (g₁.means i) (g₂.means j)
  rw [gmmWassersteinSq_def, gmmWassersteinSq_def, ← hC, discreteOMTVal_transpose]

/-- Symmetry of `gmmWasserstein`. -/
theorem gmmWasserstein_comm {r t n : ℕ} (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) :
    gmmWasserstein g₁ g₂ = gmmWasserstein g₂ g₁ := by
  rw [gmmWasserstein_def, gmmWasserstein_def, gmmWassersteinSq_comm]

/-- Self-distance vanishes: `gmmWassersteinSq g g = 0`. -/
@[simp, grind =]
theorem gmmWassersteinSq_self {r n : ℕ} (g : GaussianMixture r n) :
    gmmWassersteinSq g g = 0 :=
  discreteOMTVal_self_eq_zero (gmmCostMatrix_nonneg g g)
    (fun i ↦ by
      simp only [gmmCostMatrix_apply]
      exact MeasureTheory.gaussianWassersteinSq_self (g.posSemidef i) (g.means i))
    g.isWeightVec_realWeights

/-- Self-distance vanishes: `gmmWasserstein g g = 0`. -/
@[simp, grind =]
theorem gmmWasserstein_self {r n : ℕ} (g : GaussianMixture r n) :
    gmmWasserstein g g = 0 := by
  simp [gmmWasserstein_def]

/-- `gmmWassersteinSq` bounds the squared true 2-Wasserstein distance `wassersteinTwoSq` between
the corresponding GMM probability measures from above. -/
theorem wassersteinTwoSq_le_gmmWassersteinSq {r t n : ℕ}
    (g₁ : GaussianMixture r n) (g₂ : GaussianMixture t n) :
    wassersteinTwoSq g₁.toMeasure g₂.toMeasure ≤ gmmWassersteinSq g₁ g₂ := by
  obtain ⟨M, hM, -, hval⟩ := exists_isMinOn_gmmWassersteinSq g₁ g₂
  rw [hval, wassersteinTwoSq_def]
  have hpi : ∀ i j, ∃ π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      TauCeti.IsCoupling π (multivariateGaussian (g₁.means i) (g₁.covs i))
        (multivariateGaussian (g₂.means j) (g₂.covs j)) ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π =
        TauCeti.gaussianWassersteinSq (g₁.means i) (g₂.means j) (g₁.covs i) (g₂.covs j) := by
    intro i j
    let L := (g₁.posSemidef i).minimalCholesky
    let R := (g₂.posSemidef j).minimalCholesky
    have hL : L * Lᵀ = g₁.covs i := (g₁.posSemidef i).minimalCholesky_mul_transpose
    have hR : R * Rᵀ = g₂.covs j := (g₂.posSemidef j).minimalCholesky_mul_transpose
    have hleast := MeasureTheory.isLeast_integral_norm_sub_sq_gaussianOrthogonalCoupling
      (g₁.means i) (g₂.means j) L R
    rcases hleast.1 with ⟨Q, hQ, hQ_eq⟩
    dsimp only at hQ_eq
    refine ⟨MeasureTheory.gaussianOrthogonalCoupling (g₁.means i) (g₂.means j) L R Q, ?_, ?_⟩
    · have hcpl := MeasureTheory.isCoupling_gaussianOrthogonalCoupling
        (g₁.means i) (g₂.means j) L R hQ
      rwa [hL, hR] at hcpl
    · rw [hQ_eq, hL, hR,
        MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef
          (g₁.posSemidef i) (g₂.posSemidef j)]
  choose π hπ_cpl hπ_cost using hpi
  let πProd : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    ∑ i, ∑ j, ENNReal.ofReal (M i j) • π i j
  have hπProd_cpl : TauCeti.IsCoupling πProd g₁.toMeasure g₂.toMeasure := by
    refine ⟨?_, ?_⟩
    · ext s hs
      simp only [πProd, Measure.fst_apply hs, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      rw [GaussianMixture.toMeasure_def, TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ∀ j, π i j (Prod.fst ⁻¹' s) =
          multivariateGaussian (g₁.means i) (g₁.covs i) s := fun j ↦ by
        rw [← Measure.fst_apply hs, (hπ_cpl i j).fst_eq]
      simp_rw [h1]
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hM.1 i j,
        hM.2.1 i, GaussianMixture.realWeights_apply, ENNReal.ofReal_coe_nnreal]
    · ext s hs
      simp only [πProd, Measure.snd_apply hs, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm, GaussianMixture.toMeasure_def,
        TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h2 : ∀ i, π i j (Prod.snd ⁻¹' s) =
          multivariateGaussian (g₂.means j) (g₂.covs j) s := fun i ↦ by
        rw [← Measure.snd_apply hs, (hπ_cpl i j).snd_eq]
      simp_rw [h2]
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hM.1 i j,
        hM.2.2 j, GaussianMixture.realWeights_apply, ENNReal.ofReal_coe_nnreal]
  have hw2 : TauCeti.wassersteinEDist 2 g₁.toMeasure g₂.toMeasure ^ 2 ≤
      ENNReal.ofReal (discreteOMTObj (gmmCostMatrix g₁ g₂) M) := by
    rw [← ENNReal.rpow_two, show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp,
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top]
    refine (TauCeti.transportCost_le_lintegral hπProd_cpl _).trans_eq ?_
    have hlint : ∀ i j, ∫⁻ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal ∂(π i j) =
        ENNReal.ofReal (gmmCostMatrix g₁ g₂ i j) := by
      intro i j
      have hfst : MemLp (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → _) 2
          (π i j) :=
        IsGaussian.memLp_two_id.comp_measurePreserving (hπ_cpl i j).measurePreserving_fst
      have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → _) 2
          (π i j) :=
        IsGaussian.memLp_two_id.comp_measurePreserving (hπ_cpl i j).measurePreserving_snd
      have hsub := hfst.sub hsnd
      have hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖z.1 - z.2‖ ^ 2) (π i j) :=
        (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
        (TauCeti.lintegral_edist_sq_eq_ofReal_integral hint).trans
          (by rw [hπ_cost i j, gmmCostMatrix_apply])
    dsimp only [πProd]
    rw [lintegral_finsetSum_measure, discreteOMTObj_def,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hM.1 i j) (gmmCostMatrix_nonneg g₁ g₂ i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_finsetSum_measure,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        mul_nonneg (hM.1 i j) (gmmCostMatrix_nonneg g₁ g₂ i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, hlint i j, ← ENNReal.ofReal_mul (hM.1 i j)]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw2
  rw [ENNReal.toReal_pow, discreteOMTObj_def,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hM.1 i j) (gmmCostMatrix_nonneg g₁ g₂ i j)), ← discreteOMTObj_def] at hreal
  exact hreal

end GmmWasserstein

end Papers.arxiv_2501_02866

end

end
