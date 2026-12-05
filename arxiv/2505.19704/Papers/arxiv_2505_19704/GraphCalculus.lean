module

public import PaperLib.Combinatorics.GraphCurvature.BakryEmery
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Discrete Calculus, Elliptic Estimates, and Tzitzéica Operators on Finite Graphs

This module develops the discrete analysis, integration-by-parts identities, maximum principles,
smooth nonlinear PDE maps, linearized determinant positivity, and $L^\infty$ oscillation estimate
underlying the study of the Tzitzéica and generalized Tzitzéica equations on connected finite
weighted graphs in Kaizhe Chen and Heng Zhang, *"Existence results for Tzitzéica equation via
topological degree method on graphs"* (`arXiv:2505.19704v1`).

## Main declarations

- **Gradient norm, measure integration, and vertex extrema**:
  `Papers.arxiv_2505_19704.gradNorm`, `Papers.arxiv_2505_19704.muIntegral`,
  `Papers.arxiv_2505_19704.graphVol`, `Papers.arxiv_2505_19704.muAverage`,
  `Papers.arxiv_2505_19704.vertexSup`, `Papers.arxiv_2505_19704.vertexInf`,
  `Papers.arxiv_2505_19704.norm_eq_vertexSup_abs`, `Papers.arxiv_2505_19704.abs_le_iff`,
  `Papers.arxiv_2505_19704.abs_lt_iff`,
  `Papers.arxiv_2505_19704.norm_eq_max_vertexSup_neg_vertexInf`.
- **Nonlinear Tzitzéica PDE maps and homotopy deformation**:
  `Papers.arxiv_2505_19704.tzitzeicaMap`, `Papers.arxiv_2505_19704.genTzitzeicaMap`,
  `Papers.arxiv_2505_19704.genTzitzeicaDeform`, `Papers.arxiv_2505_19704.genTzitzeicaDeform_one`,
  `Papers.arxiv_2505_19704.genTzitzeicaDeform_zero`,
  `Papers.arxiv_2505_19704.genTzitzeicaMap_zero`.
- **Integration by parts, maximum principles, and connected Laplacian kernel**:
  `Papers.arxiv_2505_19704.muIntegral_gammaBilin_eq_half_sum`,
  `Papers.arxiv_2505_19704.muIntegral_gammaBilin_eq_neg_mul_weightedLaplacian`,
  `Papers.arxiv_2505_19704.muIntegral_gammaBilin_eq`,
  `Papers.arxiv_2505_19704.muIntegral_gamma_eq_neg_mul_weightedLaplacian`,
  `Papers.arxiv_2505_19704.muIntegral_weightedLaplacian_eq_zero`,
  `Papers.arxiv_2505_19704.neg_weightedLaplacian_nonneg_of_forall_le`,
  `Papers.arxiv_2505_19704.neg_weightedLaplacian_nonpos_of_forall_ge`,
  `Papers.arxiv_2505_19704.gamma_eq_zero_iff_const`,
  `Papers.arxiv_2505_19704.weightedLaplacian_eq_zero_iff_const`.
- **Continuous linear Laplacian, positive shifted determinant, and $C^\infty$ calculus**:
  `Papers.arxiv_2505_19704.negWeightedLaplacianCLM`,
  `Papers.arxiv_2505_19704.det_negWeightedLaplacianCLM_add_smul_id_pos`,
  `Papers.arxiv_2505_19704.tzitzeicaFDerivCLM`,
  `Papers.arxiv_2505_19704.contDiff_tzitzeicaMap`,
  `Papers.arxiv_2505_19704.continuous_tzitzeicaMap`,
  `Papers.arxiv_2505_19704.hasFDerivAt_tzitzeicaMap`,
  `Papers.arxiv_2505_19704.hasFDerivAt_tzitzeicaMap_zero_const`,
  `Papers.arxiv_2505_19704.contDiff_genTzitzeicaMap`,
  `Papers.arxiv_2505_19704.continuous_genTzitzeicaMap`,
  `Papers.arxiv_2505_19704.contDiff_uncurry_genTzitzeicaDeform`,
  `Papers.arxiv_2505_19704.continuous_uncurry_genTzitzeicaDeform`,
  `Papers.arxiv_2505_19704.hasFDerivAt_half_muIntegral_gamma`.
- **Elliptic oscillation estimate**:
  `Papers.arxiv_2505_19704.exists_oscillation_le_norm_weightedLaplacian`.

## Source correspondence

Anchored to `main.tex`:

- Section 1 preliminary graph calculus (lines 194–213): `SimpleGraph.weightedLaplacian`,
  `SimpleGraph.gammaBilin`, `SimpleGraph.gamma`, `Papers.arxiv_2505_19704.gradNorm`,
  `Papers.arxiv_2505_19704.muIntegral`, `Papers.arxiv_2505_19704.graphVol`,
  `Papers.arxiv_2505_19704.muAverage`, `Papers.arxiv_2505_19704.vertexSup`,
  `Papers.arxiv_2505_19704.vertexInf`.
- Equations `\eqref{eq:T1}`, `\eqref{deg1}`, `\eqref{eq:T2}`, `\eqref{deg2}`, and
  `\eqref{defor:T2}`: `Papers.arxiv_2505_19704.tzitzeicaMap`,
  `Papers.arxiv_2505_19704.genTzitzeicaMap`, `Papers.arxiv_2505_19704.genTzitzeicaDeform`.
- Section 2 `\label{ellestimate}`: `exists_oscillation_le_norm_weightedLaplacian`.
- Section 2 linearized degree calculation (`\eqref{defor-u1}`, line 346):
  `Papers.arxiv_2505_19704.hasFDerivAt_tzitzeicaMap_zero_const`,
  `Papers.arxiv_2505_19704.det_negWeightedLaplacianCLM_add_smul_id_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2505_19704

open SimpleGraph

/-! ### Pointwise Laplacian Algebraic Lemmas and Gradient Norm -/

section PointwiseOperators

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℝ) (μ : V → ℝ)

@[simp]
lemma weightedLaplacian_zero (x : V) : G.weightedLaplacian w μ 0 x = 0 := by
  simp [weightedLaplacian_def]

@[simp]
lemma weightedLaplacian_const (c : ℝ) (x : V) : G.weightedLaplacian w μ (fun _ ↦ c) x = 0 := by
  simp [weightedLaplacian_def]

/-- Additivity of the discrete weighted Laplacian `SimpleGraph.weightedLaplacian`. -/
theorem weightedLaplacian_add (u v : V → ℝ) (x : V) :
    G.weightedLaplacian w μ (u + v) x =
      G.weightedLaplacian w μ u x + G.weightedLaplacian w μ v x := by
  rw [weightedLaplacian_def, weightedLaplacian_def, weightedLaplacian_def, ← mul_add,
    ← Finset.sum_add_distrib]
  exact congrArg ((μ x)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring)

/-- Homogeneity of the discrete weighted Laplacian `SimpleGraph.weightedLaplacian`. -/
theorem weightedLaplacian_smul (c : ℝ) (u : V → ℝ) (x : V) :
    G.weightedLaplacian w μ (c • u) x = c * G.weightedLaplacian w μ u x := by
  rw [weightedLaplacian_def, weightedLaplacian_def]
  have hsum : (∑ y ∈ G.neighborFinset x, w x y * (c * u y - c * u x)) =
      c * ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Pi.smul_apply, smul_eq_mul, hsum]; ring

private lemma weightedLaplacian_neg (u : V → ℝ) (x : V) :
    G.weightedLaplacian w μ (-u) x = -G.weightedLaplacian w μ u x := by
  simpa using weightedLaplacian_smul G w μ (-1) u x

private lemma weightedLaplacian_sub (u v : V → ℝ) (x : V) :
    G.weightedLaplacian w μ (u - v) x =
      G.weightedLaplacian w μ u x - G.weightedLaplacian w μ v x := by
  rw [sub_eq_add_neg, weightedLaplacian_add G, weightedLaplacian_neg G, sub_eq_add_neg]

private lemma weightedLaplacian_add_const (u : V → ℝ) (c : ℝ) (x : V) :
    G.weightedLaplacian w μ (fun y ↦ u y + c) x = G.weightedLaplacian w μ u x := by
  simp [weightedLaplacian_def]

private lemma weightedLaplacian_sub_const (u : V → ℝ) (c : ℝ) (x : V) :
    G.weightedLaplacian w μ (fun y ↦ u y - c) x = G.weightedLaplacian w μ u x := by
  simp [weightedLaplacian_def]

@[simp]
lemma gammaBilin_zero_left (v : V → ℝ) (x : V) : G.gammaBilin w μ 0 v x = 0 := by
  simp [gammaBilin_def]

@[simp]
lemma gammaBilin_zero_right (u : V → ℝ) (x : V) : G.gammaBilin w μ u 0 x = 0 := by
  simp [gammaBilin_def]

@[simp]
lemma gammaBilin_const_right (u : V → ℝ) (c : ℝ) (x : V) :
    G.gammaBilin w μ u (fun _ ↦ c) x = 0 := by simp [gammaBilin_def]

@[simp]
lemma gamma_zero (x : V) : G.gamma w μ 0 x = 0 := by simp [gamma_def]

@[simp]
lemma gamma_const (c : ℝ) (x : V) : G.gamma w μ (fun _ ↦ c) x = 0 := by simp [gamma_def]

/-- Symmetry of the bilinear carré du champ `SimpleGraph.gammaBilin`. -/
theorem gammaBilin_comm (u v : V → ℝ) (x : V) :
    G.gammaBilin w μ u v x = G.gammaBilin w μ v u x := by
  rw [gammaBilin_def, gammaBilin_def]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Pointwise gradient length `|∇u|(x) := √(Γ(u)(x))` on a locally finite weighted graph. -/
noncomputable def gradNorm (u : V → ℝ) (x : V) : ℝ := Real.sqrt (G.gamma w μ u x)

lemma gradNorm_def (u : V → ℝ) (x : V) : gradNorm G w μ u x = Real.sqrt (G.gamma w μ u x) := rfl

@[simp]
lemma gradNorm_zero (x : V) : gradNorm G w μ 0 x = 0 := by simp [gradNorm_def]

@[simp]
lemma gradNorm_const (c : ℝ) (x : V) : gradNorm G w μ (fun _ ↦ c) x = 0 := by simp [gradNorm_def]

/-- Pointwise nonnegativity of `gradNorm`. -/
theorem gradNorm_nonneg (u : V → ℝ) (x : V) : 0 ≤ gradNorm G w μ u x := Real.sqrt_nonneg _

end PointwiseOperators

/-- Squaring `gradNorm` recovers `SimpleGraph.gamma` under positive symmetric edge
weights and positive vertex measure at `x`. -/
theorem sq_gradNorm {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    {μ : V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V} (hμ : 0 < μ x) (u : V → ℝ) :
    gradNorm G w μ u x ^ 2 = G.gamma w μ u x := by
  rw [gradNorm_def, Real.sq_sqrt (G.gamma_nonneg hw hμ u)]

/-! ### Discrete Measure Integration, Graph Volume, and Integral Average -/

section MeasureIntegral

variable {V : Type*} [Fintype V]

/-- Discrete integral `∫_V u dμ := ∑ x, μ x * u x` on a finite vertex type `V`. -/
def muIntegral (μ u : V → ℝ) : ℝ := ∑ x : V, μ x * u x

lemma muIntegral_def (μ u : V → ℝ) : muIntegral μ u = ∑ x : V, μ x * u x := rfl

/-- Total volume `Vol(G) := ∑ x, μ x` of a finite vertex type `V` with measure `μ`. -/
def graphVol (μ : V → ℝ) : ℝ := ∑ x : V, μ x

lemma graphVol_def (μ : V → ℝ) : graphVol μ = ∑ x : V, μ x := rfl

/-- Integral average `ū := (Vol(G))⁻¹ * ∫_V u dμ` on a finite vertex type `V`. -/
noncomputable def muAverage (μ u : V → ℝ) : ℝ := (graphVol μ)⁻¹ * muIntegral μ u

lemma muAverage_def (μ u : V → ℝ) : muAverage μ u = (graphVol μ)⁻¹ * muIntegral μ u := rfl

@[simp, grind =]
lemma muIntegral_zero (μ : V → ℝ) : muIntegral μ 0 = 0 := by simp [muIntegral_def]

@[simp, grind =]
lemma muIntegral_one (μ : V → ℝ) : muIntegral μ 1 = graphVol μ := by
  simp [muIntegral_def, graphVol_def]

@[simp, grind =]
lemma muIntegral_add (μ u v : V → ℝ) :
    muIntegral μ (u + v) = muIntegral μ u + muIntegral μ v := by
  simp only [muIntegral_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
lemma muIntegral_neg (μ u : V → ℝ) : muIntegral μ (-u) = -muIntegral μ u := by
  simp [muIntegral_def, Finset.sum_neg_distrib]

@[simp, grind =]
lemma muIntegral_sub (μ u v : V → ℝ) :
    muIntegral μ (u - v) = muIntegral μ u - muIntegral μ v := by
  rw [sub_eq_add_neg, muIntegral_add, muIntegral_neg, sub_eq_add_neg]

@[simp, grind =]
lemma muIntegral_smul (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    muIntegral μ (c • u) = c * muIntegral μ u := by
  rw [muIntegral_def, muIntegral_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Discrete integral of a constant function equals `c * graphVol μ`. -/
@[simp]
lemma muIntegral_const (μ : V → ℝ) (c : ℝ) : muIntegral μ (fun _ ↦ c) = c * graphVol μ := by
  rw [muIntegral_def, graphVol_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Monotonicity of `SimpleGraph.muIntegral` for a nonnegative vertex measure `μ`. -/
theorem muIntegral_mono {μ u v : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (huv : ∀ x, u x ≤ v x) :
    muIntegral μ u ≤ muIntegral μ v :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (huv x) (hμ x)

/-- Nonnegativity of `SimpleGraph.muIntegral` when both `μ` and `u` are pointwise nonnegative. -/
theorem muIntegral_nonneg {μ u : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hu : ∀ x, 0 ≤ u x) :
    0 ≤ muIntegral μ u :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (hu x)

/-- Strict positivity of `SimpleGraph.muIntegral` when `μ` is strictly positive, `u` is pointwise
nonnegative, and `u` is strictly positive at some vertex. -/
theorem muIntegral_pos_of_nonneg_of_exists_pos {μ u : V → ℝ} (hμ : ∀ x, 0 < μ x)
    (hu : ∀ x, 0 ≤ u x) (hex : ∃ x, 0 < u x) : 0 < muIntegral μ u := by
  rcases hex with ⟨x₀, hx₀⟩
  exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hμ x).le (hu x))
    ⟨x₀, Finset.mem_univ x₀, mul_pos (hμ x₀) hx₀⟩

/-- Strict positivity of `SimpleGraph.muIntegral` for strictly positive `μ` and `u` on a nonempty
finite vertex set. -/
theorem muIntegral_pos_of_pos [Nonempty V] {μ u : V → ℝ} (hμ : ∀ x, 0 < μ x)
    (hu : ∀ x, 0 < u x) : 0 < muIntegral μ u :=
  Finset.sum_pos (fun x _ ↦ mul_pos (hμ x) (hu x)) Finset.univ_nonempty

/-- Strict positivity of `SimpleGraph.graphVol` for a strictly positive measure `μ` on a nonempty
finite vertex set. -/
theorem graphVol_pos [Nonempty V] {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) : 0 < graphVol μ :=
  Finset.sum_pos (fun x _ ↦ hμ x) Finset.univ_nonempty

/-- Integral average of a constant function on a nonempty finite vertex set with positive measure
equals that constant. -/
theorem muAverage_const [Nonempty V] {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (c : ℝ) :
    muAverage μ (fun _ ↦ c) = c := by
  have hvol : graphVol μ ≠ 0 := (graphVol_pos hμ).ne'
  rw [muAverage_def, muIntegral_const]; field_simp [hvol]

/-- Subtracting `SimpleGraph.muAverage μ u` yields a function with zero `μ`-integral. -/
theorem muIntegral_sub_muAverage_eq_zero {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    muIntegral μ (fun x ↦ u x - muAverage μ u) = 0 := by
  change muIntegral μ (u - fun _ ↦ muAverage μ u) = 0
  rw [muIntegral_sub, muIntegral_const]
  by_cases hV : Nonempty V
  · have hvol : graphVol μ ≠ 0 := (graphVol_pos hμ).ne'
    rw [muAverage_def]; field_simp [hvol]; ring
  · rw [not_nonempty_iff] at hV; simp [muIntegral_def, graphVol_def]

end MeasureIntegral

/-! ### Pointwise Vertex Extrema and $L^\infty(V)$ Norm -/

section VertexExtrema

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Maximum `max_V u` of a real-valued function on a nonempty finite vertex type `V`. -/
def vertexSup (u : V → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty u

lemma vertexSup_def (u : V → ℝ) : vertexSup u = Finset.univ.sup' Finset.univ_nonempty u := rfl

/-- Minimum `min_V u` of a real-valued function on a nonempty finite vertex type `V`. -/
def vertexInf (u : V → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty u

lemma vertexInf_def (u : V → ℝ) : vertexInf u = Finset.univ.inf' Finset.univ_nonempty u := rfl

/-- Every vertex value is bounded above by `SimpleGraph.vertexSup u`. -/
theorem le_vertexSup (u : V → ℝ) (x : V) : u x ≤ vertexSup u :=
  Finset.le_sup' u (Finset.mem_univ x)

/-- Every vertex value is bounded below by `SimpleGraph.vertexInf u`. -/
theorem vertexInf_le (u : V → ℝ) (x : V) : vertexInf u ≤ u x :=
  Finset.inf'_le u (Finset.mem_univ x)

@[simp, grind =]
lemma vertexSup_le_iff {u : V → ℝ} {c : ℝ} : vertexSup u ≤ c ↔ ∀ x, u x ≤ c := by
  simp [vertexSup_def]

@[simp, grind =]
lemma le_vertexInf_iff {u : V → ℝ} {c : ℝ} : c ≤ vertexInf u ↔ ∀ x, c ≤ u x := by
  simp [vertexInf_def]

@[simp, grind =]
lemma vertexSup_lt_iff {u : V → ℝ} {c : ℝ} : vertexSup u < c ↔ ∀ x, u x < c := by
  simp [vertexSup_def]

@[simp, grind =]
lemma lt_vertexInf_iff {u : V → ℝ} {c : ℝ} : c < vertexInf u ↔ ∀ x, c < u x := by
  simp [vertexInf_def]

/-- `SimpleGraph.vertexSup u` is attained at some vertex `x : V`. -/
theorem exists_eq_vertexSup (u : V → ℝ) : ∃ x : V, u x = vertexSup u := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u; exact ⟨x, hx.symm⟩

/-- `SimpleGraph.vertexInf u` is attained at some vertex `x : V`. -/
theorem exists_eq_vertexInf (u : V → ℝ) : ∃ x : V, u x = vertexInf u := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u; exact ⟨x, hx.symm⟩

/-- On a nonempty finite vertex set, `SimpleGraph.vertexInf u ≤ SimpleGraph.vertexSup u`. -/
theorem vertexInf_le_vertexSup (u : V → ℝ) : vertexInf u ≤ vertexSup u := by
  obtain ⟨x⟩ := ‹Nonempty V›; exact (vertexInf_le u x).trans (le_vertexSup u x)

@[simp]
lemma vertexSup_const (c : ℝ) : vertexSup (fun _ : V ↦ c) = c := by
  obtain ⟨x⟩ := ‹Nonempty V›
  exact le_antisymm (vertexSup_le_iff.mpr fun _ ↦ le_rfl) (le_vertexSup (fun _ : V ↦ c) x)

@[simp]
lemma vertexInf_const (c : ℝ) : vertexInf (fun _ : V ↦ c) = c := by
  obtain ⟨x⟩ := ‹Nonempty V›
  exact le_antisymm (vertexInf_le (fun _ : V ↦ c) x) (le_vertexInf_iff.mpr fun _ ↦ le_rfl)

/-- Shifting `u` by a constant shifts `SimpleGraph.vertexSup` by the same constant. -/
theorem vertexSup_add_const (u : V → ℝ) (c : ℝ) :
    vertexSup (fun x ↦ u x + c) = vertexSup u + c := by
  obtain ⟨x, hx⟩ := exists_eq_vertexSup u
  exact le_antisymm (vertexSup_le_iff.mpr fun y ↦ by linarith [le_vertexSup u y])
    (hx ▸ le_vertexSup (fun y ↦ u y + c) x)

/-- Shifting `u` by a constant shifts `SimpleGraph.vertexInf` by the same constant. -/
theorem vertexInf_add_const (u : V → ℝ) (c : ℝ) :
    vertexInf (fun x ↦ u x + c) = vertexInf u + c := by
  obtain ⟨x, hx⟩ := exists_eq_vertexInf u
  exact le_antisymm (hx ▸ vertexInf_le (fun y ↦ u y + c) x)
    (le_vertexInf_iff.mpr fun y ↦ by linarith [vertexInf_le u y])

/-- The `L^\infty` norm `‖u‖` on `V → ℝ` equals `max_V |u|`. -/
theorem norm_eq_vertexSup_abs (u : V → ℝ) : ‖u‖ = vertexSup (fun x ↦ |u x|) := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hnn : 0 ≤ vertexSup (fun x ↦ |u x|) :=
    (abs_nonneg (u x₀)).trans (le_vertexSup (fun x ↦ |u x|) x₀)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hnn).mpr fun x ↦ ?_)
    (vertexSup_le_iff.mpr fun x ↦ ?_)
  · simpa [Real.norm_eq_abs] using le_vertexSup (fun y ↦ |u y|) x
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm u x

/-- On a nonempty finite vertex set, `‖u‖ ≤ c` holds if and only if `|u x| ≤ c` for all `x`. -/
theorem abs_le_iff {u : V → ℝ} {c : ℝ} : (∀ x, |u x| ≤ c) ↔ ‖u‖ ≤ c := by
  rw [norm_eq_vertexSup_abs, vertexSup_le_iff]

/-- On a nonempty finite vertex set, `‖u‖ < c` holds if and only if `|u x| < c` for all `x`. -/
theorem abs_lt_iff {u : V → ℝ} {c : ℝ} : (∀ x, |u x| < c) ↔ ‖u‖ < c := by
  rw [norm_eq_vertexSup_abs, vertexSup_lt_iff]

/-- The `L^\infty` norm `‖u‖` on `V → ℝ` equals `max (vertexSup u) (-vertexInf u)`. -/
theorem norm_eq_max_vertexSup_neg_vertexInf (u : V → ℝ) :
    ‖u‖ = max (vertexSup u) (-vertexInf u) := by
  rw [norm_eq_vertexSup_abs]
  refine le_antisymm (vertexSup_le_iff.mpr fun x ↦ abs_le.mpr ⟨?_, ?_⟩) (max_le ?_ ?_)
  · linarith [vertexInf_le u x, le_max_right (vertexSup u) (-vertexInf u)]
  · exact (le_vertexSup u x).trans (le_max_left _ _)
  · obtain ⟨x, hx⟩ := exists_eq_vertexSup u
    exact hx ▸ (le_abs_self (u x)).trans (le_vertexSup (fun y ↦ |u y|) x)
  · obtain ⟨x, hx⟩ := exists_eq_vertexInf u
    exact (congrArg Neg.neg hx).symm.trans_le
      ((neg_le_abs (u x)).trans (le_vertexSup (fun y ↦ |u y|) x))

end VertexExtrema

/-! ### Nonlinear Tzitzéica PDE Maps and Homotopy Deformation -/

section NonlinearMaps

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Nonlinear Tzitzéica operator
`𝓕_{h₁, h₂}(u)(x) := -Δ u(x) + h₁(x) e^{A u(x)} + h₂(x) e^{-B u(x)}`
on a locally finite weighted graph `(G, w, μ)`. -/
noncomputable def tzitzeicaMap (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ u : V → ℝ) : V → ℝ :=
  fun x ↦ -G.weightedLaplacian w μ u x + h₁ x * Real.exp (A * u x) + h₂ x * Real.exp (-B * u x)

lemma tzitzeicaMap_def (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ u : V → ℝ) :
    tzitzeicaMap G w μ A B h₁ h₂ u =
      fun x ↦ -G.weightedLaplacian w μ u x + h₁ x * Real.exp (A * u x) +
        h₂ x * Real.exp (-B * u x) := rfl

@[simp, grind =]
lemma tzitzeicaMap_apply (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ u : V → ℝ) (x : V) :
    tzitzeicaMap G w μ A B h₁ h₂ u x =
      -G.weightedLaplacian w μ u x + h₁ x * Real.exp (A * u x) + h₂ x * Real.exp (-B * u x) := rfl

/-- Generalized Tzitzéica operator
`𝓖_{h₁, h₂}(u)(x) := -Δ u(x) + h₁(x) e^{A u(x)} (e^{A u(x)} - 1)`
`+ h₂(x) e^{-B u(x)} (e^{-B u(x)} - 1)` on a locally finite weighted graph `(G, w, μ)`. -/
noncomputable def genTzitzeicaMap (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ u : V → ℝ) :
    V → ℝ :=
  fun x ↦ -G.weightedLaplacian w μ u x + h₁ x * Real.exp (A * u x) * (Real.exp (A * u x) - 1) +
    h₂ x * Real.exp (-B * u x) * (Real.exp (-B * u x) - 1)

lemma genTzitzeicaMap_def (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ u : V → ℝ) :
    genTzitzeicaMap G w μ A B h₁ h₂ u =
      fun x ↦ -G.weightedLaplacian w μ u x + h₁ x * Real.exp (A * u x) * (Real.exp (A * u x) - 1) +
        h₂ x * Real.exp (-B * u x) * (Real.exp (-B * u x) - 1) := rfl

@[simp, grind =]
lemma genTzitzeicaMap_apply (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ u : V → ℝ) (x : V) :
    genTzitzeicaMap G w μ A B h₁ h₂ u x =
      -G.weightedLaplacian w μ u x + h₁ x * Real.exp (A * u x) * (Real.exp (A * u x) - 1) +
        h₂ x * Real.exp (-B * u x) * (Real.exp (-B * u x) - 1) := rfl

/-- The zero function is always a trivial solution of `genTzitzeicaMap`. -/
@[simp]
lemma genTzitzeicaMap_zero (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    genTzitzeicaMap G w μ A B h₁ h₂ 0 = 0 := by ext x; simp

/-- One-parameter homotopy deformation
`𝓖̃(u, t)(x) := -Δ u(x) + h₁(x) e^{A u(x)} (e^{A u(x)} - t) + h₂(x) e^{-B u(x)} (e^{-B u(x)} - t)`
interpolating between `tzitzeicaMap` with doubled exponents at `t = 0` and
`genTzitzeicaMap` at `t = 1`. -/
noncomputable def genTzitzeicaDeform (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ)
    (t : ℝ) (u : V → ℝ) : V → ℝ :=
  fun x ↦ -G.weightedLaplacian w μ u x + h₁ x * Real.exp (A * u x) * (Real.exp (A * u x) - t) +
    h₂ x * Real.exp (-B * u x) * (Real.exp (-B * u x) - t)

lemma genTzitzeicaDeform_def (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) (t : ℝ)
    (u : V → ℝ) :
    genTzitzeicaDeform G w μ A B h₁ h₂ t u =
      fun x ↦ -G.weightedLaplacian w μ u x + h₁ x * Real.exp (A * u x) * (Real.exp (A * u x) - t) +
        h₂ x * Real.exp (-B * u x) * (Real.exp (-B * u x) - t) := rfl

@[simp, grind =]
lemma genTzitzeicaDeform_apply (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) (t : ℝ)
    (u : V → ℝ) (x : V) :
    genTzitzeicaDeform G w μ A B h₁ h₂ t u x =
      -G.weightedLaplacian w μ u x + h₁ x * Real.exp (A * u x) * (Real.exp (A * u x) - t) +
        h₂ x * Real.exp (-B * u x) * (Real.exp (-B * u x) - t) := rfl

@[simp]
lemma genTzitzeicaDeform_one (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    genTzitzeicaDeform G w μ A B h₁ h₂ 1 = genTzitzeicaMap G w μ A B h₁ h₂ := rfl

@[simp]
lemma genTzitzeicaDeform_zero (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    genTzitzeicaDeform G w μ A B h₁ h₂ 0 = tzitzeicaMap G w μ (2 * A) (2 * B) h₁ h₂ := by
  ext u x
  simp only [genTzitzeicaDeform_apply, tzitzeicaMap_apply, sub_zero]
  have hA : Real.exp (A * u x) * Real.exp (A * u x) = Real.exp (2 * A * u x) := by
    rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
  have hB : Real.exp (-B * u x) * Real.exp (-B * u x) = Real.exp (-(2 * B) * u x) := by
    rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
  rw [mul_assoc (h₁ x), hA, mul_assoc (h₂ x), hB]

end NonlinearMaps

/-! ### Integration by Parts, Maximum Principles, and Connected Kernel -/

private lemma sum_neighborFinset_comm {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (F : V → V → ℝ) :
    (∑ x : V, ∑ y ∈ G.neighborFinset x, F x y) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, F y x := by
  classical
  have hnb : ∀ x : V, G.neighborFinset x = Finset.univ.filter (G.Adj x) := fun x ↦ by
    ext y; simp [mem_neighborFinset]
  simp_rw [hnb, Finset.sum_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [G.adj_comm]

/-- Discrete edge-sum formula for `∫_V Γ(u, v) dμ` when `μ` is strictly positive. -/
theorem muIntegral_gammaBilin_eq_half_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (u v : V → ℝ) :
    muIntegral μ (G.gammaBilin w μ u v) =
      (1 / 2) * ∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x) := by
  rw [muIntegral_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [gammaBilin_def]; have hne : μ x ≠ 0 := (hμ x).ne'; field_simp [hne]

/-- Discrete integration-by-parts identity `∫_V Γ(u, v) dμ = -∫_V v Δu dμ` for symmetric edge
weights and positive vertex measure. -/
theorem muIntegral_gammaBilin_eq_neg_mul_weightedLaplacian {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ}
    (hw : ∀ x y, w x y = w y x) (hμ : ∀ x, 0 < μ x) (u v : V → ℝ) :
    muIntegral μ (G.gammaBilin w μ u v) =
      -muIntegral μ (fun x ↦ v x * G.weightedLaplacian w μ u x) := by
  rw [muIntegral_gammaBilin_eq_half_sum G hμ u v]
  have hrhs : muIntegral μ (fun x ↦ v x * G.weightedLaplacian w μ u x) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * v x := by
    rw [muIntegral_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [weightedLaplacian_def, ← Finset.sum_mul]
    have hne : μ x ≠ 0 := (hμ x).ne'; field_simp [hne]
  have hsplit : (∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x)) =
      (∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * v y) -
        ∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * v x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap : (∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * v y) =
      -∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * v x := by
    rw [sum_neighborFinset_comm G (fun x y ↦ w x y * (u y - u x) * v y), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hw y x]; ring
  rw [hrhs, hsplit, hswap]; ring

/-- Combined discrete Dirichlet form and integration-by-parts identities for
`SimpleGraph.gammaBilin` under symmetric edge weights and positive vertex measure. -/
theorem muIntegral_gammaBilin_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {w : V → V → ℝ} {μ : V → ℝ} (hw : ∀ x y, w x y = w y x) (hμ : ∀ x, 0 < μ x) (u v : V → ℝ) :
    muIntegral μ (G.gammaBilin w μ u v) =
        (1 / 2) * ∑ x : V, ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x) ∧
      muIntegral μ (G.gammaBilin w μ u v) =
        -muIntegral μ (fun x ↦ v x * G.weightedLaplacian w μ u x) :=
  ⟨muIntegral_gammaBilin_eq_half_sum G hμ u v,
    muIntegral_gammaBilin_eq_neg_mul_weightedLaplacian G hw hμ u v⟩

/-- Diagonal discrete Green identity `∫_V Γ(u) dμ = -∫_V u Δu dμ` for symmetric edge weights and
positive vertex measure. -/
theorem muIntegral_gamma_eq_neg_mul_weightedLaplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ} (hw : ∀ x y, w x y = w y x)
    (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    muIntegral μ (G.gamma w μ u) = -muIntegral μ (fun x ↦ u x * G.weightedLaplacian w μ u x) :=
  muIntegral_gammaBilin_eq_neg_mul_weightedLaplacian G hw hμ u u

/-- Divergence theorem on a finite weighted graph: `∫_V Δu dμ = 0` for symmetric edge weights and
positive vertex measure. -/
theorem muIntegral_weightedLaplacian_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ} (hw : ∀ x y, w x y = w y x)
    (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    muIntegral μ (G.weightedLaplacian w μ u) = 0 := by
  have h := muIntegral_gammaBilin_eq_neg_mul_weightedLaplacian G hw hμ u (fun _ ↦ 1)
  have hzero : G.gammaBilin w μ u (fun _ ↦ 1) = 0 := funext (gammaBilin_const_right G w μ u 1)
  have hone : (fun x ↦ (1 : ℝ) * G.weightedLaplacian w μ u x) = G.weightedLaplacian w μ u := by
    ext x; ring
  rw [hzero, muIntegral_zero, hone] at h; linarith

/-- Discrete maximum principle: at a global maximizer `x₀` of `u`, `-Δ u(x₀) ≥ 0`. -/
theorem neg_weightedLaplacian_nonneg_of_forall_le {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} {x₀ : V}
    (hμ : 0 < μ x₀) {u : V → ℝ} (hu : ∀ y, u y ≤ u x₀) :
    0 ≤ -G.weightedLaplacian w μ u x₀ := by
  rw [weightedLaplacian_def]
  have hsum : -((μ x₀)⁻¹ * ∑ y ∈ G.neighborFinset x₀, w x₀ y * (u y - u x₀)) =
      (μ x₀)⁻¹ * ∑ y ∈ G.neighborFinset x₀, w x₀ y * (u x₀ - u y) := by
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg ((μ x₀)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hsum]
  exact mul_nonneg (inv_nonneg.mpr hμ.le) (Finset.sum_nonneg fun y hy ↦
    mul_nonneg (hw.nonneg ((G.mem_neighborFinset x₀ y).mp hy)) (sub_nonneg.mpr (hu y)))

/-- Discrete minimum principle: at a global minimizer `x₀` of `u`, `-Δ u(x₀) ≤ 0`. -/
theorem neg_weightedLaplacian_nonpos_of_forall_ge {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} {x₀ : V}
    (hμ : 0 < μ x₀) {u : V → ℝ} (hu : ∀ y, u x₀ ≤ u y) :
    -G.weightedLaplacian w μ u x₀ ≤ 0 := by
  have h := neg_weightedLaplacian_nonneg_of_forall_le hw hμ (u := -u) fun y ↦ neg_le_neg (hu y)
  rw [weightedLaplacian_neg G] at h; linarith

private lemma eq_of_reachable_of_adj_eq {V : Type*} {G : SimpleGraph V} {u : V → ℝ}
    (hadj : ∀ {x y : V}, G.Adj x y → u x = u y) {x y : V} (hr : G.Reachable x y) :
    u x = u y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj h).trans ih

/-- On a connected graph with positive symmetric edge weights and positive vertex measure,
`Γ(u) = 0` everywhere if and only if `u` is constant. -/
theorem gamma_eq_zero_iff_const {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    (∀ x, G.gamma w μ u x = 0) ↔ ∃ c : ℝ, u = fun _ ↦ c := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hadj : ∀ {x y : V}, G.Adj x y → u x = u y := fun {x y} hxy ↦
      ((G.gamma_eq_zero_iff hw (hμ x) u).mp (h x) y ((G.mem_neighborFinset x y).mpr hxy)).symm
    obtain ⟨x₀⟩ := hG.nonempty
    exact ⟨u x₀, funext fun x ↦ (eq_of_reachable_of_adj_eq hadj (hG x₀ x)).symm⟩
  · rintro ⟨c, rfl⟩ x; exact gamma_const G w μ c x

/-- On a finite connected graph with positive symmetric edge weights and positive vertex measure,
the harmonic functions `Δ u = 0` are precisely the constant functions. -/
theorem weightedLaplacian_eq_zero_iff_const {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    (∀ x, G.weightedLaplacian w μ u x = 0) ↔ ∃ c : ℝ, u = fun _ ↦ c := by
  cases nonempty_fintype V
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hint : muIntegral μ (G.gamma w μ u) = 0 := by
      rw [muIntegral_gamma_eq_neg_mul_weightedLaplacian G hw.symm hμ u]
      have hzero : (fun x ↦ u x * G.weightedLaplacian w μ u x) = 0 := by ext x; simp [h x]
      rw [hzero, muIntegral_zero, neg_zero]
    have hnn : ∀ x ∈ (Finset.univ : Finset V), 0 ≤ μ x * G.gamma w μ u x := fun x _ ↦
      mul_nonneg (hμ x).le (G.gamma_nonneg hw (hμ x) u)
    rw [muIntegral_def, Finset.sum_eq_zero_iff_of_nonneg hnn] at hint
    exact (gamma_eq_zero_iff_const hG hw hμ u).mp fun x ↦
      (mul_eq_zero.mp (hint x (Finset.mem_univ x))).resolve_left (hμ x).ne'
  · rintro ⟨c, rfl⟩ x; exact weightedLaplacian_const G w μ c x

/-! ### Smoothness, Fréchet Derivatives, and Positive Shifted Determinant -/

section SmoothCalculus

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

/-- Continuous linear operator `-Δ : (V → ℝ) →L[ℝ] (V → ℝ)` on a finite weighted graph. -/
noncomputable def negWeightedLaplacianCLM (w : V → V → ℝ) (μ : V → ℝ) :
    (V → ℝ) →L[ℝ] (V → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u x ↦ -G.weightedLaplacian w μ u x
      map_add' := fun u v ↦ funext fun x ↦ by
        rw [weightedLaplacian_add G]; simp only [Pi.add_apply]; ring
      map_smul' := fun c u ↦ funext fun x ↦ by
        rw [weightedLaplacian_smul G]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        ring }

lemma negWeightedLaplacianCLM_def (w : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) :
    negWeightedLaplacianCLM G w μ u = fun x ↦ -G.weightedLaplacian w μ u x := rfl

@[simp, grind =]
lemma negWeightedLaplacianCLM_apply (w : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) (x : V) :
    negWeightedLaplacianCLM G w μ u x = -G.weightedLaplacian w μ u x := rfl

private abbrev evalCLM (x : V) : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj x

/-- Fréchet derivative operator of `tzitzeicaMap` at `u : V → ℝ`. -/
noncomputable def tzitzeicaFDerivCLM (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ u : V → ℝ) :
    (V → ℝ) →L[ℝ] (V → ℝ) :=
  negWeightedLaplacianCLM G w μ +
    ContinuousLinearMap.pi fun x ↦
      (A * h₁ x * Real.exp (A * u x) - B * h₂ x * Real.exp (-B * u x)) •
        ContinuousLinearMap.proj x

lemma tzitzeicaFDerivCLM_def (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ u : V → ℝ) :
    tzitzeicaFDerivCLM G w μ A B h₁ h₂ u =
      negWeightedLaplacianCLM G w μ +
        ContinuousLinearMap.pi fun x ↦
          (A * h₁ x * Real.exp (A * u x) - B * h₂ x * Real.exp (-B * u x)) •
            ContinuousLinearMap.proj x := rfl

@[simp, grind =]
lemma tzitzeicaFDerivCLM_apply (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ u v : V → ℝ)
    (x : V) :
    tzitzeicaFDerivCLM G w μ A B h₁ h₂ u v x =
      -G.weightedLaplacian w μ v x +
        (A * h₁ x * Real.exp (A * u x) - B * h₂ x * Real.exp (-B * u x)) * v x := by
  simp [tzitzeicaFDerivCLM_def]

/-- `tzitzeicaMap` is $C^\infty$ smooth on `V → ℝ`. -/
theorem contDiff_tzitzeicaMap (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    ContDiff ℝ ⊤ (tzitzeicaMap G w μ A B h₁ h₂) := by
  refine contDiff_pi.mpr fun x ↦ ?_
  have hlin : ContDiff ℝ ⊤ (fun u : V → ℝ ↦ -G.weightedLaplacian w μ u x) :=
    ((evalCLM x).comp (negWeightedLaplacianCLM G w μ)).contDiff
  have hproj : ContDiff ℝ ⊤ (fun u : V → ℝ ↦ u x) := (evalCLM x).contDiff
  exact (hlin.add (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hproj)))).add
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hproj)))

/-- Explicit Fréchet derivative of `tzitzeicaMap` at any `u : V → ℝ`. -/
theorem hasFDerivAt_tzitzeicaMap (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ u : V → ℝ) :
    HasFDerivAt (tzitzeicaMap G w μ A B h₁ h₂) (tzitzeicaFDerivCLM G w μ A B h₁ h₂ u) u := by
  have hnl : HasFDerivAt
      (fun v : V → ℝ ↦ fun x ↦ h₁ x * Real.exp (A * v x) + h₂ x * Real.exp (-B * v x))
      (ContinuousLinearMap.pi fun x ↦
        (A * h₁ x * Real.exp (A * u x) - B * h₂ x * Real.exp (-B * u x)) • evalCLM x) u := by
    refine hasFDerivAt_pi.mpr fun x ↦ ?_
    have hp : HasFDerivAt (fun v : V → ℝ ↦ v x) (evalCLM x) u := (evalCLM x).hasFDerivAt
    have ha : HasFDerivAt (fun v : V → ℝ ↦ A * v x) (A • evalCLM x) u := by
      simpa using hp.const_mul A
    have hb : HasFDerivAt (fun v : V → ℝ ↦ -B * v x) ((-B) • evalCLM x) u := by
      simpa using hp.const_mul (-B)
    convert (ha.exp.const_mul (h₁ x)).add (hb.exp.const_mul (h₂ x)) using 1
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  have hfun : tzitzeicaMap G w μ A B h₁ h₂ = ⇑(negWeightedLaplacianCLM G w μ) +
      fun v x ↦ h₁ x * Real.exp (A * v x) + h₂ x * Real.exp (-B * v x) := by
    ext v x; simp [tzitzeicaMap_apply, add_assoc]
  rw [hfun, tzitzeicaFDerivCLM_def]
  exact (negWeightedLaplacianCLM G w μ).hasFDerivAt.add hnl

/-- Explicit Fréchet derivative of `tzitzeicaMap` at `0` for constant coefficients
`h₁ = ε` and `h₂ = -ε`: `D 𝓕_{ε, -ε}(0) = -Δ + ε (A + B) I`. -/
theorem hasFDerivAt_tzitzeicaMap_zero_const (w : V → V → ℝ) (μ : V → ℝ) (A B ε : ℝ) :
    HasFDerivAt (tzitzeicaMap G w μ A B (fun _ ↦ ε) (fun _ ↦ -ε))
      (negWeightedLaplacianCLM G w μ + (ε * (A + B)) • ContinuousLinearMap.id ℝ (V → ℝ)) 0 := by
  convert hasFDerivAt_tzitzeicaMap G w μ A B (fun _ ↦ ε) (fun _ ↦ -ε) 0 using 1
  ext v x
  simp only [add_apply, negWeightedLaplacianCLM_apply, smul_apply, ContinuousLinearMap.id_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, tzitzeicaFDerivCLM_apply, Pi.zero_apply, mul_zero,
    Real.exp_zero, mul_one]
  ring

/-- Joint $C^\infty$ smoothness of `genTzitzeicaDeform` in `(t, u) : ℝ × (V → ℝ)`. -/
theorem contDiff_uncurry_genTzitzeicaDeform (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ)
    (h₁ h₂ : V → ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (genTzitzeicaDeform G w μ A B h₁ h₂)) := by
  refine contDiff_pi.mpr fun x ↦ ?_
  have ht : ContDiff ℝ ⊤ (fun p : ℝ × (V → ℝ) ↦ p.1) := contDiff_fst
  have hu : ContDiff ℝ ⊤ (fun p : ℝ × (V → ℝ) ↦ p.2) := contDiff_snd
  have hlin : ContDiff ℝ ⊤ (fun p : ℝ × (V → ℝ) ↦ -G.weightedLaplacian w μ p.2 x) :=
    (((evalCLM x).comp (negWeightedLaplacianCLM G w μ)).contDiff).comp hu
  have hux : ContDiff ℝ ⊤ (fun p : ℝ × (V → ℝ) ↦ p.2 x) := (evalCLM x).contDiff.comp hu
  have hexpA := Real.contDiff_exp.comp ((contDiff_const (c := A)).mul hux)
  have hexpB := Real.contDiff_exp.comp ((contDiff_const (c := -B)).mul hux)
  exact (hlin.add ((contDiff_const.mul hexpA).mul (hexpA.sub ht))).add
    ((contDiff_const.mul hexpB).mul (hexpB.sub ht))

/-- `genTzitzeicaMap` is $C^\infty$ smooth on `V → ℝ`. -/
theorem contDiff_genTzitzeicaMap (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    ContDiff ℝ ⊤ (genTzitzeicaMap G w μ A B h₁ h₂) := by
  rw [← genTzitzeicaDeform_one G w μ A B h₁ h₂]
  exact (contDiff_uncurry_genTzitzeicaDeform G w μ A B h₁ h₂).comp
    (contDiff_const.prodMk contDiff_id)

/-- Fréchet derivative of the discrete Dirichlet energy `(1 / 2) * ∫_V Γ(u) dμ` under symmetric
edge weights and positive vertex measure. -/
theorem hasFDerivAt_half_muIntegral_gamma {w : V → V → ℝ} {μ : V → ℝ}
    (hw : ∀ x y, w x y = w y x) (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    HasFDerivAt (fun v : V → ℝ ↦ (1 / 2) * muIntegral μ (G.gamma w μ v))
      (∑ x : V, (μ x * -G.weightedLaplacian w μ u x) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) x) u := by
  have hquad : (fun v : V → ℝ ↦ (1 / 2) * muIntegral μ (G.gamma w μ v)) =
      fun v : V → ℝ ↦ (1 / 2) * ∑ x : V, μ x * (v x * negWeightedLaplacianCLM G w μ v x) := by
    ext v
    rw [muIntegral_gamma_eq_neg_mul_weightedLaplacian G hw hμ v, muIntegral_def,
      ← Finset.sum_neg_distrib]
    exact congrArg ((1 / 2) * ·) (Finset.sum_congr rfl fun _ _ ↦ by
      simp only [negWeightedLaplacianCLM_apply]; ring)
  rw [hquad]
  have hsum : HasFDerivAt
      (fun v : V → ℝ ↦ ∑ x : V, μ x * (v x * negWeightedLaplacianCLM G w μ v x))
      (∑ x : V, (μ x • (u x • ((evalCLM x).comp (negWeightedLaplacianCLM G w μ)) +
        negWeightedLaplacianCLM G w μ u x • evalCLM x))) u :=
    HasFDerivAt.fun_sum fun x _ ↦
      ((evalCLM x).hasFDerivAt.mul
        ((evalCLM x).comp (negWeightedLaplacianCLM G w μ)).hasFDerivAt).const_mul (μ x)
  convert hsum.const_mul (1 / 2 : ℝ) using 1
  ext φ
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, negWeightedLaplacianCLM_apply, smul_eq_mul]
  have hsymm : (∑ x : V, μ x * (u x * -G.weightedLaplacian w μ φ x)) =
      ∑ x : V, μ x * (φ x * -G.weightedLaplacian w μ u x) := by
    have h1 := muIntegral_gammaBilin_eq_neg_mul_weightedLaplacian G hw hμ φ u
    have h2 := muIntegral_gammaBilin_eq_neg_mul_weightedLaplacian G hw hμ u φ
    have hcomm : G.gammaBilin w μ φ u = G.gammaBilin w μ u φ := funext (gammaBilin_comm G w μ φ u)
    have hsum_eq : muIntegral μ (fun x ↦ u x * G.weightedLaplacian w μ φ x) =
        muIntegral μ (fun x ↦ φ x * G.weightedLaplacian w μ u x) := by
      linarith [congrArg (muIntegral μ) hcomm]
    have hl : (∑ x : V, μ x * (u x * -G.weightedLaplacian w μ φ x)) =
        -muIntegral μ (fun x ↦ u x * G.weightedLaplacian w μ φ x) := by
      rw [muIntegral_def, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hr : (∑ x : V, μ x * (φ x * -G.weightedLaplacian w μ u x)) =
        -muIntegral μ (fun x ↦ φ x * G.weightedLaplacian w μ u x) := by
      rw [muIntegral_def, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hl, hr, hsum_eq]
  have hsplit :
      (∑ x : V, μ x * (u x * -G.weightedLaplacian w μ φ x + -G.weightedLaplacian w μ u x * φ x)) =
        (∑ x : V, μ x * (u x * -G.weightedLaplacian w μ φ x)) +
          ∑ x : V, μ x * (-G.weightedLaplacian w μ u x * φ x) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hsymm, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end SmoothCalculus

section FiniteContinuity

variable {V : Type*} [Finite V] (G : SimpleGraph V) [G.LocallyFinite]

/-- `tzitzeicaMap` is continuous on `V → ℝ`. -/
theorem continuous_tzitzeicaMap (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    Continuous (tzitzeicaMap G w μ A B h₁ h₂) := by
  cases nonempty_fintype V; exact (contDiff_tzitzeicaMap G w μ A B h₁ h₂).continuous

/-- Joint continuity of `genTzitzeicaDeform` in `(t, u) : ℝ × (V → ℝ)`. -/
theorem continuous_uncurry_genTzitzeicaDeform (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ)
    (h₁ h₂ : V → ℝ) :
    Continuous (Function.uncurry (genTzitzeicaDeform G w μ A B h₁ h₂)) := by
  cases nonempty_fintype V; exact (contDiff_uncurry_genTzitzeicaDeform G w μ A B h₁ h₂).continuous

/-- `genTzitzeicaMap` is continuous on `V → ℝ`. -/
theorem continuous_genTzitzeicaMap (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    Continuous (genTzitzeicaMap G w μ A B h₁ h₂) := by
  cases nonempty_fintype V; exact (contDiff_genTzitzeicaMap G w μ A B h₁ h₂).continuous

end FiniteContinuity

/-- For positive symmetric edge weights, strictly positive vertex measure, and `c > 0`, the shifted
operator `-Δ + c I` on `V → ℝ` has strictly positive determinant. -/
theorem det_negWeightedLaplacianCLM_add_smul_id_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {c : ℝ} (hc : 0 < c) :
    0 < (negWeightedLaplacianCLM G w μ + c • ContinuousLinearMap.id ℝ (V → ℝ)).det := by
  let L : ℝ → (V → ℝ) →L[ℝ] (V → ℝ) := fun s ↦
    s • negWeightedLaplacianCLM G w μ + c • ContinuousLinearMap.id ℝ (V → ℝ)
  have hcont : Continuous fun s : ℝ ↦ (L s).det :=
    ContinuousLinearMap.continuous_det.comp
      ((continuous_id.smul continuous_const).add continuous_const)
  have h0 : 0 < (L 0).det := by
    have hL0 : L 0 = c • ContinuousLinearMap.id ℝ (V → ℝ) := by ext v x; simp [L]
    rw [hL0]
    change 0 < LinearMap.det (c • (LinearMap.id : (V → ℝ) →ₗ[ℝ] (V → ℝ)))
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]; exact pow_pos hc _
  have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, (L s).det ≠ 0 := by
    intro s hs hdet
    obtain ⟨v, hv_mem, hv_not_bot⟩ :=
      IsConcreteLE.exists_of_lt (LinearMap.bot_lt_ker_of_det_eq_zero hdet)
    have hv_ne : v ≠ 0 := by simpa using hv_not_bot
    rw [LinearMap.mem_ker] at hv_mem
    have hex : ∃ x₀ : V, 0 < v x₀ ^ 2 := by
      have hv_fun : ∃ x₀ : V, v x₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      obtain ⟨x₀, hx₀⟩ := hv_fun; exact ⟨x₀, sq_pos_of_ne_zero hx₀⟩
    have hvsq_pos : 0 < muIntegral μ (fun x ↦ v x ^ 2) :=
      muIntegral_pos_of_nonneg_of_exists_pos hμ (fun x ↦ sq_nonneg (v x)) hex
    have hgam_nn : 0 ≤ muIntegral μ (G.gamma w μ v) :=
      muIntegral_nonneg (fun x ↦ (hμ x).le) (fun x ↦ G.gamma_nonneg hw (hμ x) v)
    have hquad_zero : muIntegral μ (fun x ↦ v x * L s v x) = 0 := by
      have hLv : (L s) v = 0 := hv_mem; simp [hLv]
    have hquad_eq : muIntegral μ (fun x ↦ v x * L s v x) =
        s * muIntegral μ (G.gamma w μ v) + c * muIntegral μ (fun x ↦ v x ^ 2) := by
      have hfun : (fun x ↦ v x * L s v x) =
          s • (fun x ↦ -(v x * G.weightedLaplacian w μ v x)) + c • fun x ↦ v x ^ 2 := by
        ext x
        simp only [L, add_apply, smul_apply, negWeightedLaplacianCLM_apply,
          ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, muIntegral_add, muIntegral_smul, muIntegral_smul]
      have hneg : muIntegral μ (fun x ↦ -(v x * G.weightedLaplacian w μ v x)) =
          muIntegral μ (G.gamma w μ v) := by
        rw [muIntegral_gamma_eq_neg_mul_weightedLaplacian G hw.symm hμ v]
        exact muIntegral_neg μ _
      rw [hneg]
    linarith [mul_nonneg hs.1 hgam_nn, mul_pos hc hvsq_pos]
  have hL1 : L 1 = negWeightedLaplacianCLM G w μ + c • ContinuousLinearMap.id ℝ (V → ℝ) := by
    ext v x; simp [L]
  rw [← hL1]
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · exact hne 1 ⟨by norm_num, le_rfl⟩ heq
  · obtain ⟨s, hs, hs0⟩ :=
      intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn ⟨hlt.le, h0.le⟩
    exact hne s hs hs0

/-! ### Elliptic Oscillation Estimate on Connected Finite Graphs -/

/-- Elliptic $L^\infty$ oscillation estimate on a finite connected weighted graph: there exists a
constant `C > 0` such that `max_V u - min_V u ≤ C * ‖Δ u‖` for every `u : V → ℝ`. -/
theorem exists_oscillation_le_norm_weightedLaplacian
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) :
    ∃ C > 0, ∀ u : V → ℝ,
      have := hG.nonempty
      vertexSup u - vertexInf u ≤ C * ‖G.weightedLaplacian w μ u‖ := by
  have hV : Nonempty V := hG.nonempty
  by_cases hsub : Subsingleton V
  · refine ⟨1, one_pos, fun u ↦ ?_⟩
    dsimp only
    obtain ⟨x₁, hx₁⟩ := exists_eq_vertexSup u
    obtain ⟨x₂, hx₂⟩ := exists_eq_vertexInf u
    rw [← hx₁, ← hx₂, Subsingleton.elim x₁ x₂, sub_self, one_mul]
    exact norm_nonneg _
  · rw [not_subsingleton_iff_nontrivial] at hsub
    let S : Set (V → ℝ) := Metric.sphere 0 1 ∩ {v | muAverage μ v = 0}
    have havg_cont : Continuous (muAverage μ) := by
      have heq : muIntegral μ =
          ⇑(∑ x : V, μ x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) x) := by
        ext v; simp [muIntegral_def]
      exact continuous_const.mul (heq ▸ ContinuousLinearMap.continuous _)
    have hS_compact : IsCompact S :=
      (isCompact_sphere (0 : V → ℝ) 1).inter_right (isClosed_eq havg_cont continuous_const)
    have hS_nonempty : S.Nonempty := by
      obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne V
      classical
      let f : V → ℝ := fun x ↦ if x = x₁ then 1 else 0
      let v₀ : V → ℝ := fun x ↦ f x - muAverage μ f
      have hv₀_ne : v₀ ≠ 0 := fun hz ↦ by
        have h1 : f x₁ - muAverage μ f = 0 := congrFun hz x₁
        have h2 : f x₂ - muAverage μ f = 0 := congrFun hz x₂
        have hf1 : f x₁ = 1 := by simp [f]
        have hf2 : f x₂ = 0 := by simp [f, hne.symm]
        linarith
      have hnorm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
      refine ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ hnorm.ne'], ?_⟩
      simp only [Set.mem_ofPred_eq, muAverage_def, muIntegral_smul]
      have hzero : muIntegral μ v₀ = 0 := muIntegral_sub_muAverage_eq_zero hμ f
      rw [hzero]; ring
    let φ : (V → ℝ) → ℝ := fun v ↦ ‖G.weightedLaplacian w μ v‖
    have hφ_cont : Continuous φ := by
      have heq : φ = fun v ↦ ‖negWeightedLaplacianCLM G w μ v‖ := funext fun v ↦ (norm_neg _).symm
      exact heq ▸ continuous_norm.comp (negWeightedLaplacianCLM G w μ).continuous
    obtain ⟨v_min, hv_min_mem, hv_min⟩ := hS_compact.exists_isMinOn hS_nonempty hφ_cont.continuousOn
    have hm_pos : 0 < φ v_min := by
      refine lt_of_le_of_ne (norm_nonneg _) fun hzero ↦ ?_
      obtain ⟨c, hc⟩ := (weightedLaplacian_eq_zero_iff_const hG hw hμ v_min).mp
        (congrFun (norm_eq_zero.mp hzero.symm))
      have havg_zero : muAverage μ v_min = 0 := hv_min_mem.2
      rw [hc, muAverage_const hμ c] at havg_zero
      have hv_zero : v_min = 0 := by rw [hc, havg_zero]; rfl
      have hnorm_one : ‖v_min‖ = 1 := by simpa [Metric.mem_sphere] using hv_min_mem.1
      rw [hv_zero, norm_zero] at hnorm_one; norm_num at hnorm_one
    refine ⟨2 / φ v_min, div_pos two_pos hm_pos, fun u ↦ ?_⟩
    dsimp only
    let v : V → ℝ := fun x ↦ u x - muAverage μ u
    have hu_eq : u = fun x ↦ v x + muAverage μ u := funext fun x ↦ by dsimp [v]; ring
    have hosc : vertexSup u - vertexInf u ≤ 2 * ‖v‖ := by
      rw [hu_eq, vertexSup_add_const, vertexInf_add_const]
      have hsup : vertexSup v ≤ ‖v‖ := norm_eq_max_vertexSup_neg_vertexInf v ▸ le_max_left _ _
      have hinf : -vertexInf v ≤ ‖v‖ := norm_eq_max_vertexSup_neg_vertexInf v ▸ le_max_right _ _
      linarith
    have hlap_eq : G.weightedLaplacian w μ v = G.weightedLaplacian w μ u :=
      funext (weightedLaplacian_sub_const G w μ u (muAverage μ u))
    by_cases hv0 : v = 0
    · have hv_norm : ‖v‖ = 0 := by simp [hv0]
      linarith [mul_nonneg (div_pos two_pos hm_pos).le (norm_nonneg (G.weightedLaplacian w μ u))]
    · have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hmem : ‖v‖⁻¹ • v ∈ S := ⟨by simp [norm_smul, inv_mul_cancel₀ hv_norm_pos.ne'], by
        simp only [Set.mem_ofPred_eq, muAverage_def, muIntegral_smul]
        rw [muIntegral_sub_muAverage_eq_zero hμ u]; ring⟩
      have hmin_le : φ v_min ≤ ‖v‖⁻¹ * ‖G.weightedLaplacian w μ u‖ := by
        have h := isMinOn_iff.mp hv_min _ hmem
        have hsmul : G.weightedLaplacian w μ (‖v‖⁻¹ • v) = ‖v‖⁻¹ • G.weightedLaplacian w μ v :=
          funext (weightedLaplacian_smul G w μ ‖v‖⁻¹ v)
        dsimp [φ] at h
        rwa [hsmul, hlap_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_norm_pos)] at h
      have hbound : ‖v‖ * φ v_min ≤ ‖G.weightedLaplacian w μ u‖ := by
        have hmul := mul_le_mul_of_nonneg_left hmin_le hv_norm_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hv_norm_pos.ne', one_mul] at hmul
      calc
        vertexSup u - vertexInf u ≤ 2 * ‖v‖ := hosc
        _ = (2 / φ v_min) * (‖v‖ * φ v_min) := by field_simp [hm_pos.ne']
        _ ≤ (2 / φ v_min) * ‖G.weightedLaplacian w μ u‖ :=
          mul_le_mul_of_nonneg_left hbound (div_pos two_pos hm_pos).le

end Papers.arxiv_2505_19704
