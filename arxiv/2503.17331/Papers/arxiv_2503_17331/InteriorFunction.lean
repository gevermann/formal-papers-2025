module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Tellez, Enrique Torres-Giese, "A
   Topological Data Analysis Framework for Quantifying Necrosis in Glioblastomas",
   arXiv:2503.17331, https://arxiv.org/abs/2503.17331. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.NegDistSublevel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Section 2 of arXiv:2503.17331: The Interior Function Transform and Interior Function

This module formalizes Section 2 (*The interior function*, Definitions 2.1, 2.3–2.5,
Propositions 2.2, 2.6, and Example 2.7) of Francisco Téllez and Enrique Torres-Giese,
*A Topological Data Analysis Framework for Quantifying Necrosis in Glioblastomas*
(`arXiv:2503.17331v1`), using the genuine continuous degree-$(n - 1)$ negative-distance
sublevel-set persistent singular homology pipeline from
`PaperLib.AlgebraicTopology.PersistentHomology.NegDistSublevel`:

- **Definition 2.1**: the negative-distance filtration function $h_v(x) = -\mathrm{dist}(v, x)$
  (`negDistFun`), its degree-$(n - 1)$ sublevel-set persistent homology module
  (`interiorSublevelHomology`), the Interior Function Transform into extended persistence diagrams
  (`interiorFunctionTransform`) and finite persistence diagrams (`interiorFunctionFiniteTransform`),
  exact barcode realization (`hasExtendedBarcode_interiorFunctionTransform`), and the explicit
  singleton/empty finite diagram formula (`interiorFunctionFiniteTransform_val_eq`).
- **Proposition 2.2**: $1$-Lipschitz stability and continuity of both the extended and finite
  Interior Function Transforms (`lipschitzWith_interiorFunctionTransform`,
  `continuous_interiorFunctionTransform`, `lipschitzWith_interiorFunctionFiniteTransform`,
  `continuous_interiorFunctionFiniteTransform`).
- **Definitions 2.3 and 2.4**: persistence landscapes, $L^p$/$L^\infty$ norms, and landscape
  distances on persistence diagrams (`diagramPersistenceLandscape`, `diagramLandscapeLpNorm`,
  `diagramLandscapeSupNorm`, `diagramLandscapeLpDist`, `diagramLandscapeSupDist`), together with
  Bubenik's Theorem 13 (`diagramLandscapeSupDist_le_bottleneckDist`) and Proposition 5
  (`two_mul_diagramLandscapeSupNorm_eq_longest_bar`).
- **Definition 2.5 and Proposition 2.6**: the Interior Function
  $I(x) = 2\|\lambda^x\|_\infty$ (`interiorFunction`), its longest-bar identity
  (`interiorFunction_eq_longest_bar`), its exact geometric identification
  $I(x) = \mathrm{dist}(x, M^c)$ (`interiorFunction_eq_infDist_compl`), its $2$-Lipschitz
  stability via Bubenik Theorem 13 and bottleneck stability (`lipschitzWith_interiorFunction`,
  `continuous_interiorFunction`), and the sharp $1$-Lipschitz bound
  (`lipschitzWith_one_interiorFunction`).
- **Example 2.7 and global integrability**: nonnegativity, exact support characterization
  ($I(x) > 0 \iff x \in \mathrm{int}(M)$), monotonicity under subcomplex inclusion, compact
  support, global Lebesgue integrability on $\mathbb{R}^n$ and on `unitCube n`, and positivity of
  the integral iff $\mathrm{int}(M)$ is nonempty.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_17331

open AlgebraicTopology PaperLib.AlgebraicTopology CategoryTheory MeasureTheory

/-! ### Definition 2.1: Negative-Distance Filtration and Interior Function Transform -/

section Definition2_1

/-- The negative-distance filtration function $h_v : M \to \mathbb{R}$,
$h_v(x) = -\mathrm{dist}(v, x)$, on the underlying space of a geometric simplicial complex
$M \subseteq \mathbb{R}^n$. -/
noncomputable def negDistFun {n : ℕ}
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : M.space → ℝ :=
  fun x ↦ -dist v x.1

/-- Definitional unfolding of `negDistFun`. -/
lemma negDistFun_def {n : ℕ}
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    negDistFun M v = fun x ↦ -dist v x.1 := by rfl

/-- Pointwise evaluation of `negDistFun`. -/
@[simp]
lemma negDistFun_apply {n : ℕ}
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) (x : M.space) :
    negDistFun M v x = -dist v x.1 := by rfl

/-- Reverse triangle inequality bound $|h_{v_1}(x) - h_{v_2}(x)| \le \mathrm{dist}(v_1, v_2)$
for all $x \in M$. -/
theorem abs_negDistFun_sub_le {n : ℕ}
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) (x : M.space) :
    |negDistFun M v₁ x - negDistFun M v₂ x| ≤ dist v₁ v₂ := by
  rw [negDistFun_apply, negDistFun_apply, neg_sub_neg, dist_comm v₁ v₂]
  exact abs_dist_sub_le v₂ v₁ x.1

/-- The degree-$(n - 1)$ sublevel-set persistent singular homology module of the negative-distance
filtration $h_v(x) = -\mathrm{dist}(v, x)$ on $M \subseteq \mathbb{R}^n$ with $\mathbb{Q}$
coefficients. -/
noncomputable def interiorSublevelHomology {n : ℕ}
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : ℝ ⥤ ModuleCat.{0} ℚ :=
  AlgebraicTopology.negDistSublevelHomology ℚ M.space v (n - 1)

/-- Definitional unfolding of `interiorSublevelHomology`. -/
lemma interiorSublevelHomology_def {n : ℕ}
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    interiorSublevelHomology M v =
      AlgebraicTopology.negDistSublevelHomology ℚ M.space v (n - 1) := by rfl

/-- The Interior Function Transform $\mathrm{IFT} : \mathbb{R}^n \to \mathcal{D}_{\mathrm{ext}}$
sending $v \in \mathbb{R}^n$ to the exact degree-$(n - 1)$ extended persistence diagram of
$h_v : M \to \mathbb{R}$, equipped with the extended bottleneck metric. -/
noncomputable def interiorFunctionTransform {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (v : EuclideanSpace ℝ (Fin n)) :
    AlgebraicTopology.ExtendedBottleneckDiagram :=
  ⟨negDistSublevelDiagram hn (isCompact_simplicialComplex_space M hM)
    (isSemialgebraic_preimage_toLp_simplicialComplex_space M hM) v⟩

/-- Definitional unfolding of `interiorFunctionTransform`. -/
lemma interiorFunctionTransform_def {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (v : EuclideanSpace ℝ (Fin n)) :
    interiorFunctionTransform hn M hM v =
      ⟨negDistSublevelDiagram hn (isCompact_simplicialComplex_space M hM)
        (isSemialgebraic_preimage_toLp_simplicialComplex_space M hM) v⟩ := by rfl

/-- Underlying extended persistence diagram of `interiorFunctionTransform`. -/
@[simp]
lemma interiorFunctionTransform_val {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (v : EuclideanSpace ℝ (Fin n)) :
    (interiorFunctionTransform hn M hM v).val =
      negDistSublevelDiagram hn (isCompact_simplicialComplex_space M hM)
        (isSemialgebraic_preimage_toLp_simplicialComplex_space M hM) v := by rfl

/-- The finite-bar Interior Function Transform $\mathbb{R}^n \to \mathcal{D}$ extracting the finite
degree-$(n - 1)$ persistence diagram of $h_v : M \to \mathbb{R}$, equipped with the bottleneck
metric. -/
noncomputable def interiorFunctionFiniteTransform {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (v : EuclideanSpace ℝ (Fin n)) :
    AlgebraicTopology.BottleneckDiagram :=
  ⟨(interiorFunctionTransform hn M hM v).val.toPersistenceDiagram⟩

/-- Definitional unfolding of `interiorFunctionFiniteTransform`. -/
lemma interiorFunctionFiniteTransform_def {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (v : EuclideanSpace ℝ (Fin n)) :
    interiorFunctionFiniteTransform hn M hM v =
      ⟨(interiorFunctionTransform hn M hM v).val.toPersistenceDiagram⟩ := by rfl

/-- Underlying finite persistence diagram of `interiorFunctionFiniteTransform`. -/
@[simp]
lemma interiorFunctionFiniteTransform_val {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (v : EuclideanSpace ℝ (Fin n)) :
    (interiorFunctionFiniteTransform hn M hM v).val =
      (interiorFunctionTransform hn M hM v).val.toPersistenceDiagram := by rfl

/-- The extended diagram `interiorFunctionTransform hn M hM v` is the exact extended persistence
barcode of `interiorSublevelHomology M v`. -/
theorem hasExtendedBarcode_interiorFunctionTransform {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (v : EuclideanSpace ℝ (Fin n)) :
    AlgebraicTopology.HasExtendedBarcode (interiorSublevelHomology M v)
      (interiorFunctionTransform hn M hM v).val := by
  rw [interiorSublevelHomology_def, interiorFunctionTransform_val]
  exact hasExtendedBarcode_negDistSublevelDiagram hn (isCompact_simplicialComplex_space M hM)
    (isSemialgebraic_preimage_toLp_simplicialComplex_space M hM) v

/-- Explicit characterization of the finite degree-$(n - 1)$ persistence diagram of $h_v$:
it is the singleton $\{(-d(v, M^c), 0)\}$ when $d(v, M^c) > 0$, and empty otherwise. -/
theorem interiorFunctionFiniteTransform_val_eq {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (v : EuclideanSpace ℝ (Fin n)) :
    (interiorFunctionFiniteTransform hn M hM v).val =
      if h : 0 < Metric.infDist v M.spaceᶜ then
        PersistenceDiagram.singleton (-Metric.infDist v M.spaceᶜ, 0) (by linarith)
      else ∅ := by
  rw [interiorFunctionFiniteTransform_val, interiorFunctionTransform_val]
  exact toPersistenceDiagram_negDistSublevelDiagram hn (isCompact_simplicialComplex_space M hM)
    (isSemialgebraic_preimage_toLp_simplicialComplex_space M hM) v

end Definition2_1

/-! ### Proposition 2.2: Stability and Continuity of the Interior Function Transform -/

section Proposition2_2

/-- Extended bottleneck stability of the Interior Function Transform:
$d_B(\mathrm{IFT}(v_1), \mathrm{IFT}(v_2)) \le \mathrm{dist}(v_1, v_2)$. -/
theorem edist_interiorFunctionTransform_le {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    edist (interiorFunctionTransform hn M hM v₁)
        (interiorFunctionTransform hn M hM v₂) ≤
      edist v₁ v₂ := by
  rw [ExtendedBottleneckDiagram.edist_eq, interiorFunctionTransform_val,
    interiorFunctionTransform_val, edist_dist]
  exact extendedDiagramBottleneckDist_negDistSublevelDiagram_le hn
    (isCompact_simplicialComplex_space M hM)
    (isSemialgebraic_preimage_toLp_simplicialComplex_space M hM) v₁ v₂

/-- The Interior Function Transform is $1$-Lipschitz with respect to the extended bottleneck
metric. -/
theorem lipschitzWith_interiorFunctionTransform {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    LipschitzWith 1 (interiorFunctionTransform hn M hM) := by
  intro v₁ v₂
  simpa only [ENNReal.coe_one, one_mul] using
    edist_interiorFunctionTransform_le hn M hM v₁ v₂

/-- The Interior Function Transform associated to a finite simplicial complex $M \subseteq
\mathbb{R}^n$ is continuous. -/
theorem continuous_interiorFunctionTransform {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    Continuous (interiorFunctionTransform hn M hM) :=
  (lipschitzWith_interiorFunctionTransform hn M hM).continuous

/-- Finite bottleneck stability of the finite-bar Interior Function Transform:
$d_B(\mathcal{D}_{n-1}^{\mathrm{fin}}(h_{v_1}), \mathcal{D}_{n-1}^{\mathrm{fin}}(h_{v_2}))
\le \mathrm{dist}(v_1, v_2)$. -/
theorem dist_interiorFunctionFiniteTransform_le {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    dist (interiorFunctionFiniteTransform hn M hM v₁)
        (interiorFunctionFiniteTransform hn M hM v₂) ≤
      dist v₁ v₂ := by
  rw [BottleneckDiagram.dist_eq, interiorFunctionFiniteTransform_val,
    interiorFunctionFiniteTransform_val, interiorFunctionTransform_val,
    interiorFunctionTransform_val]
  exact bottleneckDist_toPersistenceDiagram_negDistSublevelDiagram_le hn
    (isCompact_simplicialComplex_space M hM)
    (isSemialgebraic_preimage_toLp_simplicialComplex_space M hM) v₁ v₂

/-- The finite-bar Interior Function Transform is $1$-Lipschitz with respect to the bottleneck
metric. -/
theorem lipschitzWith_interiorFunctionFiniteTransform {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    LipschitzWith 1 (interiorFunctionFiniteTransform hn M hM) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v₁ v₂
  simpa only [NNReal.coe_one, one_mul] using
    dist_interiorFunctionFiniteTransform_le hn M hM v₁ v₂

/-- The finite-bar Interior Function Transform associated to a finite simplicial complex
$M \subseteq \mathbb{R}^n$ is continuous. -/
theorem continuous_interiorFunctionFiniteTransform {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    Continuous (interiorFunctionFiniteTransform hn M hM) :=
  (lipschitzWith_interiorFunctionFiniteTransform hn M hM).continuous

end Proposition2_2

/-! ### Definitions 2.3 and 2.4: Persistence Landscapes, Norms, and Distances -/

section PersistenceLandscapes

/-- Persistence landscape $\lambda$ associated to a finite persistence diagram $D$. -/
noncomputable abbrev diagramPersistenceLandscape (D : PersistenceDiagram) :
    PersistenceLandscapeSpace :=
  D.landscape

/-- The $p$-norm $\|\lambda\|_p$ of the persistence landscape associated to $D$. -/
noncomputable abbrev diagramLandscapeLpNorm (p : ℝ) (D : PersistenceDiagram) : ℝ :=
  D.landscape.lpNorm p

/-- The $\infty$-norm $\|\lambda\|_\infty$ of the persistence landscape associated to $D$. -/
noncomputable abbrev diagramLandscapeSupNorm (D : PersistenceDiagram) : ℝ :=
  D.landscape.supNorm

/-- The $p$-landscape distance $\Lambda_p(D_1, D_2) = \|\lambda_1 - \lambda_2\|_p$ between
persistence diagrams $D_1$ and $D_2$. -/
noncomputable abbrev diagramLandscapeLpDist (p : ℝ) (D₁ D₂ : PersistenceDiagram) : ℝ :=
  (D₁.landscape - D₂.landscape).lpNorm p

/-- The $\infty$-landscape distance $\Lambda_\infty(D_1, D_2) = \|\lambda_1 - \lambda_2\|_\infty$
between persistence diagrams $D_1$ and $D_2$. -/
noncomputable abbrev diagramLandscapeSupDist (D₁ D₂ : PersistenceDiagram) : ℝ :=
  (D₁.landscape - D₂.landscape).supNorm

/-- Supremum-norm persistence landscape stability (Bubenik, Theorem 13):
$\Lambda_\infty(D_1, D_2) \le d_B(D_1, D_2)$. -/
theorem diagramLandscapeSupDist_le_bottleneckDist (D₁ D₂ : PersistenceDiagram) :
    diagramLandscapeSupDist D₁ D₂ ≤ bottleneckDist D₁ D₂ :=
  supNorm_landscape_sub_le_bottleneckDist D₁ D₂

/-- Longest-bar identity (Bubenik, Proposition 5): twice the $\infty$-norm of the persistence
landscape of $D$ equals the length of the longest bar in $D$ (and $0$ if $D$ is empty). -/
theorem two_mul_diagramLandscapeSupNorm_eq_longest_bar (D : PersistenceDiagram) :
    2 * diagramLandscapeSupNorm D =
      if h : (Finset.univ : Finset (Fin D.card)).Nonempty then
        Finset.univ.sup' h fun i ↦ (D.toFamily i).2 - (D.toFamily i).1
      else 0 :=
  two_mul_supNorm_landscape_eq_longest_bar D

end PersistenceLandscapes

/-! ### Definition 2.5 and Proposition 2.6: The Interior Function and Its Stability -/

section InteriorFunction

/-- The Interior Function $I : \mathbb{R}^n \to \mathbb{R}$,
$I(x) = 2\|\lambda^x\|_\infty$, where $\lambda^x$ is the persistence landscape of the finite
degree-$(n - 1)$ persistence diagram of $h_x : M \to \mathbb{R}$. -/
noncomputable def interiorFunction {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * (interiorFunctionFiniteTransform hn M hM x).val.landscape.supNorm

/-- Definitional unfolding of `interiorFunction`. -/
lemma interiorFunction_def {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (x : EuclideanSpace ℝ (Fin n)) :
    interiorFunction hn M hM x =
      2 * (interiorFunctionFiniteTransform hn M hM x).val.landscape.supNorm := by rfl

/-- Longest-bar identity for the Interior Function (consequence of Bubenik, Proposition 5):
$I(x)$ equals the length of the longest finite bar in $\mathcal{D}_{n-1}(h_x)$. -/
theorem interiorFunction_eq_longest_bar {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (x : EuclideanSpace ℝ (Fin n)) :
    interiorFunction hn M hM x =
      let D := (interiorFunctionFiniteTransform hn M hM x).val
      if h : (Finset.univ : Finset (Fin D.card)).Nonempty then
        Finset.univ.sup' h fun i ↦ (D.toFamily i).2 - (D.toFamily i).1
      else 0 := by
  rw [interiorFunction_def]
  exact two_mul_supNorm_landscape_eq_longest_bar _

/-- Exact geometric characterization of the Interior Function: for every $x \in \mathbb{R}^n$,
$I(x)$ equals the Euclidean distance from $x$ to the complement $M^c$. -/
theorem interiorFunction_eq_infDist_compl {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (x : EuclideanSpace ℝ (Fin n)) :
    interiorFunction hn M hM x = Metric.infDist x M.spaceᶜ := by
  rw [interiorFunction_def, interiorFunctionFiniteTransform_val,
    interiorFunctionTransform_val]
  exact two_mul_supNorm_landscape_negDistSublevelDiagram hn
    (isCompact_simplicialComplex_space M hM)
    (isSemialgebraic_preimage_toLp_simplicialComplex_space M hM) x

/-- Pointwise $2$-Lipschitz bound $|I(v_1) - I(v_2)| \le 2\,\mathrm{dist}(v_1, v_2)$,
proved via Bubenik's Theorem 13 and bottleneck stability. -/
theorem abs_interiorFunction_sub_le {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    |interiorFunction hn M hM v₁ - interiorFunction hn M hM v₂| ≤ 2 * dist v₁ v₂ := by
  rw [interiorFunction_def, interiorFunction_def, interiorFunctionFiniteTransform_val,
    interiorFunctionFiniteTransform_val, interiorFunctionTransform_val,
    interiorFunctionTransform_val]
  exact abs_two_mul_supNorm_landscape_negDistSublevelDiagram_sub_le hn
    (isCompact_simplicialComplex_space M hM)
    (isSemialgebraic_preimage_toLp_simplicialComplex_space M hM) v₁ v₂

/-- The Interior Function is $2$-Lipschitz on $\mathbb{R}^n$. -/
theorem lipschitzWith_interiorFunction {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    LipschitzWith 2 (interiorFunction hn M hM) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v₁ v₂
  simpa only [Real.dist_eq, NNReal.coe_ofNat] using
    abs_interiorFunction_sub_le hn M hM v₁ v₂

/-- The Interior Function associated to a finite simplicial complex $M \subseteq \mathbb{R}^n$
is continuous. -/
theorem continuous_interiorFunction {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    Continuous (interiorFunction hn M hM) :=
  (lipschitzWith_interiorFunction hn M hM).continuous

/-- Sharp $1$-Lipschitz stability of the Interior Function via its exact geometric identification
with $\mathrm{dist}(\cdot, M^c)$. -/
theorem lipschitzWith_one_interiorFunction {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    LipschitzWith 1 (interiorFunction hn M hM) := by
  have heq : interiorFunction hn M hM = fun x ↦ Metric.infDist x M.spaceᶜ :=
    funext (interiorFunction_eq_infDist_compl hn M hM)
  rw [heq]
  exact Metric.lipschitz_infDist_pt M.spaceᶜ

end InteriorFunction

/-! ### Example 2.7: Support, Monotonicity, and Global Integrability -/

section Example2_7

private lemma compl_space_nonempty {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) : M.spaceᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := (isCompact_simplicialComplex_space M hM).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  let i0 : Fin n := ⟨0, hn⟩
  let r : ℝ := max R 0 + 1
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i0 r : Fin n → ℝ)
  refine ⟨y, fun hy ↦ ?_⟩
  have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR hy
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hnorm : ‖y‖ = r := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖y.ofLp i‖ ^ 2 = r ^ 2 := by
      have hsingle : ∀ i : Fin n, ‖y.ofLp i‖ ^ 2 = if i = i0 then r ^ 2 else 0 := by
        intro i
        by_cases hi : i = i0
        · subst hi
          simp [y, Real.norm_eq_abs, sq_abs]
        · simp [y, hi]
      simp_rw [hsingle]
      simp
    rw [hsum, Real.sqrt_sq (by positivity)]
  linarith [le_max_left R 0]

/-- Nonnegativity of the Interior Function. -/
theorem interiorFunction_nonneg {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ interiorFunction hn M hM x := by
  rw [interiorFunction_eq_infDist_compl]
  exact Metric.infDist_nonneg

/-- The Interior Function vanishes outside the topological interior of $M$. -/
theorem interiorFunction_eq_zero_of_notMem_interior {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ interior M.space) :
    interiorFunction hn M hM x = 0 := by
  rw [interiorFunction_eq_infDist_compl]
  have hcl : x ∈ closure M.spaceᶜ := by
    rwa [closure_compl, Set.mem_compl_iff]
  exact Metric.infDist_zero_of_mem_closure hcl

/-- The Interior Function vanishes outside $M$. -/
theorem interiorFunction_eq_zero_of_notMem_space {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ M.space) :
    interiorFunction hn M hM x = 0 :=
  interiorFunction_eq_zero_of_notMem_interior hn M hM fun h ↦ hx (interior_subset h)

/-- Exact positivity characterization: $I(x) > 0$ if and only if $x \in \mathrm{int}(M)$. -/
theorem interiorFunction_pos_iff_mem_interior {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) (x : EuclideanSpace ℝ (Fin n)) :
    0 < interiorFunction hn M hM x ↔ x ∈ interior M.space := by
  rw [interiorFunction_eq_infDist_compl, lt_iff_le_and_ne, and_iff_right Metric.infDist_nonneg,
    ne_comm, ← not_iff_not, not_not,
    ← Metric.mem_closure_iff_infDist_zero (compl_space_nonempty hn M hM),
    closure_compl, Set.mem_compl_iff]

/-- Pointwise monotonicity of the Interior Function under subcomplex inclusion $S \le K$. -/
theorem interiorFunction_mono {n : ℕ} (hn : 1 ≤ n)
    {S K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))}
    (hS : S.faces.Finite) (hK : K.faces.Finite) (hSK : S ≤ K)
    (x : EuclideanSpace ℝ (Fin n)) :
    interiorFunction hn S hS x ≤ interiorFunction hn K hK x := by
  rw [interiorFunction_eq_infDist_compl, interiorFunction_eq_infDist_compl]
  have hspace : S.space ⊆ K.space := by
    intro y hy
    simp only [Geometry.SimplicialComplex.space, Set.mem_iUnion, exists_prop] at hy ⊢
    rcases hy with ⟨s, hs, hys⟩
    exact ⟨s, hSK hs, hys⟩
  have hsub : K.spaceᶜ ⊆ S.spaceᶜ := Set.compl_subset_compl.mpr hspace
  exact Metric.infDist_le_infDist_of_subset hsub (compl_space_nonempty hn K hK)

/-- The Interior Function of a finite simplicial complex has compact support. -/
theorem hasCompactSupport_interiorFunction {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    HasCompactSupport (interiorFunction hn M hM) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_simplicialComplex_space M hM) ?_
  intro x hx
  by_contra hnot
  exact hx (interiorFunction_eq_zero_of_notMem_space hn M hM hnot)

/-- The Interior Function of a finite simplicial complex is globally Lebesgue integrable on
$\mathbb{R}^n$. -/
theorem integrable_interiorFunction {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    MeasureTheory.Integrable (interiorFunction hn M hM) MeasureTheory.volume :=
  (continuous_interiorFunction hn M hM).integrable_of_hasCompactSupport
    (hasCompactSupport_interiorFunction hn M hM)

/-- The closed hypercube $[-1, 1]^n \subseteq \mathbb{R}^n$ used as the normalized image domain. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
lemma unitCube_def (n : ℕ) :
    unitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Membership characterization for `unitCube`. -/
@[simp]
lemma mem_unitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- The Interior Function is Lebesgue integrable on `unitCube n`. -/
theorem integrableOn_interiorFunction_unitCube {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    MeasureTheory.IntegrableOn (interiorFunction hn M hM) (unitCube n) MeasureTheory.volume :=
  (integrable_interiorFunction hn M hM).integrableOn

/-- Nonnegativity of the global Lebesgue integral of the Interior Function. -/
theorem integral_interiorFunction_nonneg {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    0 ≤ ∫ x, interiorFunction hn M hM x :=
  MeasureTheory.integral_nonneg (interiorFunction_nonneg hn M hM)

/-- Monotonicity of the global Lebesgue integral of the Interior Function under subcomplex
inclusion $S \le K$. -/
theorem integral_interiorFunction_mono {n : ℕ} (hn : 1 ≤ n)
    {S K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))}
    (hS : S.faces.Finite) (hK : K.faces.Finite) (hSK : S ≤ K) :
    ∫ x, interiorFunction hn S hS x ≤ ∫ x, interiorFunction hn K hK x :=
  MeasureTheory.integral_mono
    (integrable_interiorFunction hn S hS)
    (integrable_interiorFunction hn K hK)
    (interiorFunction_mono hn hS hK hSK)

/-- The global integral of the Interior Function is strictly positive if and only if the
topological interior of $M$ is nonempty. -/
theorem integral_interiorFunction_pos_iff_nonempty_interior {n : ℕ} (hn : 1 ≤ n)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hM : M.faces.Finite) :
    0 < ∫ x, interiorFunction hn M hM x ↔ (interior M.space).Nonempty := by
  constructor
  · intro hpos
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hzero : interiorFunction hn M hM = fun _ ↦ 0 := by
      ext x
      have hx : x ∉ interior M.space := by simp [hemp]
      exact interiorFunction_eq_zero_of_notMem_interior hn M hM hx
    rw [hzero, MeasureTheory.integral_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨x₀, hx₀⟩
    have hpos : 0 < interiorFunction hn M hM x₀ :=
      (interiorFunction_pos_iff_mem_interior hn M hM x₀).mpr hx₀
    exact (continuous_interiorFunction hn M hM).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hasCompactSupport_interiorFunction hn M hM)
      (interiorFunction_nonneg hn M hM)
      hpos.ne'

end Example2_7

end Papers.arxiv_2503_17331

end
