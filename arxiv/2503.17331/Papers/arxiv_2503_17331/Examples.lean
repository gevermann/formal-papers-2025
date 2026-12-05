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

public import Papers.arxiv_2503_17331.LacunarityIndices
public import Papers.arxiv_2503_17331.GeometricComplexes

/-!
# Concrete $\mathbb{R}^2$ Witnesses and Example 3.3 of arXiv:2503.17331

This module proves concrete, non-degenerate $\mathbb{R}^2$ witnesses for the Interior Function
Transform, the Interior Function, subcomplex lacunarity, and the necrosis indices of Francisco
Téllez and Enrique Torres-Giese, *A Topological Data Analysis Framework for Quantifying Necrosis
in Glioblastomas* (`arXiv:2503.17331v1`), using the constructive simplicial complexes in
`Papers.arxiv_2503_17331.GeometricComplexes`:

- Vanishing of the interior function on low-dimensional complexes in $\mathbb{R}^2$
  (`interiorFunction_singleVertexComplex2_eq_zero`, `interiorFunction_pathComplex2_eq_zero`).
- Strict positivity of the interior function and nonemptiness of the finite degree-$1$ persistence
  diagram at the interior point $(0, 1/3)$ of `filledTriangleComplex2`, together with strict
  positivity of its global Lebesgue integral
  (`interiorFunction_filledTriangleComplex2_pos_at_center`,
  `interiorFunctionFiniteTransform_filledTriangleComplex2_nonempty_at_center`,
  `integral_interiorFunction_filledTriangleComplex2_pos`).
- Exact subcomplex lacunarity evaluations $\omega(\Delta, \Delta) = 1$,
  $\omega(\Delta, K_{\mathrm{path}}) = 0$, and $\omega(\Delta, \{A\}) = 0$
  (`subcomplexLacunarity_filledTriangle_self`, `subcomplexLacunarity_filledTriangle_path`,
  `subcomplexLacunarity_filledTriangle_singleVertex`).
- Sharpness witnesses for Example 3.3 (`example3_3_disorder_outside_unit_interval` and
  `example3_3_disorder_outside_unit_interval_path`) showing that finite simplicial decompositions
  $K = E \cup N$ with $\int_{\mathbb{R}^2} I_K > 0$ can realize $\tau = 0$, $\eta = 1$,
  $\rho = 1/2 \in [0, 1]$, and $\sigma = -1 \notin [0, 1]$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_17331

open MeasureTheory

/-! ### Concrete $\mathbb{R}^2$ Interior Function and Lacunarity Witnesses -/

section ConcreteWitnesses

/-- The interior function of `singleVertexComplex2` vanishes identically on $\mathbb{R}^2$. -/
theorem interiorFunction_singleVertexComplex2_eq_zero :
    ∀ x, interiorFunction (by omega : 1 ≤ 2) singleVertexComplex2
      singleVertexComplex2_faces_finite x = 0 := by
  intro x
  rw [interiorFunction_eq_infDist_compl, infDist_singleVertexComplex2_space_compl]

/-- The interior function of `pathComplex2` vanishes identically on $\mathbb{R}^2$. -/
theorem interiorFunction_pathComplex2_eq_zero :
    ∀ x, interiorFunction (by omega : 1 ≤ 2) pathComplex2 pathComplex2_faces_finite x = 0 := by
  intro x
  rw [interiorFunction_eq_infDist_compl, infDist_pathComplex2_space_compl]

/-- The interior function of `filledTriangleComplex2` is strictly positive at $(0, 1/3)$. -/
theorem interiorFunction_filledTriangleComplex2_pos_at_center :
    0 < interiorFunction (by omega : 1 ≤ 2) filledTriangleComplex2
      filledTriangleComplex2_faces_finite (mkPt2 0 (1 / 3)) := by
  rw [interiorFunction_eq_infDist_compl]
  exact infDist_mkPt2_zero_third_filledTriangleComplex2_space_compl_pos

/-- The finite degree-$1$ persistence diagram of the negative-distance filtration on
`filledTriangleComplex2` centered at $(0, 1/3)$ is nonempty. -/
theorem interiorFunctionFiniteTransform_filledTriangleComplex2_nonempty_at_center :
    (interiorFunctionFiniteTransform (by omega : 1 ≤ 2) filledTriangleComplex2
      filledTriangleComplex2_faces_finite (mkPt2 0 (1 / 3))).val.Nonempty := by
  rw [interiorFunctionFiniteTransform_val_eq]
  split_ifs with h
  · exact PaperLib.AlgebraicTopology.PersistenceDiagram.singleton_nonempty _ _
  · exact (h infDist_mkPt2_zero_third_filledTriangleComplex2_space_compl_pos).elim

/-- The global Lebesgue integral of the interior function of `filledTriangleComplex2` over
$\mathbb{R}^2$ is strictly positive. -/
theorem integral_interiorFunction_filledTriangleComplex2_pos :
    0 < ∫ x : EuclideanSpace ℝ (Fin 2),
      interiorFunction (by omega : 1 ≤ 2) filledTriangleComplex2
        filledTriangleComplex2_faces_finite x :=
  (integral_interiorFunction_pos_iff_nonempty_interior (by omega : 1 ≤ 2)
    filledTriangleComplex2 filledTriangleComplex2_faces_finite).mpr
    ⟨mkPt2 0 (1 / 3), mkPt2_zero_third_mem_interior_filledTriangleComplex2_space⟩

/-- The self-lacunarity of `filledTriangleComplex2` equals $1$. -/
theorem subcomplexLacunarity_filledTriangle_self :
    subcomplexLacunarity (by omega : 1 ≤ 2) filledTriangleComplex2 filledTriangleComplex2
      filledTriangleComplex2_faces_finite filledTriangleComplex2_faces_finite = 1 :=
  subcomplexLacunarity_self (by omega : 1 ≤ 2) filledTriangleComplex2
    filledTriangleComplex2_faces_finite integral_interiorFunction_filledTriangleComplex2_pos

/-- The lacunarity of `pathComplex2` inside `filledTriangleComplex2` equals $0$. -/
theorem subcomplexLacunarity_filledTriangle_path :
    subcomplexLacunarity (by omega : 1 ≤ 2) filledTriangleComplex2 pathComplex2
      filledTriangleComplex2_faces_finite pathComplex2_faces_finite = 0 :=
  subcomplexLacunarity_eq_zero_of_interior_empty (by omega : 1 ≤ 2)
    filledTriangleComplex2 pathComplex2 filledTriangleComplex2_faces_finite
    pathComplex2_faces_finite interior_pathComplex2_space

/-- The lacunarity of `singleVertexComplex2` inside `filledTriangleComplex2` equals $0$. -/
theorem subcomplexLacunarity_filledTriangle_singleVertex :
    subcomplexLacunarity (by omega : 1 ≤ 2) filledTriangleComplex2 singleVertexComplex2
      filledTriangleComplex2_faces_finite singleVertexComplex2_faces_finite = 0 :=
  subcomplexLacunarity_eq_zero_of_interior_empty (by omega : 1 ≤ 2)
    filledTriangleComplex2 singleVertexComplex2 filledTriangleComplex2_faces_finite
    singleVertexComplex2_faces_finite interior_singleVertexComplex2_space

end ConcreteWitnesses

/-! ### Sharpness Witnesses for Lacunarity Disorder and Polarity -/

section SharpnessWitnesses

/-- Concrete finite simplicial decomposition $K = E \cup N$ in $\mathbb{R}^2$ (with
$K = N = \Delta(A, B, C)$ and $E = \{A\}$) having strictly positive ambient interior-function
integral, $\tau = 0$, $\eta = 1$, $\rho = 1/2 \in [0, 1]$, and $\sigma = -1 \notin [0, 1]$. -/
theorem example3_3_disorder_outside_unit_interval :
    ∃ (K E N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      (hK : K.faces.Finite) (hE : E.faces.Finite) (hN : N.faces.Finite),
      E ≤ K ∧ N ≤ K ∧
      E.faces ∪ N.faces = K.faces ∧ E.space ∪ N.space = K.space ∧
      0 < ∫ x : EuclideanSpace ℝ (Fin 2), interiorFunction (by omega : 1 ≤ 2) K hK x ∧
      tumourMassLacunarity (by omega : 1 ≤ 2) K E hK hE = 0 ∧
      necroticLacunarity (by omega : 1 ≤ 2) K N hK hN = 1 ∧
      lacunarityPolarity (by omega : 1 ≤ 2) K E N hK hE hN = 1 / 2 ∧
      lacunarityPolarity (by omega : 1 ≤ 2) K E N hK hE hN ∈ Set.Icc (0 : ℝ) 1 ∧
      lacunarityDisorder (by omega : 1 ≤ 2) K E N hK hE hN = -1 ∧
      lacunarityDisorder (by omega : 1 ≤ 2) K E N hK hE hN ∉ Set.Icc (0 : ℝ) 1 := by
  refine ⟨filledTriangleComplex2, singleVertexComplex2, filledTriangleComplex2,
    filledTriangleComplex2_faces_finite, singleVertexComplex2_faces_finite,
    filledTriangleComplex2_faces_finite,
    singleVertexComplex2_le_filledTriangleComplex2, le_rfl,
    singleVertexComplex2_union_filledTriangleComplex2,
    singleVertexComplex2_space_union_filledTriangleComplex2_space,
    integral_interiorFunction_filledTriangleComplex2_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tumourMassLacunarity_def]
    exact subcomplexLacunarity_filledTriangle_singleVertex
  · rw [necroticLacunarity_def]
    exact subcomplexLacunarity_filledTriangle_self
  · rw [lacunarityPolarity_def, tumourMassLacunarity_def, necroticLacunarity_def,
      subcomplexLacunarity_filledTriangle_singleVertex, subcomplexLacunarity_filledTriangle_self]
    norm_num
  · rw [lacunarityPolarity_def, tumourMassLacunarity_def, necroticLacunarity_def,
      subcomplexLacunarity_filledTriangle_singleVertex, subcomplexLacunarity_filledTriangle_self]
    constructor <;> norm_num
  · rw [lacunarityDisorder_def, tumourMassLacunarity_def, necroticLacunarity_def,
      subcomplexLacunarity_filledTriangle_singleVertex, subcomplexLacunarity_filledTriangle_self]
    norm_num
  · rw [lacunarityDisorder_def, tumourMassLacunarity_def, necroticLacunarity_def,
      subcomplexLacunarity_filledTriangle_singleVertex, subcomplexLacunarity_filledTriangle_self]
    intro hmem
    norm_num [Set.mem_Icc] at hmem

/-- Variant sharpness witness in $\mathbb{R}^2$ using the $1$-dimensional two-edge path subcomplex
$E = K_{\mathrm{path}}$ inside $K = N = \Delta(A, B, C)$, realizing $\tau = 0$, $\eta = 1$,
$\rho = 1/2 \in [0, 1]$, and $\sigma = -1 \notin [0, 1]$. -/
theorem example3_3_disorder_outside_unit_interval_path :
    ∃ (K E N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      (hK : K.faces.Finite) (hE : E.faces.Finite) (hN : N.faces.Finite),
      E ≤ K ∧ N ≤ K ∧
      E.faces ∪ N.faces = K.faces ∧ E.space ∪ N.space = K.space ∧
      0 < ∫ x : EuclideanSpace ℝ (Fin 2), interiorFunction (by omega : 1 ≤ 2) K hK x ∧
      tumourMassLacunarity (by omega : 1 ≤ 2) K E hK hE = 0 ∧
      necroticLacunarity (by omega : 1 ≤ 2) K N hK hN = 1 ∧
      lacunarityPolarity (by omega : 1 ≤ 2) K E N hK hE hN = 1 / 2 ∧
      lacunarityPolarity (by omega : 1 ≤ 2) K E N hK hE hN ∈ Set.Icc (0 : ℝ) 1 ∧
      lacunarityDisorder (by omega : 1 ≤ 2) K E N hK hE hN = -1 ∧
      lacunarityDisorder (by omega : 1 ≤ 2) K E N hK hE hN ∉ Set.Icc (0 : ℝ) 1 := by
  refine ⟨filledTriangleComplex2, pathComplex2, filledTriangleComplex2,
    filledTriangleComplex2_faces_finite, pathComplex2_faces_finite,
    filledTriangleComplex2_faces_finite,
    pathComplex2_le_filledTriangleComplex2, le_rfl,
    pathComplex2_union_filledTriangleComplex2,
    pathComplex2_space_union_filledTriangleComplex2_space,
    integral_interiorFunction_filledTriangleComplex2_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tumourMassLacunarity_def]
    exact subcomplexLacunarity_filledTriangle_path
  · rw [necroticLacunarity_def]
    exact subcomplexLacunarity_filledTriangle_self
  · rw [lacunarityPolarity_def, tumourMassLacunarity_def, necroticLacunarity_def,
      subcomplexLacunarity_filledTriangle_path, subcomplexLacunarity_filledTriangle_self]
    norm_num
  · rw [lacunarityPolarity_def, tumourMassLacunarity_def, necroticLacunarity_def,
      subcomplexLacunarity_filledTriangle_path, subcomplexLacunarity_filledTriangle_self]
    constructor <;> norm_num
  · rw [lacunarityDisorder_def, tumourMassLacunarity_def, necroticLacunarity_def,
      subcomplexLacunarity_filledTriangle_path, subcomplexLacunarity_filledTriangle_self]
    norm_num
  · rw [lacunarityDisorder_def, tumourMassLacunarity_def, necroticLacunarity_def,
      subcomplexLacunarity_filledTriangle_path, subcomplexLacunarity_filledTriangle_self]
    intro hmem
    norm_num [Set.mem_Icc] at hmem

end SharpnessWitnesses

end Papers.arxiv_2503_17331

end
