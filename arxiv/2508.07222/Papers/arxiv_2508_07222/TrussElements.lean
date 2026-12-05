module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mordechay Buzaglo, Nicolò Pollini,
   "First-order equivalent static loads for dynamic response structural optimization",
   arXiv:2508.07222v1, https://arxiv.org/abs/2508.07222v1, DOI:
   https://doi.org/10.1016/j.compstruc.2025.108071. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Planar Truss Geometry, Bar Mechanics, and Euler–Bernoulli Element Matrices

Formalization under standard Lean axioms of the 10-node, 13-bar planar steel truss benchmark,
nonlinear bar kinematics and axial/buckling stress sensitivities, and $6 \times 6$ Euler–Bernoulli
beam element mass and stiffness matrices (with global 15-DOF assembly and design sensitivities)
from Mordechay Buzaglo and Nicolò Pollini, *First-order equivalent static loads for dynamic
response structural optimization* (`arXiv:2508.07222v1`,
`manuscript.tex`).

## Main declarations

- **Geometry, size-group linking, objective, and transient loads**:
  `trussNodeCoord`, `trussBarNodes`, `trussBarGroup`, `trussLinkingMatrix`, `trussBarDiamVec`,
  `fderiv_trussBarDiamVec_single`, `trussInitialLength`, `trussInitialLength_pos`,
  `trussVolumeObj`, `contDiff_trussVolumeObj`, `strictConvexOn_trussVolumeObj`,
  `trussGlobalLoadVec`, `trussGlobalLoadVec_zero`, `trussYoungModulus`, `trussDensity`,
  `trussSigmaMax`, `trussSigmaMax_lt_trussYoungModulus`, `trussXMin`, `trussXMax`,
  `trussInitialDesign` (all in `Papers.arxiv_2508_07222`).
- **Nonlinear bar kinematics, axial stress, and Euler buckling**:
  `deformedNodePos`, `deformedBarLength`, `barAxialStrain`, `barAxialStress`,
  `trussNodalDispl`, `trussNodalDisplCLM`, `trussBarDeformedLength`, `trussBarStress`,
  `trussBarStress_zero`, `isOpen_trussBarDeformedLength_pos`, `contDiffAt_trussBarStress`,
  `contDiffAt_trussBarStress_zero`, `eulerBucklingForce`, `eulerBucklingStressFromForce`,
  `eulerBucklingStress`, `eulerBucklingStressFromForce_circular`, `trussBarBucklingStress`,
  `trussBarBucklingStress_pos`, `trussStressCon`, `trussBucklingCon`,
  `trussStressCon_nonpos_iff`, `trussBucklingCon_nonpos_iff`.
- **Axial and buckling stress sensitivities**:
  `fderiv_deformedBarLength`, `fderiv_deformedBarLength_single`, `fderiv_barAxialStress`,
  `fderiv_barAxialStress_single`, `partialDeriv_trussBarBucklingStress`,
  `trussBarBucklingStress_paper_formula_counterexample`, `fderiv_trussBucklingCon`,
  `fderiv_trussBucklingCon_single`.
- **Euler–Bernoulli element matrices, derivatives, and 15-DOF global assembly**:
  `eulerBernoulliMassMatrix`, `eulerBernoulliStiffnessMatrix`,
  `isSymm_eulerBernoulliMassMatrix`, `isSymm_eulerBernoulliStiffnessMatrix`,
  `posDef_eulerBernoulliMassMatrix`, `posSemidef_eulerBernoulliStiffnessMatrix`,
  `dotProduct_mulVec_eulerBernoulliStiffnessMatrix_eq_zero_iff`,
  `dotProduct_mulVec_eulerBernoulliStiffnessMatrix_pos_of_clamped`,
  `eulerBernoulliMassMatrixDeriv`, `paperPrintedMassMatrixDeriv`,
  `hasDerivAt_eulerBernoulliMassMatrix`,
  `eulerBernoulliMassMatrix_paper_formula_counterexample`, `eulerBernoulliStiffnessMatrixDeriv`,
  `hasDerivAt_eulerBernoulliStiffnessMatrix`, `trussElemRotation`, `trussElemGather`,
  `trussGlobalMass`, `trussGlobalStiffness`, `trussGlobalMassDeriv`,
  `trussGlobalStiffnessDeriv`, `fderiv_trussGlobalMass_apply_single`,
  `fderiv_trussGlobalStiffness_apply_single`, `posDef_trussGlobalMass`,
  `posDef_trussGlobalStiffness`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2508.07222v1`):

- `\label{subsec:thirdex}`, `\label{tab:loadCases_table_example3}`:
  nodes, elements, lengths, loads, and bounds (`trussNodeCoord` through `trussInitialDesign`).
- `\label{eq:variable2diam}`, `\label{eq:variable2diam_mat}`:
  `trussBarGroup`, `trussLinkingMatrix`, `trussBarDiamVec`, `fderiv_trussBarDiamVec_single`.
- `\label{eq:normalstress_calc}`,
  `\label{eq:finallength_calc}`:
  deformed geometry, axial strain, and axial stress (`deformedNodePos` through
  `contDiffAt_trussBarStress`).
- `\label{eq:bucklingforce_calc}`, `\label{eq:bucklingstress_calc2}`:
  `eulerBucklingForce`, `eulerBucklingStressFromForce`, `eulerBucklingStress`,
  `eulerBucklingStressFromForce_circular`, `trussBarBucklingStress`, `trussBarBucklingStress_pos`.
- `\label{eq:dynoptform_example3}`, `\label{eq:statoptform_example3}`:
  `trussVolumeObj`, `contDiff_trussVolumeObj`, `strictConvexOn_trussVolumeObj`, `trussStressCon`,
  `trussBucklingCon`, `trussStressCon_nonpos_iff`, `trussBucklingCon_nonpos_iff`.
- `\label{subsec:stressconstsen_andx}`, `\label{eq:bucklingstress_cond_diff}`:
  axial and buckling stress derivatives (`fderiv_deformedBarLength` through
  `fderiv_trussBucklingCon_single`).
- `\label{sec:appendixB}`, `\label{eq:diff_stiff_mat_example3}`:
  Euler–Bernoulli element matrices, global 15-DOF assembly, positive definiteness, and derivatives
  (`eulerBernoulliMassMatrix` through `posDef_trussGlobalStiffness`).

## Formalization notes

Two minor derivative statement discrepancies in `arXiv:2508.07222v1` are noted and repaired here:

1. **Missing size-group linking factor in `\label{eq:bucklingstress_diff}` (Appendix A.5)**:
   Differentiating $\sigma_{b,k}^{\mathrm{buck}}(\mathbf{x}) = \frac{\pi^2 E_b}{16 L_b^2}
   D_b(\mathbf{x})^2$ with respect to $x_i$ via the chain rule introduces the linking-matrix factor
   $\frac{\partial D_b}{\partial x_i} = L_{bi} \in \{0, 1\}$. The displayed formula omits $L_{bi}$,
   yielding a nonzero value when bar $b$ does not belong to size-group $i$ (e.g. $b = 0$, $i = 1$ at
   $x_j^0 = 0.5\text{ m}$). See `partialDeriv_trussBarBucklingStress` and
   `trussBarBucklingStress_paper_formula_counterexample`.
2. **Unhalved odd entries in `\label{eq:diff_mass_mat_example3}` (Appendix B.2)**:
   Differentiating $A(x) = \frac{\pi x^2}{4}$ with respect to $x$ divides the dimensionless entries
   of `\label{eq:mass_mat_example3}` by $2$ relative to the prefactor $\frac{\pi \rho l x}{420}$. In
   `\label{eq:diff_mass_mat_example3}`, the even entries ($140, 70, 156, 54, 22l, 4l^2$) are halved
   to ($70, 35, 78, 27, 11l, 2l^2$), whereas the six odd-coefficient entries at 0-indexed positions
   $(1, 5), (5, 1), (2, 4), (4, 2), (2, 5), (5, 2)$ appear unhalved as $-13l$, $13l$, and $-3l^2$
   rather than $-\frac{13}{2}l$, $\frac{13}{2}l$, and $-\frac{3}{2}l^2$. See
   `hasDerivAt_eulerBernoulliMassMatrix` and
   `eulerBernoulliMassMatrix_paper_formula_counterexample`.
-/

public section

namespace Papers.arxiv_2508_07222

open scoped BigOperators ContDiff InnerProductSpace Matrix

/-! ### 1. 10-Node / 13-Bar Truss Geometry, Size-Group Linking, and Transient Loads -/

/-- Young's modulus $E_b = 200\text{ GPa} = 200 \times 10^9\text{ Pa}$ for the steel truss bars. -/
def trussYoungModulus : ℝ := 200e9
theorem trussYoungModulus_def : trussYoungModulus = 200e9 := by delta trussYoungModulus; rfl
theorem trussYoungModulus_pos : 0 < trussYoungModulus := by norm_num [trussYoungModulus_def]

/-- Material density $\rho_b = 7850\text{ kg/m}^3$ for the steel truss bars. -/
def trussDensity : ℝ := 7850
theorem trussDensity_def : trussDensity = 7850 := by delta trussDensity; rfl
theorem trussDensity_pos : 0 < trussDensity := by norm_num [trussDensity_def]

/-- Maximum allowable yield stress $\sigma_{\max} = 200\text{ MPa} = 200 \times 10^6\text{ Pa}$. -/
def trussSigmaMax : ℝ := 200e6
theorem trussSigmaMax_def : trussSigmaMax = 200e6 := by delta trussSigmaMax; rfl
theorem trussSigmaMax_pos : 0 < trussSigmaMax := by norm_num [trussSigmaMax_def]

theorem trussSigmaMax_lt_trussYoungModulus : trussSigmaMax < trussYoungModulus := by
  norm_num [trussSigmaMax_def, trussYoungModulus_def]

/-- Lower box bound $x_{\min} = 0.001\text{ m}$ on bar cross-section diameters. -/
def trussXMin : ℝ := 0.001
theorem trussXMin_def : trussXMin = 0.001 := by delta trussXMin; rfl
theorem trussXMin_pos : 0 < trussXMin := by norm_num [trussXMin_def]

/-- Upper box bound $x_{\max} = 0.5\text{ m}$ on bar cross-section diameters. -/
def trussXMax : ℝ := 0.5
theorem trussXMax_def : trussXMax = 0.5 := by delta trussXMax; rfl
theorem trussXMin_lt_trussXMax : trussXMin < trussXMax := by norm_num [trussXMin_def, trussXMax_def]

/-- Initial diameter design vector $x_j^0 = 0.5\text{ m}$ in $\mathbb{R}^7$. -/
def trussInitialDesign : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 fun _ ↦ (0.5 : ℝ)
theorem trussInitialDesign_def : trussInitialDesign = WithLp.toLp 2 fun _ ↦ (0.5 : ℝ) := by
  delta trussInitialDesign; rfl

@[simp, grind =]
theorem trussInitialDesign_apply (j : Fin 7) : trussInitialDesign j = 0.5 := by
  rw [trussInitialDesign_def]

/-- The initial design `trussInitialDesign` lies inside the box `[trussXMin, trussXMax]^7`. -/
theorem trussInitialDesign_mem_box (j : Fin 7) :
    trussXMin ≤ trussInitialDesign j ∧ trussInitialDesign j ≤ trussXMax := by
  norm_num [trussXMin_def, trussXMax_def]

/-- Undeformed 2D coordinates `(x, y)` of the 10 truss nodes (`0..4` grounded, `5..9` free). -/
def trussNodeCoord : Fin 10 → EuclideanSpace ℝ (Fin 2) := fun n ↦ match n with
  | 0 => WithLp.toLp 2 ![-6, 0] | 1 => WithLp.toLp 2 ![-3, 0] | 2 => WithLp.toLp 2 ![0, 0]
  | 3 => WithLp.toLp 2 ![3, 0]  | 4 => WithLp.toLp 2 ![6, 0]  | 5 => WithLp.toLp 2 ![-4, 1]
  | 6 => WithLp.toLp 2 ![4, 1]  | 7 => WithLp.toLp 2 ![-2, 2] | 8 => WithLp.toLp 2 ![2, 2]
  | 9 => WithLp.toLp 2 ![0, 3]

theorem trussNodeCoord_def :
    trussNodeCoord = fun n : Fin 10 ↦ match n with
      | 0 => WithLp.toLp 2 ![-6, 0] | 1 => WithLp.toLp 2 ![-3, 0] | 2 => WithLp.toLp 2 ![0, 0]
      | 3 => WithLp.toLp 2 ![3, 0]  | 4 => WithLp.toLp 2 ![6, 0]  | 5 => WithLp.toLp 2 ![-4, 1]
      | 6 => WithLp.toLp 2 ![4, 1]  | 7 => WithLp.toLp 2 ![-2, 2] | 8 => WithLp.toLp 2 ![2, 2]
      | 9 => WithLp.toLp 2 ![0, 3] := by
  delta trussNodeCoord; rfl

/-- Endpoint node-pair `(n₁, n₂)` (0-indexed in `Fin 10`) for each of the 13 truss bars. -/
def trussBarNodes : Fin 13 → Fin 10 × Fin 10 := fun b ↦ match b with
  | 0 => (0, 5) | 1 => (5, 1) | 2 => (3, 6) | 3 => (4, 6) | 4 => (5, 7) | 5 => (1, 7)
  | 6 => (2, 7) | 7 => (2, 8) | 8 => (3, 8) | 9 => (6, 8) | 10 => (7, 9) | 11 => (2, 9)
  | 12 => (8, 9)

theorem trussBarNodes_def :
    trussBarNodes = fun b : Fin 13 ↦ match b with
      | 0 => (0, 5) | 1 => (5, 1) | 2 => (3, 6) | 3 => (4, 6) | 4 => (5, 7) | 5 => (1, 7)
      | 6 => (2, 7) | 7 => (2, 8) | 8 => (3, 8) | 9 => (6, 8) | 10 => (7, 9) | 11 => (2, 9)
      | 12 => (8, 9) := by delta trussBarNodes; rfl

/-- Symmetry size-group index in `Fin 7` assigned to each of the 13 truss bars. -/
def trussBarGroup : Fin 13 → Fin 7 := ![0, 1, 1, 0, 2, 3, 4, 4, 3, 2, 5, 6, 5]
theorem trussBarGroup_def : trussBarGroup = ![0, 1, 1, 0, 2, 3, 4, 4, 3, 2, 5, 6, 5] := by
  delta trussBarGroup; rfl

/-- Every design variable `j : Fin 7` governs at least one bar of the 13-bar truss. -/
theorem trussBarGroup_surjective : Function.Surjective trussBarGroup := fun j ↦ by
  fin_cases j <;> first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
    | exact ⟨6, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩

/-- Zero-one $13 \times 7$ size-group linking matrix $\mathbf{L}$ ($L_{bj} = 1$ iff $g(b) = j$). -/
def trussLinkingMatrix : Matrix (Fin 13) (Fin 7) ℝ :=
  Matrix.of fun b j ↦ if trussBarGroup b = j then 1 else 0
theorem trussLinkingMatrix_def :
    trussLinkingMatrix = Matrix.of fun b j ↦ if trussBarGroup b = j then 1 else 0 := by
  delta trussLinkingMatrix; rfl

@[simp, grind =]
theorem trussLinkingMatrix_apply (b : Fin 13) (j : Fin 7) :
    trussLinkingMatrix b j = if trussBarGroup b = j then 1 else 0 := by
  rw [trussLinkingMatrix_def]; rfl

/-- Bar diameter vector $\mathbf{D}(\mathbf{x}) = \mathbf{L}\mathbf{x} \in \mathbb{R}^{13}$. -/
def trussBarDiamVec (x : EuclideanSpace ℝ (Fin 7)) : Fin 13 → ℝ := trussLinkingMatrix *ᵥ x.ofLp
theorem trussBarDiamVec_def (x : EuclideanSpace ℝ (Fin 7)) :
    trussBarDiamVec x = trussLinkingMatrix *ᵥ x.ofLp := by delta trussBarDiamVec; rfl

@[simp, grind =]
theorem trussBarDiamVec_apply (x : EuclideanSpace ℝ (Fin 7)) (b : Fin 13) :
    trussBarDiamVec x b = x (trussBarGroup b) := by
  simp [trussBarDiamVec_def, Matrix.mulVec, dotProduct]

/-- Fréchet derivative of `y ↦ trussBarDiamVec y b` as projection onto `trussBarGroup b`. -/
theorem hasFDerivAt_trussBarDiamVec (x : EuclideanSpace ℝ (Fin 7)) (b : Fin 13) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 7) ↦ trussBarDiamVec y b)
      (EuclideanSpace.proj (𝕜 := ℝ) (trussBarGroup b)) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 7) ↦ trussBarDiamVec y b) =
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) (trussBarGroup b)) := by ext y; simp
  rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (trussBarGroup b)).hasFDerivAt

private lemma contDiff_trussBarDiamVec (b : Fin 13) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 7) ↦ trussBarDiamVec x b) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 7) ↦ trussBarDiamVec x b) =
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) (trussBarGroup b)) := by ext x; simp
  rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (trussBarGroup b)).contDiff

/-- Partial derivative of bar diameter $D_b(\mathbf{x})$ with respect to $x_i$ equals $L_{bi}$. -/
theorem fderiv_trussBarDiamVec_single (x : EuclideanSpace ℝ (Fin 7)) (b : Fin 13) (i : Fin 7) :
    fderiv ℝ (fun y ↦ trussBarDiamVec y b) x (EuclideanSpace.single i 1) =
      trussLinkingMatrix b i := by
  rw [(hasFDerivAt_trussBarDiamVec x b).fderiv]
  change (EuclideanSpace.single i (1 : ℝ)) (trussBarGroup b) = _
  simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]

/-- Undeformed Euclidean length $L_{b,0}$ of truss bar `b : Fin 13`. -/
noncomputable def trussInitialLength (b : Fin 13) : ℝ :=
  ‖trussNodeCoord (trussBarNodes b).1 - trussNodeCoord (trussBarNodes b).2‖
theorem trussInitialLength_def (b : Fin 13) :
    trussInitialLength b =
      ‖trussNodeCoord (trussBarNodes b).1 - trussNodeCoord (trussBarNodes b).2‖ := by
  delta trussInitialLength; rfl

/-- Distinctness of the two undeformed endpoint coordinates of every bar `b : Fin 13`. -/
theorem trussNodeCoord_fst_ne_snd (b : Fin 13) :
    trussNodeCoord (trussBarNodes b).1 ≠ trussNodeCoord (trussBarNodes b).2 := fun h ↦ by
  have h0 := congr_arg (fun v ↦ v 0) h; have h1 := congr_arg (fun v ↦ v 1) h
  fin_cases b <;> simp [trussBarNodes_def, trussNodeCoord_def] at h0 h1

/-- Strict positivity $0 < L_{b,0}$ of every bar's initial length in the 13-bar truss. -/
theorem trussInitialLength_pos (b : Fin 13) : 0 < trussInitialLength b :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (trussNodeCoord_fst_ne_snd b))

theorem trussInitialLength_ne_zero (b : Fin 13) : trussInitialLength b ≠ 0 :=
  (trussInitialLength_pos b).ne'

/-- Structural volume objective $f_c(\mathbf{x}) = \sum_{b=1}^{13} L_{b,0} \pi D_b(\mathbf{x})^2 /
4$ on $\mathbb{R}^7$. -/
noncomputable def trussVolumeObj (x : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  ∑ b : Fin 13, trussInitialLength b * (Real.pi * (trussBarDiamVec x b) ^ 2 / 4)
theorem trussVolumeObj_def (x : EuclideanSpace ℝ (Fin 7)) :
    trussVolumeObj x =
      ∑ b : Fin 13, trussInitialLength b * (Real.pi * (trussBarDiamVec x b) ^ 2 / 4) := by
  delta trussVolumeObj; rfl

/-- Smoothness (`C^∞`) of the structural volume objective `trussVolumeObj`. -/
theorem contDiff_trussVolumeObj : ContDiff ℝ ⊤ trussVolumeObj :=
  ContDiff.sum fun b _ ↦
    contDiff_const.mul ((contDiff_const.mul ((contDiff_trussBarDiamVec b).pow 2)).div_const 4)

/-- Strict convexity of `trussVolumeObj` on all of `EuclideanSpace ℝ (Fin 7)`. -/
theorem strictConvexOn_trussVolumeObj : StrictConvexOn ℝ Set.univ trussVolumeObj := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne : ∃ j : Fin 7, x j ≠ y j := by by_contra! hall; exact hxy (PiLp.ext hall)
  obtain ⟨j, hj⟩ := hne; obtain ⟨b₀, hb₀⟩ := trussBarGroup_surjective j
  have hconv : ∀ u v : ℝ,
      a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := fun u v ↦ by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (u - v) ^ 2 := by ring
  rw [trussVolumeObj_def, trussVolumeObj_def, trussVolumeObj_def, smul_eq_mul, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨b₀, Finset.mem_univ b₀, ?_⟩
  · simp only [trussBarDiamVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hd := hconv (x (trussBarGroup k)) (y (trussBarGroup k))
    have hsq : (a * x (trussBarGroup k) + b * y (trussBarGroup k)) ^ 2 ≤
        a * x (trussBarGroup k) ^ 2 + b * y (trussBarGroup k) ^ 2 := by
      linarith [show 0 ≤ a * b * (x (trussBarGroup k) - y (trussBarGroup k)) ^ 2 by positivity]
    have hc : 0 ≤ trussInitialLength k * (Real.pi / 4) := by
      have := trussInitialLength_pos k; have := Real.pi_pos; positivity
    nlinarith
  · simp only [trussBarDiamVec_apply, hb₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hd := hconv (x j) (y j); have hsub : x j - y j ≠ 0 := sub_ne_zero.mpr hj
    have hsq : (a * x j + b * y j) ^ 2 < a * x j ^ 2 + b * y j ^ 2 := by
      linarith [show 0 < a * b * (x j - y j) ^ 2 by positivity]
    have hc : 0 < trussInitialLength b₀ * (Real.pi / 4) := by
      have := trussInitialLength_pos b₀; have := Real.pi_pos; positivity
    nlinarith

/-- Nominal wind-load amplitude $\bar{p}_1 = \bar{p}_2 = 25 \times 10^5\text{ N}$. -/
def trussLoadAmp : ℝ := 25e5
theorem trussLoadAmp_def : trussLoadAmp = 25e5 := by delta trussLoadAmp; rfl

/-- Three-harmonic time factor $\phi_l(t)$ for transient load case `l : Fin 2`. -/
noncomputable def trussLoadHarmonic (l : Fin 2) (t : ℝ) : ℝ := match l with
  | 0 => 0.75 + 0.10 * Real.sin (2 * Real.pi * 6.0 * t) +
      0.05 * Real.sin (2 * Real.pi * 1.2 * t) + 0.10 * Real.sin (2 * Real.pi * 0.06 * t)
  | 1 => 0.80 + 0.05 * Real.sin (2 * Real.pi * 2.4 * t) +
      0.10 * Real.sin (2 * Real.pi * 1.8 * t) + 0.05 * Real.sin (2 * Real.pi * 0.03 * t)

theorem trussLoadHarmonic_def (l : Fin 2) (t : ℝ) :
    trussLoadHarmonic l t = match l with
      | 0 => 0.75 + 0.10 * Real.sin (2 * Real.pi * 6.0 * t) +
          0.05 * Real.sin (2 * Real.pi * 1.2 * t) + 0.10 * Real.sin (2 * Real.pi * 0.06 * t)
      | 1 => 0.80 + 0.05 * Real.sin (2 * Real.pi * 2.4 * t) +
          0.10 * Real.sin (2 * Real.pi * 1.8 * t) + 0.05 * Real.sin (2 * Real.pi * 0.03 * t) := by
  delta trussLoadHarmonic; rfl

/-- Unramped dynamic load magnitude $p_l(t) = \bar{p}_l \phi_l(t)$ for load case `l : Fin 2`. -/
noncomputable def trussBaseLoad (l : Fin 2) (t : ℝ) : ℝ := trussLoadAmp * trussLoadHarmonic l t
theorem trussBaseLoad_def (l : Fin 2) (t : ℝ) :
    trussBaseLoad l t = trussLoadAmp * trussLoadHarmonic l t := by delta trussBaseLoad; rfl

/-- Exponential startup ramp $1 - \exp(-0.2 t)$ ensuring zero initial load at $t = 0$. -/
noncomputable def trussStartupRamp (t : ℝ) : ℝ := 1 - Real.exp (-0.2 * t)
theorem trussStartupRamp_def (t : ℝ) : trussStartupRamp t = 1 - Real.exp (-0.2 * t) := by
  delta trussStartupRamp; rfl

@[simp, grind =]
theorem trussStartupRamp_zero : trussStartupRamp 0 = 0 := by simp [trussStartupRamp_def]

/-- Ramped transient wind-force magnitude $F_w^l(t) = (1 - \exp(-0.2 t)) p_l(t)$. -/
noncomputable def trussWindForceMag (l : Fin 2) (t : ℝ) : ℝ :=
  trussStartupRamp t * trussBaseLoad l t
theorem trussWindForceMag_def (l : Fin 2) (t : ℝ) :
    trussWindForceMag l t = trussStartupRamp t * trussBaseLoad l t := by
  delta trussWindForceMag; rfl

@[simp, grind =]
theorem trussWindForceMag_zero (l : Fin 2) : trussWindForceMag l 0 = 0 := by
  simp [trussWindForceMag_def]

/-- Spatial wind-load projection onto the 15 free DOFs (`(u_x, u_y, θ_z)` at free nodes `5..9`),
with inward pressure `(1/√5, -2/√5, 0)` on left-roof nodes `5, 7, 9` and outward suction
`(1/√5, 2/√5, 0)` on right-roof nodes `9, 8, 6`. -/
noncomputable def trussLoadPattern : Fin 15 → ℝ := fun d ↦ match d with
  | 0 | 3 | 6 | 9 => 1 / Real.sqrt 5 | 1 | 7 => -2 / Real.sqrt 5
  | 4 | 10 | 12 => 2 / Real.sqrt 5 | _ => 0

theorem trussLoadPattern_def :
    trussLoadPattern = fun d : Fin 15 ↦ match d with
      | 0 | 3 | 6 | 9 => 1 / Real.sqrt 5 | 1 | 7 => -2 / Real.sqrt 5
      | 4 | 10 | 12 => 2 / Real.sqrt 5 | _ => 0 := by delta trussLoadPattern; rfl

/-- Assembled 15-DOF transient external force vector $\mathbf{p}^l(t)$ for load case `l : Fin 2`. -/
noncomputable def trussGlobalLoadVec (l : Fin 2) (t : ℝ) : Fin 15 → ℝ :=
  fun d ↦ trussWindForceMag l t * trussLoadPattern d
theorem trussGlobalLoadVec_def (l : Fin 2) (t : ℝ) :
    trussGlobalLoadVec l t = fun d ↦ trussWindForceMag l t * trussLoadPattern d := by
  delta trussGlobalLoadVec; rfl

@[simp, grind =]
theorem trussGlobalLoadVec_apply (l : Fin 2) (t : ℝ) (d : Fin 15) :
    trussGlobalLoadVec l t d = trussWindForceMag l t * trussLoadPattern d := by
  rw [trussGlobalLoadVec_def]

/-- Zero initial external force vector $\mathbf{p}^l(0) = \mathbf{0}$ at $t = 0$. -/
@[simp, grind =]
theorem trussGlobalLoadVec_zero (l : Fin 2) : trussGlobalLoadVec l 0 = 0 := by
  ext d; simp

/-- Smoothness (`C^∞`) in time `t` of `trussGlobalLoadVec l`. -/
theorem contDiff_trussGlobalLoadVec (l : Fin 2) : ContDiff ℝ ⊤ (trussGlobalLoadVec l) := by
  rw [contDiff_pi]; intro d
  have hramp : ContDiff ℝ ⊤ trussStartupRamp :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hharm : ContDiff ℝ ⊤ (trussLoadHarmonic l) := by
    fin_cases l <;>
      exact (((contDiff_const.add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  exact (hramp.mul (contDiff_const.mul hharm)).mul contDiff_const

/-! ### 2. Bar Kinematics, Axial Strain/Stress, and Euler Buckling Stress -/

/-- Deformed 2D nodal position $\mathbf{X} = \mathbf{X}_0 + \mathbf{u}$. -/
def deformedNodePos (X₀ u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := X₀ + u
theorem deformedNodePos_def (X₀ u : EuclideanSpace ℝ (Fin 2)) :
    deformedNodePos X₀ u = X₀ + u := by delta deformedNodePos; rfl

@[simp, grind =]
theorem deformedNodePos_zero (X₀ : EuclideanSpace ℝ (Fin 2)) : deformedNodePos X₀ 0 = X₀ := by
  rw [deformedNodePos_def, add_zero]

/-- Deformed Euclidean bar length $L = \|\mathbf{X}_1 - \mathbf{X}_2\|$. -/
noncomputable def deformedBarLength (X₁₀ X₂₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖deformedNodePos X₁₀ u₁ - deformedNodePos X₂₀ u₂‖
theorem deformedBarLength_def (X₁₀ X₂₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    deformedBarLength X₁₀ X₂₀ u₁ u₂ = ‖deformedNodePos X₁₀ u₁ - deformedNodePos X₂₀ u₂‖ := by
  delta deformedBarLength; rfl

@[simp, grind =]
theorem deformedBarLength_zero (X₁₀ X₂₀ : EuclideanSpace ℝ (Fin 2)) :
    deformedBarLength X₁₀ X₂₀ 0 0 = ‖X₁₀ - X₂₀‖ := by simp [deformedBarLength_def]

theorem deformedBarLength_nonneg (X₁₀ X₂₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ deformedBarLength X₁₀ X₂₀ u₁ u₂ := norm_nonneg _

/-- Engineering axial strain $\varepsilon = (L - L_0) / L_0$ of a 2D bar. -/
noncomputable def barAxialStrain (X₁₀ X₂₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (deformedBarLength X₁₀ X₂₀ u₁ u₂ - ‖X₁₀ - X₂₀‖) / ‖X₁₀ - X₂₀‖
theorem barAxialStrain_def (X₁₀ X₂₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    barAxialStrain X₁₀ X₂₀ u₁ u₂ =
      (deformedBarLength X₁₀ X₂₀ u₁ u₂ - ‖X₁₀ - X₂₀‖) / ‖X₁₀ - X₂₀‖ := by
  delta barAxialStrain; rfl

@[simp, grind =]
theorem barAxialStrain_zero (X₁₀ X₂₀ : EuclideanSpace ℝ (Fin 2)) :
    barAxialStrain X₁₀ X₂₀ 0 0 = 0 := by simp [barAxialStrain_def]

/-- Uniaxial normal stress $\sigma = E \varepsilon$ (tension positive, compression negative). -/
noncomputable def barAxialStress (E : ℝ) (X₁₀ X₂₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  E * barAxialStrain X₁₀ X₂₀ u₁ u₂
theorem barAxialStress_def (E : ℝ) (X₁₀ X₂₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    barAxialStress E X₁₀ X₂₀ u₁ u₂ = E * barAxialStrain X₁₀ X₂₀ u₁ u₂ := by
  delta barAxialStress; rfl

@[simp, grind =]
theorem barAxialStress_zero (E : ℝ) (X₁₀ X₂₀ : EuclideanSpace ℝ (Fin 2)) :
    barAxialStress E X₁₀ X₂₀ 0 0 = 0 := by simp [barAxialStress_def]

/-- Translational 2D nodal displacement `(u_x, u_y)` extracted from `u : Fin 15 → ℝ` (`0` on
grounded nodes `0..4`, `(u (3*(n-5)), u (3*(n-5)+1))` on free nodes `5..9`). -/
def trussNodalDispl (u : Fin 15 → ℝ) (n : Fin 10) : EuclideanSpace ℝ (Fin 2) :=
  if hn : n.1 < 5 then 0
  else WithLp.toLp 2 ![u ⟨3 * (n.1 - 5), by omega⟩, u ⟨3 * (n.1 - 5) + 1, by omega⟩]
theorem trussNodalDispl_def (u : Fin 15 → ℝ) (n : Fin 10) :
    trussNodalDispl u n = if hn : n.1 < 5 then 0
      else WithLp.toLp 2 ![u ⟨3 * (n.1 - 5), by omega⟩, u ⟨3 * (n.1 - 5) + 1, by omega⟩] := by
  delta trussNodalDispl; rfl

theorem trussNodalDispl_of_lt_five (u : Fin 15 → ℝ) {n : Fin 10} (hn : n.1 < 5) :
    trussNodalDispl u n = 0 := by simp [trussNodalDispl_def, hn]

theorem trussNodalDispl_of_five_le (u : Fin 15 → ℝ) {n : Fin 10} (hn : 5 ≤ n.1) :
    trussNodalDispl u n =
      WithLp.toLp 2 ![u ⟨3 * (n.1 - 5), by omega⟩, u ⟨3 * (n.1 - 5) + 1, by omega⟩] := by
  have hnot : ¬ n.1 < 5 := not_lt.mpr hn; simp [trussNodalDispl_def, hnot]

@[simp, grind =]
theorem trussNodalDispl_zero (n : Fin 10) : trussNodalDispl 0 n = 0 := by
  by_cases hn : n.1 < 5
  · exact trussNodalDispl_of_lt_five 0 hn
  · rw [trussNodalDispl_of_five_le 0 (not_lt.mp hn)]; ext i; fin_cases i <;> rfl

/-- Continuous linear map extracting the 2D translational displacement of node `n : Fin 10`. -/
noncomputable def trussNodalDisplCLM (n : Fin 10) :
    (Fin 15 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if hn : n.1 < 5 then 0
  else (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj (R := ℝ) (⟨3 * (n.1 - 5), by omega⟩ : Fin 15),
      ContinuousLinearMap.proj (R := ℝ) (⟨3 * (n.1 - 5) + 1, by omega⟩ : Fin 15)])
theorem trussNodalDisplCLM_def (n : Fin 10) :
    trussNodalDisplCLM n = if hn : n.1 < 5 then 0
      else (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
        ![ContinuousLinearMap.proj (R := ℝ) (⟨3 * (n.1 - 5), by omega⟩ : Fin 15),
          ContinuousLinearMap.proj (R := ℝ) (⟨3 * (n.1 - 5) + 1, by omega⟩ : Fin 15)]) := by
  delta trussNodalDisplCLM; rfl

@[simp, grind =]
theorem trussNodalDisplCLM_apply (n : Fin 10) (u : Fin 15 → ℝ) :
    trussNodalDisplCLM n u = trussNodalDispl u n := by
  by_cases hn : n.1 < 5
  · simp [trussNodalDisplCLM_def, trussNodalDispl_def, hn]
  · simp only [trussNodalDisplCLM_def, trussNodalDispl_def, hn, ↓reduceDIte,
      ContinuousLinearMap.comp_apply]
    ext i; fin_cases i <;> rfl

/-- Smoothness (`C^∞`) of the linear nodal displacement extraction `u ↦ trussNodalDispl u n`. -/
theorem contDiff_trussNodalDispl (n : Fin 10) : ContDiff ℝ ⊤ (fun u ↦ trussNodalDispl u n) := by
  have heq : (fun u : Fin 15 → ℝ ↦ trussNodalDispl u n) = ⇑(trussNodalDisplCLM n) := by
    ext u i; simp
  rw [heq]; exact (trussNodalDisplCLM n).contDiff

/-- Deformed length $L_b(\mathbf{u})$ of truss bar `b : Fin 13` under global displacement `u`. -/
noncomputable def trussBarDeformedLength (b : Fin 13) (u : Fin 15 → ℝ) : ℝ :=
  deformedBarLength (trussNodeCoord (trussBarNodes b).1) (trussNodeCoord (trussBarNodes b).2)
    (trussNodalDispl u (trussBarNodes b).1) (trussNodalDispl u (trussBarNodes b).2)
theorem trussBarDeformedLength_def (b : Fin 13) (u : Fin 15 → ℝ) :
    trussBarDeformedLength b u =
      deformedBarLength (trussNodeCoord (trussBarNodes b).1) (trussNodeCoord (trussBarNodes b).2)
        (trussNodalDispl u (trussBarNodes b).1) (trussNodalDispl u (trussBarNodes b).2) := by
  delta trussBarDeformedLength; rfl

@[simp, grind =]
theorem trussBarDeformedLength_zero (b : Fin 13) :
    trussBarDeformedLength b 0 = trussInitialLength b := by
  simp [trussBarDeformedLength_def, trussInitialLength_def]

/-- Axial stress $\sigma_b(\mathbf{u})$ in truss bar `b : Fin 13` under global displacement `u`. -/
noncomputable def trussBarStress (E : ℝ) (b : Fin 13) (u : Fin 15 → ℝ) : ℝ :=
  barAxialStress E (trussNodeCoord (trussBarNodes b).1) (trussNodeCoord (trussBarNodes b).2)
    (trussNodalDispl u (trussBarNodes b).1) (trussNodalDispl u (trussBarNodes b).2)
theorem trussBarStress_def (E : ℝ) (b : Fin 13) (u : Fin 15 → ℝ) :
    trussBarStress E b u =
      barAxialStress E (trussNodeCoord (trussBarNodes b).1) (trussNodeCoord (trussBarNodes b).2)
        (trussNodalDispl u (trussBarNodes b).1) (trussNodalDispl u (trussBarNodes b).2) := by
  delta trussBarStress; rfl

/-- Zero axial stress $\sigma_b(\mathbf{0}) = 0$ at zero nodal displacement. -/
@[simp, grind =]
theorem trussBarStress_zero (E : ℝ) (b : Fin 13) : trussBarStress E b 0 = 0 := by
  simp [trussBarStress_def]

/-- Openness of `{p | 0 < deformedBarLength X₁₀ X₂₀ p.1 p.2}` in `(ℝ²) × (ℝ²)`. -/
theorem isOpen_deformedBarLength_pos (X₁₀ X₂₀ : EuclideanSpace ℝ (Fin 2)) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      0 < deformedBarLength X₁₀ X₂₀ p.1 p.2} :=
  isOpen_lt continuous_const
    (((continuous_const.add continuous_fst).sub (continuous_const.add continuous_snd)).norm)

/-- Openness of `{u : Fin 15 → ℝ | 0 < trussBarDeformedLength b u}`, which contains `u = 0`. -/
theorem isOpen_trussBarDeformedLength_pos (b : Fin 13) :
    IsOpen {u : Fin 15 → ℝ | 0 < trussBarDeformedLength b u} :=
  isOpen_lt continuous_const
    (((continuous_const.add (contDiff_trussNodalDispl _).continuous).sub
      (continuous_const.add (contDiff_trussNodalDispl _).continuous))).norm

/-- Zero global displacement belongs to `{u | 0 < trussBarDeformedLength b u}` for every bar `b`. -/
theorem zero_mem_trussBarDeformedLength_pos (b : Fin 13) :
    (0 : Fin 15 → ℝ) ∈ {u : Fin 15 → ℝ | 0 < trussBarDeformedLength b u} := by
  simpa using trussInitialLength_pos b

/-- Smoothness (`C^∞`) of `trussBarStress E b` wherever `trussBarDeformedLength b u ≠ 0`. -/
theorem contDiffAt_trussBarStress {E : ℝ} {b : Fin 13} {u : Fin 15 → ℝ}
    (hu : trussBarDeformedLength b u ≠ 0) : ContDiffAt ℝ ⊤ (trussBarStress E b) u := by
  change ContDiffAt ℝ ⊤ (fun v ↦ trussBarStress E b v) u
  simp only [trussBarStress_def, barAxialStress_def, barAxialStrain_def, deformedBarLength_def,
    deformedNodePos_def]
  have hdiff : ContDiff ℝ ⊤ (fun v : Fin 15 → ℝ ↦
      (trussNodeCoord (trussBarNodes b).1 + trussNodalDispl v (trussBarNodes b).1) -
        (trussNodeCoord (trussBarNodes b).2 + trussNodalDispl v (trussBarNodes b).2)) :=
    (contDiff_const.add (contDiff_trussNodalDispl _)).sub
      (contDiff_const.add (contDiff_trussNodalDispl _))
  exact contDiffAt_const.mul
    (((hdiff.contDiffAt.norm ℝ (norm_ne_zero_iff.mp hu)).sub contDiffAt_const).div_const _)

/-- Smoothness (`C^∞`) of `trussBarStress E b` at the undeformed state `u = 0`. -/
theorem contDiffAt_trussBarStress_zero (E : ℝ) (b : Fin 13) :
    ContDiffAt ℝ ⊤ (trussBarStress E b) 0 :=
  contDiffAt_trussBarStress (by simpa using trussInitialLength_ne_zero b)

/-- Euler critical buckling force $p^{\mathrm{buck}} = \frac{\pi^2 E I}{L^2}$. -/
noncomputable def eulerBucklingForce (E I L : ℝ) : ℝ := Real.pi ^ 2 * E * I / L ^ 2
theorem eulerBucklingForce_def (E I L : ℝ) :
    eulerBucklingForce E I L = Real.pi ^ 2 * E * I / L ^ 2 := by delta eulerBucklingForce; rfl

/-- Equivalent Euler buckling stress $\sigma^{\mathrm{buck}} = p^{\mathrm{buck}} / A$. -/
noncomputable def eulerBucklingStressFromForce (E I L A : ℝ) : ℝ := eulerBucklingForce E I L / A
theorem eulerBucklingStressFromForce_def (E I L A : ℝ) :
    eulerBucklingStressFromForce E I L A = eulerBucklingForce E I L / A := by
  delta eulerBucklingStressFromForce; rfl

/-- Closed-form Euler buckling stress $\frac{\pi^2 E}{16 L^2} D^2$ for a solid circular bar. -/
noncomputable def eulerBucklingStress (E L D : ℝ) : ℝ := (Real.pi ^ 2 * E / (16 * L ^ 2)) * D ^ 2
theorem eulerBucklingStress_def (E L D : ℝ) :
    eulerBucklingStress E L D = (Real.pi ^ 2 * E / (16 * L ^ 2)) * D ^ 2 := by
  delta eulerBucklingStress; rfl

/-- Reduction of `eulerBucklingStressFromForce` ($I = \pi D^4 / 64$, $A = \pi D^2 / 4$) to
`eulerBucklingStress` when `L ≠ 0` and `0 < D`. -/
theorem eulerBucklingStressFromForce_circular {E L D : ℝ} (hL : L ≠ 0) (hD : 0 < D) :
    eulerBucklingStressFromForce E (Real.pi * D ^ 4 / 64) L (Real.pi * D ^ 2 / 4) =
      eulerBucklingStress E L D := by
  rw [eulerBucklingStressFromForce_def, eulerBucklingForce_def, eulerBucklingStress_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hD' : D ≠ 0 := hD.ne'; field_simp; ring

/-- Bar Euler buckling stress $\sigma_b^{\mathrm{buck}}(\mathbf{x})$ for `b : Fin 13`. -/
noncomputable def trussBarBucklingStress (E : ℝ) (b : Fin 13)
    (x : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  eulerBucklingStress E (trussInitialLength b) (trussBarDiamVec x b)
theorem trussBarBucklingStress_def (E : ℝ) (b : Fin 13) (x : EuclideanSpace ℝ (Fin 7)) :
    trussBarBucklingStress E b x =
      eulerBucklingStress E (trussInitialLength b) (trussBarDiamVec x b) := by
  delta trussBarBucklingStress; rfl

/-- Strict positivity of `trussBarBucklingStress E b x` whenever `0 < E` and
`0 < x (trussBarGroup b)`. -/
theorem trussBarBucklingStress_pos {E : ℝ} (hE : 0 < E) (b : Fin 13)
    {x : EuclideanSpace ℝ (Fin 7)} (hx : 0 < x (trussBarGroup b)) :
    0 < trussBarBucklingStress E b x := by
  rw [trussBarBucklingStress_def, eulerBucklingStress_def, trussBarDiamVec_apply]
  have := Real.pi_pos; have := trussInitialLength_pos b; positivity

/-- Smoothness (`C^∞`) of `trussBarBucklingStress E b` on `EuclideanSpace ℝ (Fin 7)`. -/
theorem contDiff_trussBarBucklingStress (E : ℝ) (b : Fin 13) :
    ContDiff ℝ ⊤ (trussBarBucklingStress E b) :=
  contDiff_const.mul ((contDiff_trussBarDiamVec b).pow 2)

/-- Normalized yield stress inequality function $g(\sigma) = |\sigma| / \sigma_{\max} - 1$. -/
noncomputable def trussStressCon (σMax σ : ℝ) : ℝ := |σ| / σMax - 1
theorem trussStressCon_def (σMax σ : ℝ) : trussStressCon σMax σ = |σ| / σMax - 1 := by
  delta trussStressCon; rfl

/-- Equivalence of `trussStressCon σMax σ ≤ 0` with `-σMax ≤ σ ∧ σ ≤ σMax` when `0 < σMax`. -/
theorem trussStressCon_nonpos_iff {σMax σ : ℝ} (hMax : 0 < σMax) :
    trussStressCon σMax σ ≤ 0 ↔ -σMax ≤ σ ∧ σ ≤ σMax := by
  rw [trussStressCon_def, sub_nonpos, div_le_one hMax, abs_le]

/-- Normalized buckling inequality function $q(\sigma, \sigma^{\mathrm{buck}}) = -1 - \sigma /
\sigma^{\mathrm{buck}}$. -/
noncomputable def trussBucklingCon (σ σBuck : ℝ) : ℝ := -1 - σ / σBuck
theorem trussBucklingCon_def (σ σBuck : ℝ) : trussBucklingCon σ σBuck = -1 - σ / σBuck := by
  delta trussBucklingCon; rfl

/-- Equivalence of `trussBucklingCon σ σBuck ≤ 0` with `-σBuck ≤ σ` when `0 < σBuck`. -/
theorem trussBucklingCon_nonpos_iff {σ σBuck : ℝ} (hBuck : 0 < σBuck) :
    trussBucklingCon σ σBuck ≤ 0 ↔ -σBuck ≤ σ := by
  rw [trussBucklingCon_def]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (le_div_iff₀ hBuck).mp (by linarith : -1 ≤ σ / σBuck); linarith
  · have := (le_div_iff₀ hBuck).mpr (by linarith : -1 * σBuck ≤ σ); linarith

/-! ### 3. Axial and Buckling Stress Sensitivities (Appendix A.4 & A.5) -/

section Sensitivities

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fréchet derivative of deformed bar length at a non-collapsed configuration
$\mathbf{X}_1(x) \neq \mathbf{X}_2(x)$. -/
theorem hasFDerivAt_deformedBarLength {X₁₀ X₂₀ : EuclideanSpace ℝ (Fin 2)}
    {u₁ u₂ : F → EuclideanSpace ℝ (Fin 2)} {u₁' u₂' : F →L[ℝ] EuclideanSpace ℝ (Fin 2)} {x : F}
    (hu₁ : HasFDerivAt u₁ u₁' x) (hu₂ : HasFDerivAt u₂ u₂' x)
    (hne : deformedNodePos X₁₀ (u₁ x) ≠ deformedNodePos X₂₀ (u₂ x)) :
    HasFDerivAt (fun y ↦ deformedBarLength X₁₀ X₂₀ (u₁ y) (u₂ y))
      ((deformedBarLength X₁₀ X₂₀ (u₁ x) (u₂ x))⁻¹ •
        (innerSL ℝ (deformedNodePos X₁₀ (u₁ x) - deformedNodePos X₂₀ (u₂ x))).comp
          (u₁' - u₂')) x := by
  set d : F → EuclideanSpace ℝ (Fin 2) := fun y ↦
    deformedNodePos X₁₀ (u₁ y) - deformedNodePos X₂₀ (u₂ y)
  have hd : HasFDerivAt d (u₁' - u₂') x :=
    (((hasFDerivAt_const X₁₀ x).fun_add hu₁).fun_sub
      ((hasFDerivAt_const X₂₀ x).fun_add hu₂)).congr_fderiv (by simp)
  have hdnz : ‖d x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hcomp : HasFDerivAt (fun y ↦ Real.sqrt (‖d y‖ ^ 2)) _ x :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hdnz)).comp_hasFDerivAt x hd.norm_sq
  have heq : (fun y ↦ Real.sqrt (‖d y‖ ^ 2)) =
      fun y ↦ deformedBarLength X₁₀ X₂₀ (u₁ y) (u₂ y) := by
    ext y; exact Real.sqrt_sq (norm_nonneg (d y))
  rw [heq, Real.sqrt_sq (norm_nonneg (d x))] at hcomp
  refine hcomp.congr_fderiv ?_; ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    smul_eq_mul, deformedBarLength_def, d]
  field_simp [hdnz]; ring

/-- Directional Fréchet derivative of deformed bar length: $\mathrm{D}L(x)[\mathrm{dir}] =
\langle \mathbf{X}_1 - \mathbf{X}_2, \mathrm{D}\mathbf{u}_1 - \mathrm{D}\mathbf{u}_2 \rangle /
L(x)$. -/
theorem fderiv_deformedBarLength {X₁₀ X₂₀ : EuclideanSpace ℝ (Fin 2)}
    {u₁ u₂ : F → EuclideanSpace ℝ (Fin 2)} {x dir : F}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hne : deformedNodePos X₁₀ (u₁ x) ≠ deformedNodePos X₂₀ (u₂ x)) :
    fderiv ℝ (fun y ↦ deformedBarLength X₁₀ X₂₀ (u₁ y) (u₂ y)) x dir =
      ⟪deformedNodePos X₁₀ (u₁ x) - deformedNodePos X₂₀ (u₂ x),
        fderiv ℝ u₁ x dir - fderiv ℝ u₂ x dir⟫_ℝ /
        deformedBarLength X₁₀ X₂₀ (u₁ x) (u₂ x) := by
  rw [(hasFDerivAt_deformedBarLength hu₁.hasFDerivAt hu₂.hasFDerivAt hne).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply, innerSL_apply_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- Partial derivative of deformed bar length with respect to coordinate $x_i$. -/
theorem fderiv_deformedBarLength_single {n : ℕ} {X₁₀ X₂₀ : EuclideanSpace ℝ (Fin 2)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n)
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hne : deformedNodePos X₁₀ (u₁ x) ≠ deformedNodePos X₂₀ (u₂ x)) :
    fderiv ℝ (fun y ↦ deformedBarLength X₁₀ X₂₀ (u₁ y) (u₂ y)) x (EuclideanSpace.single i 1) =
      ⟪deformedNodePos X₁₀ (u₁ x) - deformedNodePos X₂₀ (u₂ x),
        fderiv ℝ u₁ x (EuclideanSpace.single i 1) -
          fderiv ℝ u₂ x (EuclideanSpace.single i 1)⟫_ℝ /
        deformedBarLength X₁₀ X₂₀ (u₁ x) (u₂ x) :=
  fderiv_deformedBarLength hu₁ hu₂ hne

/-- Fréchet derivative of uniaxial bar stress $\sigma = E (L - L_0) / L_0$ when `X₁₀ ≠ X₂₀`. -/
theorem hasFDerivAt_barAxialStress (E : ℝ) {X₁₀ X₂₀ : EuclideanSpace ℝ (Fin 2)}
    {u₁ u₂ : F → EuclideanSpace ℝ (Fin 2)} {u₁' u₂' : F →L[ℝ] EuclideanSpace ℝ (Fin 2)} {x : F}
    (hu₁ : HasFDerivAt u₁ u₁' x) (hu₂ : HasFDerivAt u₂ u₂' x)
    (hX₀ : X₁₀ ≠ X₂₀) (hne : deformedNodePos X₁₀ (u₁ x) ≠ deformedNodePos X₂₀ (u₂ x)) :
    HasFDerivAt (fun y ↦ barAxialStress E X₁₀ X₂₀ (u₁ y) (u₂ y))
      ((E / ‖X₁₀ - X₂₀‖) •
        ((deformedBarLength X₁₀ X₂₀ (u₁ x) (u₂ x))⁻¹ •
          (innerSL ℝ (deformedNodePos X₁₀ (u₁ x) - deformedNodePos X₂₀ (u₂ x))).comp
            (u₁' - u₂'))) x := by
  have hL := hasFDerivAt_deformedBarLength hu₁ hu₂ hne
  have hL₀ : ‖X₁₀ - X₂₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hX₀)
  have hrew : (fun y ↦ barAxialStress E X₁₀ X₂₀ (u₁ y) (u₂ y)) =
      fun y ↦ (E / ‖X₁₀ - X₂₀‖) * deformedBarLength X₁₀ X₂₀ (u₁ y) (u₂ y) - E := by
    ext y; rw [barAxialStress_def, barAxialStrain_def]; field_simp [hL₀]
  rw [hrew]; simpa using (hL.const_mul (E / ‖X₁₀ - X₂₀‖)).sub_const E

/-- Sensitivity of bar normal stress: $\mathrm{D}\sigma = (E / L_0)\,\mathrm{D}L$. -/
theorem fderiv_barAxialStress (E : ℝ) {X₁₀ X₂₀ : EuclideanSpace ℝ (Fin 2)}
    {u₁ u₂ : F → EuclideanSpace ℝ (Fin 2)} {x dir : F}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hX₀ : X₁₀ ≠ X₂₀) (hne : deformedNodePos X₁₀ (u₁ x) ≠ deformedNodePos X₂₀ (u₂ x)) :
    fderiv ℝ (fun y ↦ barAxialStress E X₁₀ X₂₀ (u₁ y) (u₂ y)) x dir =
      (E / ‖X₁₀ - X₂₀‖) * fderiv ℝ (fun y ↦ deformedBarLength X₁₀ X₂₀ (u₁ y) (u₂ y)) x dir := by
  rw [(hasFDerivAt_barAxialStress E hu₁.hasFDerivAt hu₂.hasFDerivAt hX₀ hne).fderiv,
    (hasFDerivAt_deformedBarLength hu₁.hasFDerivAt hu₂.hasFDerivAt hne).fderiv,
    smul_apply, smul_eq_mul]

/-- Partial derivative of bar normal stress with respect to design coordinate $x_i$. -/
theorem fderiv_barAxialStress_single {n : ℕ} (E : ℝ) {X₁₀ X₂₀ : EuclideanSpace ℝ (Fin 2)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n)
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hX₀ : X₁₀ ≠ X₂₀) (hne : deformedNodePos X₁₀ (u₁ x) ≠ deformedNodePos X₂₀ (u₂ x)) :
    fderiv ℝ (fun y ↦ barAxialStress E X₁₀ X₂₀ (u₁ y) (u₂ y)) x (EuclideanSpace.single i 1) =
      (E / ‖X₁₀ - X₂₀‖) *
        (⟪deformedNodePos X₁₀ (u₁ x) - deformedNodePos X₂₀ (u₂ x),
          fderiv ℝ u₁ x (EuclideanSpace.single i 1) -
            fderiv ℝ u₂ x (EuclideanSpace.single i 1)⟫_ℝ /
          deformedBarLength X₁₀ X₂₀ (u₁ x) (u₂ x)) := by
  rw [fderiv_barAxialStress E hu₁ hu₂ hX₀ hne, fderiv_deformedBarLength_single i hu₁ hu₂ hne]

/-- Fréchet derivative of `trussBarBucklingStress E b` at `x : EuclideanSpace ℝ (Fin 7)`. -/
theorem hasFDerivAt_trussBarBucklingStress (E : ℝ) (b : Fin 13) (x : EuclideanSpace ℝ (Fin 7)) :
    HasFDerivAt (trussBarBucklingStress E b)
      (((Real.pi ^ 2 * E / (8 * trussInitialLength b ^ 2)) * trussBarDiamVec x b) •
        EuclideanSpace.proj (𝕜 := ℝ) (trussBarGroup b)) x := by
  change HasFDerivAt (fun y ↦ trussBarBucklingStress E b y) _ x
  simp only [trussBarBucklingStress_def, eulerBucklingStress_def]
  have hd := hasFDerivAt_trussBarDiamVec x b
  have hmul := (hd.fun_mul hd).const_mul (Real.pi ^ 2 * E / (16 * trussInitialLength b ^ 2))
  have heq : (fun y : EuclideanSpace ℝ (Fin 7) ↦
      (Real.pi ^ 2 * E / (16 * trussInitialLength b ^ 2)) *
        (trussBarDiamVec y b * trussBarDiamVec y b)) =
      fun y ↦ (Real.pi ^ 2 * E / (16 * trussInitialLength b ^ 2)) * (trussBarDiamVec y b) ^ 2 := by
    ext y; ring
  rw [heq] at hmul; refine hmul.congr_fderiv ?_; ext v
  simp only [smul_apply, add_apply, smul_eq_mul]; ring

/-- Repaired partial derivative of bar Euler buckling stress with respect to $x_i$, including the
size-group linking factor $L_{bi}$. -/
theorem partialDeriv_trussBarBucklingStress (E : ℝ) (b : Fin 13)
    (x : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    fderiv ℝ (trussBarBucklingStress E b) x (EuclideanSpace.single i 1) =
      (Real.pi ^ 2 * E / (8 * trussInitialLength b ^ 2)) *
        trussBarDiamVec x b * trussLinkingMatrix b i := by
  rw [(hasFDerivAt_trussBarBucklingStress E b x).fderiv, smul_apply, smul_eq_mul]
  change _ * (EuclideanSpace.single i (1 : ℝ)) (trussBarGroup b) = _
  simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]

/-- Counterexample on the paper's exact physical parameters (`E = trussYoungModulus`, feasible
initial design `trussInitialDesign`, bar `b = 0`, variable `i = 1`): because `L_{0,1} = 0`, the
partial derivative vanishes, refuting the unlinked expression `(π² E / (8 L₀²)) D₀(x)`. -/
theorem trussBarBucklingStress_paper_formula_counterexample :
    (∀ j : Fin 7, trussXMin ≤ trussInitialDesign j ∧ trussInitialDesign j ≤ trussXMax) ∧
      fderiv ℝ (trussBarBucklingStress trussYoungModulus 0) trussInitialDesign
          (EuclideanSpace.single 1 1) ≠
        (Real.pi ^ 2 * trussYoungModulus / (8 * trussInitialLength 0 ^ 2)) *
          trussBarDiamVec trussInitialDesign 0 := by
  refine ⟨trussInitialDesign_mem_box, ?_⟩; rw [partialDeriv_trussBarBucklingStress]
  have hlink : trussLinkingMatrix 0 1 = 0 := by simp [trussLinkingMatrix_def, trussBarGroup_def]
  rw [hlink, mul_zero]
  have hpi := Real.pi_pos; have hE := trussYoungModulus_pos; have hL := trussInitialLength_pos 0
  have hD : 0 < trussBarDiamVec trussInitialDesign 0 := by simp; norm_num
  exact (show 0 < (Real.pi ^ 2 * trussYoungModulus / (8 * trussInitialLength 0 ^ 2)) *
    trussBarDiamVec trussInitialDesign 0 by positivity).ne

/-- Fréchet derivative of `y ↦ trussBucklingCon (σ y) (σBuck y)` when `σBuck x ≠ 0`. -/
theorem hasFDerivAt_trussBucklingCon {σ σBuck : F → ℝ} {σ' σBuck' : F →L[ℝ] ℝ} {x : F}
    (hσ : HasFDerivAt σ σ' x) (hBuck : HasFDerivAt σBuck σBuck' x) (hnz : σBuck x ≠ 0) :
    HasFDerivAt (fun y ↦ trussBucklingCon (σ y) (σBuck y))
      (((σBuck x) ^ 2)⁻¹ • (σ x • σBuck' - σBuck x • σ')) x := by
  have hdiv := hσ.fun_mul ((hasDerivAt_inv hnz).comp_hasFDerivAt x hBuck)
  have heq : (fun y ↦ trussBucklingCon (σ y) (σBuck y)) = fun y ↦ -1 - σ y * (σBuck y)⁻¹ := by
    ext y; simp [trussBucklingCon_def, div_eq_mul_inv]
  rw [heq]; refine ((hasFDerivAt_const (-1 : ℝ) x).fun_sub hdiv).congr_fderiv ?_; ext v
  simp only [sub_apply, smul_apply, add_apply, zero_apply, Function.comp_apply, smul_eq_mul]
  field_simp [hnz]; ring

/-- Quotient-rule sensitivity of the normalized buckling constraint `trussBucklingCon`. -/
theorem fderiv_trussBucklingCon {σ σBuck : F → ℝ} {x dir : F}
    (hσ : DifferentiableAt ℝ σ x) (hBuck : DifferentiableAt ℝ σBuck x) (hnz : σBuck x ≠ 0) :
    fderiv ℝ (fun y ↦ trussBucklingCon (σ y) (σBuck y)) x dir =
      (σ x * fderiv ℝ σBuck x dir - fderiv ℝ σ x dir * σBuck x) / (σBuck x) ^ 2 := by
  rw [(hasFDerivAt_trussBucklingCon hσ.hasFDerivAt hBuck.hasFDerivAt hnz).fderiv]
  simp only [smul_apply, sub_apply, smul_eq_mul]; ring

/-- Partial derivative of `trussBucklingCon` with respect to coordinate $x_i$. -/
theorem fderiv_trussBucklingCon_single {n : ℕ} {σ σBuck : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n)
    (hσ : DifferentiableAt ℝ σ x) (hBuck : DifferentiableAt ℝ σBuck x) (hnz : σBuck x ≠ 0) :
    fderiv ℝ (fun y ↦ trussBucklingCon (σ y) (σBuck y)) x (EuclideanSpace.single i 1) =
      (σ x * fderiv ℝ σBuck x (EuclideanSpace.single i 1) -
        fderiv ℝ σ x (EuclideanSpace.single i 1) * σBuck x) / (σBuck x) ^ 2 :=
  fderiv_trussBucklingCon hσ hBuck hnz

end Sensitivities

/-! ### 4. Euler–Bernoulli Beam Matrices, Derivatives, and Global 15-DOF Assembly -/

/-- Consistent $6 \times 6$ local mass matrix $\mathbf{M}_e(x)$ of a 2D circular Euler–Bernoulli
beam element ($A(x) = \pi x^2 / 4$). -/
noncomputable def eulerBernoulliMassMatrix (ρ l x : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let c := ρ * (Real.pi * x ^ 2 / 4) * l / 420
  Matrix.of fun a b ↦ c * match a.1, b.1 with
    | 0, 0 | 3, 3 => 140 | 0, 3 | 3, 0 => 70
    | 1, 1 | 4, 4 => 156 | 1, 4 | 4, 1 => 54
    | 1, 2 | 2, 1 => 22 * l | 4, 5 | 5, 4 => -22 * l
    | 1, 5 | 5, 1 => -13 * l | 2, 4 | 4, 2 => 13 * l
    | 2, 2 | 5, 5 => 4 * l ^ 2 | 2, 5 | 5, 2 => -3 * l ^ 2 | _, _ => 0

theorem eulerBernoulliMassMatrix_def (ρ l x : ℝ) :
    eulerBernoulliMassMatrix ρ l x =
      let c := ρ * (Real.pi * x ^ 2 / 4) * l / 420
      Matrix.of fun a b ↦ c * match a.1, b.1 with
        | 0, 0 | 3, 3 => 140 | 0, 3 | 3, 0 => 70
        | 1, 1 | 4, 4 => 156 | 1, 4 | 4, 1 => 54
        | 1, 2 | 2, 1 => 22 * l | 4, 5 | 5, 4 => -22 * l
        | 1, 5 | 5, 1 => -13 * l | 2, 4 | 4, 2 => 13 * l
        | 2, 2 | 5, 5 => 4 * l ^ 2 | 2, 5 | 5, 2 => -3 * l ^ 2 | _, _ => 0 := by
  delta eulerBernoulliMassMatrix; rfl

/-- Local $6 \times 6$ stiffness matrix $\mathbf{K}_e(x)$ of a 2D circular Euler–Bernoulli beam
element ($A(x) = \pi x^2 / 4$, $I(x) = \pi x^4 / 64$). -/
noncomputable def eulerBernoulliStiffnessMatrix (E l x : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let A := Real.pi * x ^ 2 / 4; let I := Real.pi * x ^ 4 / 64
  Matrix.of fun a b ↦ (E / (8 * l ^ 3)) * match a.1, b.1 with
    | 0, 0 | 3, 3 => 8 * A * l ^ 2 | 0, 3 | 3, 0 => -8 * A * l ^ 2
    | 1, 1 | 4, 4 => 96 * I | 1, 4 | 4, 1 => -96 * I
    | 1, 2 | 2, 1 | 1, 5 | 5, 1 => 48 * I * l
    | 2, 4 | 4, 2 | 4, 5 | 5, 4 => -48 * I * l
    | 2, 2 | 5, 5 => 32 * I * l ^ 2 | 2, 5 | 5, 2 => 16 * I * l ^ 2 | _, _ => 0

theorem eulerBernoulliStiffnessMatrix_def (E l x : ℝ) :
    eulerBernoulliStiffnessMatrix E l x =
      let A := Real.pi * x ^ 2 / 4; let I := Real.pi * x ^ 4 / 64
      Matrix.of fun a b ↦ (E / (8 * l ^ 3)) * match a.1, b.1 with
        | 0, 0 | 3, 3 => 8 * A * l ^ 2 | 0, 3 | 3, 0 => -8 * A * l ^ 2
        | 1, 1 | 4, 4 => 96 * I | 1, 4 | 4, 1 => -96 * I
        | 1, 2 | 2, 1 | 1, 5 | 5, 1 => 48 * I * l
        | 2, 4 | 4, 2 | 4, 5 | 5, 4 => -48 * I * l
        | 2, 2 | 5, 5 => 32 * I * l ^ 2 | 2, 5 | 5, 2 => 16 * I * l ^ 2 | _, _ => 0 := by
  delta eulerBernoulliStiffnessMatrix; rfl

/-- Symmetry of the $6 \times 6$ consistent Euler–Bernoulli mass matrix. -/
theorem isSymm_eulerBernoulliMassMatrix (ρ l x : ℝ) :
    (eulerBernoulliMassMatrix ρ l x).IsSymm := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [eulerBernoulliMassMatrix_def]

/-- Symmetry of the $6 \times 6$ Euler–Bernoulli stiffness matrix. -/
theorem isSymm_eulerBernoulliStiffnessMatrix (E l x : ℝ) :
    (eulerBernoulliStiffnessMatrix E l x).IsSymm := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [eulerBernoulliStiffnessMatrix_def]

private lemma quadForm_eulerBernoulliMassMatrix (ρ l x : ℝ) (v : Fin 6 → ℝ) :
    v ⬝ᵥ (eulerBernoulliMassMatrix ρ l x *ᵥ v) =
      (ρ * (Real.pi * x ^ 2 / 4) * l / 420) *
        (70 * (v 0 + v 3) ^ 2 + 70 * v 0 ^ 2 + 70 * v 3 ^ 2 + (35 / 2) * (v 1 + v 4) ^ 2 +
          (7 / 2) * (l * (v 2 - v 5) + 5 * (v 1 + v 4)) ^ 2 + (21 / 2) * (v 1 - v 4) ^ 2 +
          (1 / 2) * (l * (v 2 + v 5) + 9 * (v 1 - v 4)) ^ 2) := by
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_six, eulerBernoulliMassMatrix_def,
    Matrix.of_apply]
  ring

private lemma quadForm_eulerBernoulliStiffnessMatrix (E l x : ℝ) (v : Fin 6 → ℝ) :
    v ⬝ᵥ (eulerBernoulliStiffnessMatrix E l x *ᵥ v) =
      (E / (8 * l ^ 3)) *
        (8 * (Real.pi * x ^ 2 / 4) * l ^ 2 * (v 0 - v 3) ^ 2 + 8 * (Real.pi * x ^ 4 / 64) *
          (3 * (2 * (v 1 - v 4) + l * (v 2 + v 5)) ^ 2 + l ^ 2 * (v 2 - v 5) ^ 2)) := by
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_six, eulerBernoulliStiffnessMatrix_def,
    Matrix.of_apply]
  ring

/-- Strict positive-definiteness of `eulerBernoulliMassMatrix ρ l x` when `0 < ρ, 0 < l, 0 < x`. -/
theorem posDef_eulerBernoulliMassMatrix {ρ l x : ℝ} (hρ : 0 < ρ) (hl : 0 < l) (hx : 0 < x) :
    (eulerBernoulliMassMatrix ρ l x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_eulerBernoulliMassMatrix ρ l x, fun v hv ↦ ?_⟩
  simp only [star_trivial, quadForm_eulerBernoulliMassMatrix]
  have hpi := Real.pi_pos; have hc : 0 < ρ * (Real.pi * x ^ 2 / 4) * l / 420 := by positivity
  have hn1 := sq_nonneg (v 0 + v 3); have hn2 := sq_nonneg (v 0); have hn3 := sq_nonneg (v 3)
  have hn4 := sq_nonneg (v 1 + v 4); have hn5 := sq_nonneg (l * (v 2 - v 5) + 5 * (v 1 + v 4))
  have hn6 := sq_nonneg (v 1 - v 4); have hn7 := sq_nonneg (l * (v 2 + v 5) + 9 * (v 1 - v 4))
  by_contra! hle
  have hsum := nonpos_of_mul_nonpos_right hle hc
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith : v 0 ^ 2 = 0)
  have hv3 : v 3 = 0 := sq_eq_zero_iff.mp (by linarith : v 3 ^ 2 = 0)
  have hv14p : v 1 + v 4 = 0 := sq_eq_zero_iff.mp (by linarith : (v 1 + v 4) ^ 2 = 0)
  have hv14m : v 1 - v 4 = 0 := sq_eq_zero_iff.mp (by linarith : (v 1 - v 4) ^ 2 = 0)
  have hv1 : v 1 = 0 := by linarith
  have hv4 : v 4 = 0 := by linarith
  have hl25m : l * (v 2 - v 5) = 0 := by
    have := sq_eq_zero_iff.mp (by linarith : (l * (v 2 - v 5) + 5 * (v 1 + v 4)) ^ 2 = 0); linarith
  have hl25p : l * (v 2 + v 5) = 0 := by
    have := sq_eq_zero_iff.mp (by linarith : (l * (v 2 + v 5) + 9 * (v 1 - v 4)) ^ 2 = 0); linarith
  have hv25m := (mul_eq_zero.mp hl25m).resolve_left hl.ne'
  have hv25p := (mul_eq_zero.mp hl25p).resolve_left hl.ne'
  have hv2 : v 2 = 0 := by linarith
  have hv5 : v 5 = 0 := by linarith
  apply hv; ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3, hv4, hv5]

/-- Positive-semidefiniteness of `eulerBernoulliStiffnessMatrix E l x` for `0 ≤ E` and `0 < l`. -/
theorem posSemidef_eulerBernoulliStiffnessMatrix {E l : ℝ} (hE : 0 ≤ E) (hl : 0 < l) (x : ℝ) :
    (eulerBernoulliStiffnessMatrix E l x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_eulerBernoulliStiffnessMatrix E l x, fun v ↦ ?_⟩
  simp only [star_trivial, quadForm_eulerBernoulliStiffnessMatrix]; have := Real.pi_pos; positivity

/-- Exact 3D rigid-body kernel of `eulerBernoulliStiffnessMatrix E l x` (`0 < E, 0 < l, 0 < x`):
strain energy vanishes iff `v 3 = v 0`, `v 4 = v 1 + l * v 2`, and `v 5 = v 2`. -/
theorem dotProduct_mulVec_eulerBernoulliStiffnessMatrix_eq_zero_iff {E l x : ℝ}
    (hE : 0 < E) (hl : 0 < l) (hx : 0 < x) (v : Fin 6 → ℝ) :
    v ⬝ᵥ (eulerBernoulliStiffnessMatrix E l x *ᵥ v) = 0 ↔
      v 3 = v 0 ∧ v 4 = v 1 + l * v 2 ∧ v 5 = v 2 := by
  rw [quadForm_eulerBernoulliStiffnessMatrix]
  have hpi := Real.pi_pos; have hc : 0 < E / (8 * l ^ 3) := by positivity
  have hA : 0 < 8 * (Real.pi * x ^ 2 / 4) * l ^ 2 := by positivity
  have hI : 0 < 8 * (Real.pi * x ^ 4 / 64) := by positivity
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hinner := (mul_eq_zero.mp h).resolve_left hc.ne'
    have ht1 : 0 ≤ 8 * (Real.pi * x ^ 2 / 4) * l ^ 2 * (v 0 - v 3) ^ 2 := by positivity
    have ht2 : 0 ≤ 8 * (Real.pi * x ^ 4 / 64) *
        (3 * (2 * (v 1 - v 4) + l * (v 2 + v 5)) ^ 2 + l ^ 2 * (v 2 - v 5) ^ 2) := by positivity
    have hax0 : 8 * (Real.pi * x ^ 2 / 4) * l ^ 2 * (v 0 - v 3) ^ 2 = 0 := by linarith
    have hbend0 : 3 * (2 * (v 1 - v 4) + l * (v 2 + v 5)) ^ 2 + l ^ 2 * (v 2 - v 5) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hI.ne'
    have hv03 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hax0).resolve_left hA.ne')
    have hb1n := sq_nonneg (2 * (v 1 - v 4) + l * (v 2 + v 5))
    have hb2n : 0 ≤ l ^ 2 * (v 2 - v 5) ^ 2 := by positivity
    have hv25 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : l ^ 2 * (v 2 - v 5) ^ 2 = 0)).resolve_left
        (pow_ne_zero 2 hl.ne'))
    have hv14 := sq_eq_zero_iff.mp (by linarith : (2 * (v 1 - v 4) + l * (v 2 + v 5)) ^ 2 = 0)
    have h52 : v 5 = v 2 := by linarith
    exact ⟨by linarith, by rw [h52] at hv14; linarith, h52⟩
  · rintro ⟨h30, h41, h52⟩
    have h1 : v 0 - v 3 = 0 := by linarith
    have h2 : 2 * (v 1 - v 4) + l * (v 2 + v 5) = 0 := by rw [h41, h52]; ring
    have h3 : v 2 - v 5 = 0 := by linarith
    simp [h1, h2, h3]

/-- Clamped-end strict positivity (`v 0 = 0`, `v 1 = 0`, `v 2 = 0`, `v ≠ 0`) of `K_e`. -/
theorem dotProduct_mulVec_eulerBernoulliStiffnessMatrix_pos_of_clamped {E l x : ℝ}
    (hE : 0 < E) (hl : 0 < l) (hx : 0 < x) {v : Fin 6 → ℝ}
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hv2 : v 2 = 0) (hv : v ≠ 0) :
    0 < v ⬝ᵥ (eulerBernoulliStiffnessMatrix E l x *ᵥ v) := by
  have hpsd := posSemidef_eulerBernoulliStiffnessMatrix hE.le hl x
  have hnonneg : 0 ≤ v ⬝ᵥ (eulerBernoulliStiffnessMatrix E l x *ᵥ v) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v; rwa [star_trivial] at h
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hv ?_
  obtain ⟨h30, h41, h52⟩ :=
    (dotProduct_mulVec_eulerBernoulliStiffnessMatrix_eq_zero_iff hE hl hx v).mp hzero.symm
  ext i; fin_cases i <;> simp [hv0, hv1, hv2, h30, h41, h52]

/-- Repaired $6 \times 6$ element mass-matrix derivative $\partial \mathbf{M}_e(x) / \partial x$
with halved odd entries `-(13/2)*l`, `(13/2)*l`, and `-(3/2)*l^2`. -/
noncomputable def eulerBernoulliMassMatrixDeriv (ρ l x : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let c := Real.pi * ρ * l * x / 420
  Matrix.of fun a b ↦ c * match a.1, b.1 with
    | 0, 0 | 3, 3 => 70 | 0, 3 | 3, 0 => 35
    | 1, 1 | 4, 4 => 78 | 1, 4 | 4, 1 => 27
    | 1, 2 | 2, 1 => 11 * l | 4, 5 | 5, 4 => -11 * l
    | 1, 5 | 5, 1 => -(13 / 2) * l | 2, 4 | 4, 2 => (13 / 2) * l
    | 2, 2 | 5, 5 => 2 * l ^ 2 | 2, 5 | 5, 2 => -(3 / 2) * l ^ 2 | _, _ => 0

theorem eulerBernoulliMassMatrixDeriv_def (ρ l x : ℝ) :
    eulerBernoulliMassMatrixDeriv ρ l x =
      let c := Real.pi * ρ * l * x / 420
      Matrix.of fun a b ↦ c * match a.1, b.1 with
        | 0, 0 | 3, 3 => 70 | 0, 3 | 3, 0 => 35
        | 1, 1 | 4, 4 => 78 | 1, 4 | 4, 1 => 27
        | 1, 2 | 2, 1 => 11 * l | 4, 5 | 5, 4 => -11 * l
        | 1, 5 | 5, 1 => -(13 / 2) * l | 2, 4 | 4, 2 => (13 / 2) * l
        | 2, 2 | 5, 5 => 2 * l ^ 2 | 2, 5 | 5, 2 => -(3 / 2) * l ^ 2 | _, _ => 0 := by
  delta eulerBernoulliMassMatrixDeriv; rfl

/-- Exact printed $6 \times 6$ matrix from `\label{eq:diff_mass_mat_example3}` in
`arXiv:2508.07222v1` (with unhalved odd entries `-13 * l`, `13 * l`, `-3 * l ^ 2`). -/
noncomputable def paperPrintedMassMatrixDeriv (ρ l x : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let c := Real.pi * ρ * l * x / 420
  Matrix.of fun a b ↦ c * match a.1, b.1 with
    | 0, 0 | 3, 3 => 70 | 0, 3 | 3, 0 => 35
    | 1, 1 | 4, 4 => 78 | 1, 4 | 4, 1 => 27
    | 1, 2 | 2, 1 => 11 * l | 4, 5 | 5, 4 => -11 * l
    | 1, 5 | 5, 1 => -13 * l | 2, 4 | 4, 2 => 13 * l
    | 2, 2 | 5, 5 => 2 * l ^ 2 | 2, 5 | 5, 2 => -3 * l ^ 2 | _, _ => 0

theorem paperPrintedMassMatrixDeriv_def (ρ l x : ℝ) :
    paperPrintedMassMatrixDeriv ρ l x =
      let c := Real.pi * ρ * l * x / 420
      Matrix.of fun a b ↦ c * match a.1, b.1 with
        | 0, 0 | 3, 3 => 70 | 0, 3 | 3, 0 => 35
        | 1, 1 | 4, 4 => 78 | 1, 4 | 4, 1 => 27
        | 1, 2 | 2, 1 => 11 * l | 4, 5 | 5, 4 => -11 * l
        | 1, 5 | 5, 1 => -13 * l | 2, 4 | 4, 2 => 13 * l
        | 2, 2 | 5, 5 => 2 * l ^ 2 | 2, 5 | 5, 2 => -3 * l ^ 2 | _, _ => 0 := by
  delta paperPrintedMassMatrixDeriv; rfl

private noncomputable def massEntryCoeff (l : ℝ) (a b : Fin 6) : ℝ := match a.1, b.1 with
  | 0, 0 | 3, 3 => 70 | 0, 3 | 3, 0 => 35
  | 1, 1 | 4, 4 => 78 | 1, 4 | 4, 1 => 27
  | 1, 2 | 2, 1 => 11 * l | 4, 5 | 5, 4 => -11 * l
  | 1, 5 | 5, 1 => -(13 / 2) * l | 2, 4 | 4, 2 => (13 / 2) * l
  | 2, 2 | 5, 5 => 2 * l ^ 2 | 2, 5 | 5, 2 => -(3 / 2) * l ^ 2 | _, _ => 0

private lemma eulerBernoulliMassMatrix_eq_sq (ρ l y : ℝ) (a b : Fin 6) :
    eulerBernoulliMassMatrix ρ l y a b =
      ((Real.pi * ρ * l / 840) * massEntryCoeff l a b) * y ^ 2 := by
  rw [eulerBernoulliMassMatrix_def, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> norm_num [massEntryCoeff] <;> ring

private lemma eulerBernoulliMassMatrixDeriv_eq_mul (ρ l x : ℝ) (a b : Fin 6) :
    eulerBernoulliMassMatrixDeriv ρ l x a b =
      ((Real.pi * ρ * l / 420) * massEntryCoeff l a b) * x := by
  rw [eulerBernoulliMassMatrixDeriv_def, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> norm_num [massEntryCoeff] <;> ring

/-- Entrywise derivative of `eulerBernoulliMassMatrix` equals `eulerBernoulliMassMatrixDeriv`. -/
theorem hasDerivAt_eulerBernoulliMassMatrix (ρ l x : ℝ) (a b : Fin 6) :
    HasDerivAt (fun y ↦ eulerBernoulliMassMatrix ρ l y a b)
      (eulerBernoulliMassMatrixDeriv ρ l x a b) x := by
  simp_rw [eulerBernoulliMassMatrix_eq_sq, eulerBernoulliMassMatrixDeriv_eq_mul]
  exact ((hasDerivAt_pow 2 x).const_mul _).congr_deriv (by ring)

/-- Counterexample on the paper's exact parameters (`ρ = trussDensity`, `l = trussInitialLength 0`,
`x = 0.5`) at entry `(1, 5)` showing `deriv M_e ≠ paperPrintedMassMatrixDeriv`. -/
theorem eulerBernoulliMassMatrix_paper_formula_counterexample :
    deriv (fun y ↦ eulerBernoulliMassMatrix trussDensity (trussInitialLength 0) y 1 5) 0.5 ≠
      paperPrintedMassMatrixDeriv trussDensity (trussInitialLength 0) 0.5 1 5 := by
  rw [(hasDerivAt_eulerBernoulliMassMatrix trussDensity (trussInitialLength 0) 0.5 1 5).deriv]
  change (Real.pi * trussDensity * trussInitialLength 0 * 0.5 / 420) *
      (-(13 / 2) * trussInitialLength 0) ≠
    (Real.pi * trussDensity * trussInitialLength 0 * 0.5 / 420) * (-13 * trussInitialLength 0)
  intro h
  have hpi := Real.pi_pos; have hρ := trussDensity_pos; have hl := trussInitialLength_pos 0
  have hpos : 0 < (Real.pi * trussDensity * trussInitialLength 0 * 0.5 / 420) *
      ((13 / 2) * trussInitialLength 0) := by positivity
  linarith

/-- Element stiffness-matrix derivative $\partial \mathbf{K}_e(x) / \partial x$. -/
noncomputable def eulerBernoulliStiffnessMatrixDeriv (E l x : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun a b ↦ (Real.pi * E / (8 * l ^ 3)) * match a.1, b.1 with
    | 0, 0 | 3, 3 => 4 * x * l ^ 2 | 0, 3 | 3, 0 => -4 * x * l ^ 2
    | 1, 1 | 4, 4 => 6 * x ^ 3 | 1, 4 | 4, 1 => -6 * x ^ 3
    | 1, 2 | 2, 1 | 1, 5 | 5, 1 => 3 * x ^ 3 * l
    | 2, 4 | 4, 2 | 4, 5 | 5, 4 => -3 * x ^ 3 * l
    | 2, 2 | 5, 5 => 2 * x ^ 3 * l ^ 2 | 2, 5 | 5, 2 => x ^ 3 * l ^ 2 | _, _ => 0

theorem eulerBernoulliStiffnessMatrixDeriv_def (E l x : ℝ) :
    eulerBernoulliStiffnessMatrixDeriv E l x =
      Matrix.of fun a b ↦ (Real.pi * E / (8 * l ^ 3)) * match a.1, b.1 with
        | 0, 0 | 3, 3 => 4 * x * l ^ 2 | 0, 3 | 3, 0 => -4 * x * l ^ 2
        | 1, 1 | 4, 4 => 6 * x ^ 3 | 1, 4 | 4, 1 => -6 * x ^ 3
        | 1, 2 | 2, 1 | 1, 5 | 5, 1 => 3 * x ^ 3 * l
        | 2, 4 | 4, 2 | 4, 5 | 5, 4 => -3 * x ^ 3 * l
        | 2, 2 | 5, 5 => 2 * x ^ 3 * l ^ 2 | 2, 5 | 5, 2 => x ^ 3 * l ^ 2 | _, _ => 0 := by
  delta eulerBernoulliStiffnessMatrixDeriv; rfl

private noncomputable def stiffCoeff2 (l : ℝ) (a b : Fin 6) : ℝ := match a.1, b.1 with
  | 0, 0 | 3, 3 => 2 * l ^ 2 | 0, 3 | 3, 0 => -2 * l ^ 2 | _, _ => 0

private noncomputable def stiffCoeff4 (l : ℝ) (a b : Fin 6) : ℝ := match a.1, b.1 with
  | 1, 1 | 4, 4 => 3 / 2 | 1, 4 | 4, 1 => -(3 / 2)
  | 1, 2 | 2, 1 | 1, 5 | 5, 1 => (3 / 4) * l
  | 2, 4 | 4, 2 | 4, 5 | 5, 4 => -(3 / 4) * l
  | 2, 2 | 5, 5 => (1 / 2) * l ^ 2 | 2, 5 | 5, 2 => (1 / 4) * l ^ 2 | _, _ => 0

private lemma eulerBernoulliStiffnessMatrix_eq_poly (E l y : ℝ) (a b : Fin 6) :
    eulerBernoulliStiffnessMatrix E l y a b =
      (E / (8 * l ^ 3)) *
        (Real.pi * stiffCoeff2 l a b * y ^ 2 + Real.pi * stiffCoeff4 l a b * y ^ 4) := by
  rw [eulerBernoulliStiffnessMatrix_def, Matrix.of_apply]; congr 1
  fin_cases a <;> fin_cases b <;> norm_num [stiffCoeff2, stiffCoeff4] <;> ring

private lemma eulerBernoulliStiffnessMatrixDeriv_eq_poly (E l x : ℝ) (a b : Fin 6) :
    eulerBernoulliStiffnessMatrixDeriv E l x a b =
      (E / (8 * l ^ 3)) *
        (Real.pi * stiffCoeff2 l a b * (2 * x) + Real.pi * stiffCoeff4 l a b * (4 * x ^ 3)) := by
  have hp : Real.pi * E / (8 * l ^ 3) = (E / (8 * l ^ 3)) * Real.pi := by ring
  rw [eulerBernoulliStiffnessMatrixDeriv_def, Matrix.of_apply, hp, mul_assoc]; congr 1
  fin_cases a <;> fin_cases b <;> norm_num [stiffCoeff2, stiffCoeff4] <;> ring

/-- Entrywise derivative of `eulerBernoulliStiffnessMatrix` matches
`eulerBernoulliStiffnessMatrixDeriv`. -/
theorem hasDerivAt_eulerBernoulliStiffnessMatrix (E l x : ℝ) (a b : Fin 6) :
    HasDerivAt (fun y ↦ eulerBernoulliStiffnessMatrix E l y a b)
      (eulerBernoulliStiffnessMatrixDeriv E l x a b) x := by
  simp_rw [eulerBernoulliStiffnessMatrix_eq_poly, eulerBernoulliStiffnessMatrixDeriv_eq_poly]
  have h2 := (hasDerivAt_pow 2 x).const_mul (Real.pi * stiffCoeff2 l a b)
  have h4 := (hasDerivAt_pow 4 x).const_mul (Real.pi * stiffCoeff4 l a b)
  exact ((h2.add h4).const_mul (E / (8 * l ^ 3))).congr_deriv (by ring)

/-- Direction cosine $\cos\theta_b = (X_{b2,x} - X_{b1,x}) / L_{b,0}$ of bar `b : Fin 13`. -/
noncomputable def trussBarCos (b : Fin 13) : ℝ :=
  (trussNodeCoord (trussBarNodes b).2 0 - trussNodeCoord (trussBarNodes b).1 0) /
    trussInitialLength b
theorem trussBarCos_def (b : Fin 13) :
    trussBarCos b =
      (trussNodeCoord (trussBarNodes b).2 0 - trussNodeCoord (trussBarNodes b).1 0) /
        trussInitialLength b := by delta trussBarCos; rfl

/-- Direction sine $\sin\theta_b = (X_{b2,y} - X_{b1,y}) / L_{b,0}$ of bar `b : Fin 13`. -/
noncomputable def trussBarSin (b : Fin 13) : ℝ :=
  (trussNodeCoord (trussBarNodes b).2 1 - trussNodeCoord (trussBarNodes b).1 1) /
    trussInitialLength b
theorem trussBarSin_def (b : Fin 13) :
    trussBarSin b =
      (trussNodeCoord (trussBarNodes b).2 1 - trussNodeCoord (trussBarNodes b).1 1) /
        trussInitialLength b := by delta trussBarSin; rfl

/-- Unit-circle identity $\cos^2\theta_b + \sin^2\theta_b = 1$ for every bar `b : Fin 13`. -/
theorem trussBarCos_sq_add_sin_sq (b : Fin 13) :
    trussBarCos b ^ 2 + trussBarSin b ^ 2 = 1 := by
  rw [trussBarCos_def, trussBarSin_def]; have hL := trussInitialLength_ne_zero b
  have hsq : trussInitialLength b ^ 2 =
      (trussNodeCoord (trussBarNodes b).2 0 - trussNodeCoord (trussBarNodes b).1 0) ^ 2 +
        (trussNodeCoord (trussBarNodes b).2 1 - trussNodeCoord (trussBarNodes b).1 1) ^ 2 := by
    rw [trussInitialLength_def, norm_sub_rev, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  field_simp [hL]; linarith

/-- Orthogonal $6 \times 6$ global-to-local rotation matrix $\mathbf{T}_b$ of bar `b : Fin 13`. -/
noncomputable def trussElemRotation (b : Fin 13) : Matrix (Fin 6) (Fin 6) ℝ :=
  let c := trussBarCos b; let s := trussBarSin b
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 | 3, 3 | 4, 4 => c | 0, 1 | 3, 4 => s
    | 1, 0 | 4, 3 => -s | 2, 2 | 5, 5 => 1 | _, _ => 0

theorem trussElemRotation_def (b : Fin 13) :
    trussElemRotation b =
      let c := trussBarCos b; let s := trussBarSin b
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 | 1, 1 | 3, 3 | 4, 4 => c | 0, 1 | 3, 4 => s
        | 1, 0 | 4, 3 => -s | 2, 2 | 5, 5 => 1 | _, _ => 0 := by
  delta trussElemRotation; rfl

/-- Right orthogonality $\mathbf{T}_b \mathbf{T}_b^{\mathsf{T}} = \mathbf{I}_6$. -/
theorem trussElemRotation_mul_transpose (b : Fin 13) :
    trussElemRotation b * (trussElemRotation b)ᵀ = 1 := by
  have hcs := trussBarCos_sq_add_sin_sq b; ext i j
  simp only [trussElemRotation_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_six, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Left orthogonality $\mathbf{T}_b^{\mathsf{T}} \mathbf{T}_b = \mathbf{I}_6$. -/
theorem transpose_mul_trussElemRotation (b : Fin 13) :
    (trussElemRotation b)ᵀ * trussElemRotation b = 1 := by
  have hcs := trussBarCos_sq_add_sin_sq b; ext i j
  simp only [trussElemRotation_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_six, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Element $6 \times 15$ DOF-gather matrix $\mathbf{G}_b$ (`0` on grounded nodes `0..4`, mapping
free node `5 ≤ n < 10` to global DOFs `3*(n-5), 3*(n-5)+1, 3*(n-5)+2`). -/
def trussElemGather (b : Fin 13) : Matrix (Fin 6) (Fin 15) ℝ :=
  Matrix.of fun a d ↦
    let n : Fin 10 := if a.1 < 3 then (trussBarNodes b).1 else (trussBarNodes b).2
    if n.1 < 5 then 0 else if d.1 = 3 * (n.1 - 5) + a.1 % 3 then 1 else 0

theorem trussElemGather_def (b : Fin 13) :
    trussElemGather b =
      Matrix.of fun a d ↦
        let n : Fin 10 := if a.1 < 3 then (trussBarNodes b).1 else (trussBarNodes b).2
        if n.1 < 5 then 0 else if d.1 = 3 * (n.1 - 5) + a.1 % 3 then 1 else 0 := by
  delta trussElemGather; rfl

/-- Compatibility of `trussElemGather b` with `trussNodalDispl` on translational DOFs. -/
theorem trussElemGather_mulVec_translational (b : Fin 13) (u : Fin 15 → ℝ) :
    (trussElemGather b *ᵥ u) 0 = trussNodalDispl u (trussBarNodes b).1 0 ∧
      (trussElemGather b *ᵥ u) 1 = trussNodalDispl u (trussBarNodes b).1 1 ∧
      (trussElemGather b *ᵥ u) 3 = trussNodalDispl u (trussBarNodes b).2 0 ∧
      (trussElemGather b *ᵥ u) 4 = trussNodalDispl u (trussBarNodes b).2 1 := by
  have evalNode : ∀ (n : Fin 10) (r : Fin 2),
      (∑ d : Fin 15, (if n.1 < 5 then (0 : ℝ)
        else if d.1 = 3 * (n.1 - 5) + r.1 then 1 else 0) * u d) =
        trussNodalDispl u n r := fun n r ↦ by
    by_cases hn : n.1 < 5
    · simp [trussNodalDispl_of_lt_five u hn, hn]
    · have hge : 5 ≤ n.1 := not_lt.mp hn
      let idx : Fin 15 := ⟨3 * (n.1 - 5) + r.1, by omega⟩
      have hiff : ∀ d : Fin 15, (d.1 = 3 * (n.1 - 5) + r.1) ↔ d = idx :=
        fun d ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congr_arg Fin.val h⟩
      simp only [hn, ↓reduceIte, hiff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, trussNodalDispl_of_five_le u hge]
      fin_cases r <;> rfl
  exact ⟨by simpa [trussElemGather_def, Matrix.mulVec, dotProduct] using
      evalNode (trussBarNodes b).1 0,
    by simpa [trussElemGather_def, Matrix.mulVec, dotProduct] using evalNode (trussBarNodes b).1 1,
    by simpa [trussElemGather_def, Matrix.mulVec, dotProduct] using evalNode (trussBarNodes b).2 0,
    by simpa [trussElemGather_def, Matrix.mulVec, dotProduct] using evalNode (trussBarNodes b).2 1⟩

/-- Assembled $15 \times 15$ global consistent mass matrix $\mathbf{M}(\mathbf{x})$. -/
noncomputable def trussGlobalMass (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 7)) :
    Matrix (Fin 15) (Fin 15) ℝ :=
  ∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ *
    eulerBernoulliMassMatrix ρ (trussInitialLength b) (trussBarDiamVec x b) *
    trussElemRotation b) * trussElemGather b
theorem trussGlobalMass_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 7)) :
    trussGlobalMass ρ x =
      ∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ *
        eulerBernoulliMassMatrix ρ (trussInitialLength b) (trussBarDiamVec x b) *
        trussElemRotation b) * trussElemGather b := by delta trussGlobalMass; rfl

/-- Assembled $15 \times 15$ global stiffness matrix $\mathbf{K}(\mathbf{x})$. -/
noncomputable def trussGlobalStiffness (E : ℝ) (x : EuclideanSpace ℝ (Fin 7)) :
    Matrix (Fin 15) (Fin 15) ℝ :=
  ∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ *
    eulerBernoulliStiffnessMatrix E (trussInitialLength b) (trussBarDiamVec x b) *
    trussElemRotation b) * trussElemGather b
theorem trussGlobalStiffness_def (E : ℝ) (x : EuclideanSpace ℝ (Fin 7)) :
    trussGlobalStiffness E x =
      ∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ *
        eulerBernoulliStiffnessMatrix E (trussInitialLength b) (trussBarDiamVec x b) *
        trussElemRotation b) * trussElemGather b := by delta trussGlobalStiffness; rfl

/-- Assembled $15 \times 15$ partial derivative $\partial \mathbf{M}(\mathbf{x}) / \partial x_i$
of the global mass matrix. -/
noncomputable def trussGlobalMassDeriv (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    Matrix (Fin 15) (Fin 15) ℝ :=
  ∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ * (trussLinkingMatrix b i •
    eulerBernoulliMassMatrixDeriv ρ (trussInitialLength b) (trussBarDiamVec x b)) *
    trussElemRotation b) * trussElemGather b
theorem trussGlobalMassDeriv_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    trussGlobalMassDeriv ρ x i =
      ∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ * (trussLinkingMatrix b i •
        eulerBernoulliMassMatrixDeriv ρ (trussInitialLength b) (trussBarDiamVec x b)) *
        trussElemRotation b) * trussElemGather b := by delta trussGlobalMassDeriv; rfl
theorem trussGlobalMassDeriv_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 7)) (i : Fin 7)
    (a c : Fin 15) :
    trussGlobalMassDeriv ρ x i a c =
      (∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ * (trussLinkingMatrix b i •
        eulerBernoulliMassMatrixDeriv ρ (trussInitialLength b) (trussBarDiamVec x b)) *
        trussElemRotation b) * trussElemGather b) a c := by rw [trussGlobalMassDeriv_def]

/-- Assembled $15 \times 15$ partial derivative $\partial \mathbf{K}(\mathbf{x}) / \partial x_i$
of the global stiffness matrix. -/
noncomputable def trussGlobalStiffnessDeriv (E : ℝ) (x : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    Matrix (Fin 15) (Fin 15) ℝ :=
  ∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ * (trussLinkingMatrix b i •
    eulerBernoulliStiffnessMatrixDeriv E (trussInitialLength b) (trussBarDiamVec x b)) *
    trussElemRotation b) * trussElemGather b
theorem trussGlobalStiffnessDeriv_def (E : ℝ) (x : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    trussGlobalStiffnessDeriv E x i =
      ∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ * (trussLinkingMatrix b i •
        eulerBernoulliStiffnessMatrixDeriv E (trussInitialLength b) (trussBarDiamVec x b)) *
        trussElemRotation b) * trussElemGather b := by delta trussGlobalStiffnessDeriv; rfl
theorem trussGlobalStiffnessDeriv_apply (E : ℝ) (x : EuclideanSpace ℝ (Fin 7)) (i : Fin 7)
    (a c : Fin 15) :
    trussGlobalStiffnessDeriv E x i a c =
      (∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ * (trussLinkingMatrix b i •
        eulerBernoulliStiffnessMatrixDeriv E (trussInitialLength b) (trussBarDiamVec x b)) *
        trussElemRotation b) * trussElemGather b) a c := by rw [trussGlobalStiffnessDeriv_def]

private lemma hasFDerivAt_sum_apply {ι : Type*} [Fintype ι]
    {f : ι → EuclideanSpace ℝ (Fin 7) → ℝ}
    {f' : ι → StrongDual ℝ (EuclideanSpace ℝ (Fin 7))} {x : EuclideanSpace ℝ (Fin 7)}
    (hf : ∀ i, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i : ι, f i y) (∑ i : ι, f' i) x := by
  have h : (∑ i : ι, f i) = fun y ↦ ∑ i : ι, f i y := funext fun y ↦ Finset.sum_apply y _ _
  rw [← h]; exact HasFDerivAt.sum fun i _ ↦ hf i

private lemma fderiv_assembled_entry_single
    (M : EuclideanSpace ℝ (Fin 7) → Fin 13 → Matrix (Fin 6) (Fin 6) ℝ)
    (dM : Fin 13 → Matrix (Fin 6) (Fin 6) ℝ) {x : EuclideanSpace ℝ (Fin 7)}
    (hM : ∀ b p s, HasFDerivAt (fun y ↦ M y b p s)
      (dM b p s • EuclideanSpace.proj (𝕜 := ℝ) (trussBarGroup b)) x)
    (i : Fin 7) (a c : Fin 15) :
    fderiv ℝ (fun y ↦ (∑ b : Fin 13, (trussElemGather b)ᵀ *
      ((trussElemRotation b)ᵀ * M y b * trussElemRotation b) * trussElemGather b) a c)
      x (EuclideanSpace.single i 1) =
      (∑ b : Fin 13, (trussElemGather b)ᵀ *
        ((trussElemRotation b)ᵀ * (trussLinkingMatrix b i • dM b) * trussElemRotation b) *
        trussElemGather b) a c := by
  have hproj : ∀ b : Fin 13,
      (EuclideanSpace.proj (𝕜 := ℝ) (trussBarGroup b)) (EuclideanSpace.single i 1) =
        trussLinkingMatrix b i := fun b ↦ by
    change (EuclideanSpace.single i (1 : ℝ)) (trussBarGroup b) = _
    simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
  have hfd : ∀ b : Fin 13, HasFDerivAt
      (fun y ↦ ((trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ * M y b * trussElemRotation b) *
        trussElemGather b) a c)
      (∑ r : Fin 6, trussElemGather b r c • ∑ q : Fin 6, trussElemGather b q a • ∑ s : Fin 6,
        trussElemRotation b s r • ∑ p : Fin 6,
          trussElemRotation b p q •
            (dM b p s • EuclideanSpace.proj (𝕜 := ℝ) (trussBarGroup b))) x := fun b ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine hasFDerivAt_sum_apply fun r ↦ (hasFDerivAt_sum_apply fun q ↦
      (hasFDerivAt_sum_apply fun s ↦ (hasFDerivAt_sum_apply fun p ↦
        (hM b p s).const_mul (trussElemRotation b p q)).mul_const
        (trussElemRotation b s r)).const_mul (trussElemGather b q a)).mul_const
      (trussElemGather b r c)
  simp only [Matrix.sum_apply]; rw [(hasFDerivAt_sum_apply hfd).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, hproj, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- Entrywise partial derivative of the assembled 15-DOF global mass matrix `trussGlobalMass`
with respect to design variable $x_i$. -/
theorem fderiv_trussGlobalMass_apply_single (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 7))
    (i : Fin 7) (a c : Fin 15) :
    fderiv ℝ (fun y ↦ trussGlobalMass ρ y a c) x (EuclideanSpace.single i 1) =
      trussGlobalMassDeriv ρ x i a c := by
  have h1 : (fun y ↦ trussGlobalMass ρ y a c) =
      fun y ↦ (∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ *
        eulerBernoulliMassMatrix ρ (trussInitialLength b) (trussBarDiamVec y b) *
        trussElemRotation b) * trussElemGather b) a c := by
    ext y; rw [trussGlobalMass_def]
  rw [h1, trussGlobalMassDeriv_def]
  refine fderiv_assembled_entry_single
    (fun y b ↦ eulerBernoulliMassMatrix ρ (trussInitialLength b) (trussBarDiamVec y b))
    (fun b ↦ eulerBernoulliMassMatrixDeriv ρ (trussInitialLength b) (trussBarDiamVec x b))
    (fun b p s ↦ ?_) i a c
  simpa only [Function.comp_def] using (hasDerivAt_eulerBernoulliMassMatrix ρ
    (trussInitialLength b) (trussBarDiamVec x b) p s).comp_hasFDerivAt x
    (hasFDerivAt_trussBarDiamVec x b)

/-- Entrywise partial derivative of the assembled 15-DOF global stiffness matrix
`trussGlobalStiffness` with respect to design variable $x_i$. -/
theorem fderiv_trussGlobalStiffness_apply_single (E : ℝ) (x : EuclideanSpace ℝ (Fin 7))
    (i : Fin 7) (a c : Fin 15) :
    fderiv ℝ (fun y ↦ trussGlobalStiffness E y a c) x (EuclideanSpace.single i 1) =
      trussGlobalStiffnessDeriv E x i a c := by
  have h1 : (fun y ↦ trussGlobalStiffness E y a c) =
      fun y ↦ (∑ b : Fin 13, (trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ *
        eulerBernoulliStiffnessMatrix E (trussInitialLength b) (trussBarDiamVec y b) *
        trussElemRotation b) * trussElemGather b) a c := by
    ext y; rw [trussGlobalStiffness_def]
  rw [h1, trussGlobalStiffnessDeriv_def]
  refine fderiv_assembled_entry_single
    (fun y b ↦ eulerBernoulliStiffnessMatrix E (trussInitialLength b) (trussBarDiamVec y b))
    (fun b ↦ eulerBernoulliStiffnessMatrixDeriv E (trussInitialLength b) (trussBarDiamVec x b))
    (fun b p s ↦ ?_) i a c
  simpa only [Function.comp_def] using (hasDerivAt_eulerBernoulliStiffnessMatrix E
    (trussInitialLength b) (trussBarDiamVec x b) p s).comp_hasFDerivAt x
    (hasFDerivAt_trussBarDiamVec x b)

private lemma isSymm_congr_gather_rot (A : Matrix (Fin 6) (Fin 6) ℝ) (hA : A.IsSymm) (b : Fin 13) :
    ((trussElemGather b)ᵀ * ((trussElemRotation b)ᵀ * A * trussElemRotation b) *
      trussElemGather b).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, hA.eq]
  simp only [Matrix.mul_assoc]

/-- Symmetry of the $15 \times 15$ global mass matrix `trussGlobalMass ρ x`. -/
theorem isSymm_trussGlobalMass (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 7)) :
    (trussGlobalMass ρ x).IsSymm := by
  rw [trussGlobalMass_def, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun b _ ↦
    isSymm_congr_gather_rot _ (isSymm_eulerBernoulliMassMatrix _ _ _) b

/-- Symmetry of the $15 \times 15$ global stiffness matrix `trussGlobalStiffness E x`. -/
theorem isSymm_trussGlobalStiffness (E : ℝ) (x : EuclideanSpace ℝ (Fin 7)) :
    (trussGlobalStiffness E x).IsSymm := by
  rw [trussGlobalStiffness_def, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun b _ ↦
    isSymm_congr_gather_rot _ (isSymm_eulerBernoulliStiffnessMatrix _ _ _) b

/-- Entrywise smoothness (`C^∞`) of `trussGlobalMass ρ` on `EuclideanSpace ℝ (Fin 7)`. -/
theorem contDiff_trussGlobalMass_apply (ρ : ℝ) (i j : Fin 15) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 7) ↦ trussGlobalMass ρ x i j) := by
  simp only [trussGlobalMass_def, Matrix.sum_apply, Matrix.mul_apply,
    eulerBernoulliMassMatrix_eq_sq]
  refine ContDiff.sum fun b _ ↦ ContDiff.sum fun p _ ↦ ContDiff.mul ?_ contDiff_const
  refine ContDiff.sum fun q _ ↦ contDiff_const.mul ?_
  refine ContDiff.sum fun r _ ↦ ContDiff.mul ?_ contDiff_const
  exact ContDiff.sum fun s _ ↦
    contDiff_const.mul (contDiff_const.mul ((contDiff_trussBarDiamVec b).pow 2))

/-- Entrywise smoothness (`C^∞`) of `trussGlobalStiffness E` on `EuclideanSpace ℝ (Fin 7)`. -/
theorem contDiff_trussGlobalStiffness_apply (E : ℝ) (i j : Fin 15) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 7) ↦ trussGlobalStiffness E x i j) := by
  simp only [trussGlobalStiffness_def, Matrix.sum_apply, Matrix.mul_apply,
    eulerBernoulliStiffnessMatrix_eq_poly]
  refine ContDiff.sum fun b _ ↦ ContDiff.sum fun p _ ↦ ContDiff.mul ?_ contDiff_const
  refine ContDiff.sum fun q _ ↦ contDiff_const.mul ?_
  refine ContDiff.sum fun r _ ↦ ContDiff.mul ?_ contDiff_const
  refine ContDiff.sum fun s _ ↦ contDiff_const.mul (contDiff_const.mul ?_)
  exact (contDiff_const.mul ((contDiff_trussBarDiamVec b).pow 2)).add
    (contDiff_const.mul ((contDiff_trussBarDiamVec b).pow 4))

private lemma dotProduct_assembled_eq (A : Fin 13 → Matrix (Fin 6) (Fin 6) ℝ) (u : Fin 15 → ℝ) :
    u ⬝ᵥ ((∑ b : Fin 13, (trussElemGather b)ᵀ *
      ((trussElemRotation b)ᵀ * A b * trussElemRotation b) * trussElemGather b) *ᵥ u) =
      ∑ b : Fin 13, (trussElemRotation b *ᵥ (trussElemGather b *ᵥ u)) ⬝ᵥ
        (A b *ᵥ (trussElemRotation b *ᵥ (trussElemGather b *ᵥ u))) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private def groundAnchorBar : Fin 5 → Fin 13 := ![0, 2, 5, 7, 11]

private lemma groundAnchorBar_gather (k : Fin 5) (u : Fin 15 → ℝ) :
    let b := groundAnchorBar k
    (trussElemGather b *ᵥ u) 0 = 0 ∧ (trussElemGather b *ᵥ u) 1 = 0 ∧
      (trussElemGather b *ᵥ u) 2 = 0 ∧ (trussElemGather b *ᵥ u) 3 = u ⟨3 * k.1, by omega⟩ ∧
      (trussElemGather b *ᵥ u) 4 = u ⟨3 * k.1 + 1, by omega⟩ ∧
      (trussElemGather b *ᵥ u) 5 = u ⟨3 * k.1 + 2, by omega⟩ := by
  fin_cases k <;> simp [groundAnchorBar, trussElemGather_def, trussBarNodes_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]

private lemma exists_groundAnchor_clamped_nonzero {u : Fin 15 → ℝ} (hu : u ≠ 0) :
    ∃ b : Fin 13, let v := trussElemRotation b *ᵥ (trussElemGather b *ᵥ u)
      v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v ≠ 0 := by
  obtain ⟨d, hd⟩ := Function.ne_iff.mp hu; let k : Fin 5 := ⟨d.1 / 3, by omega⟩
  refine ⟨groundAnchorBar k, ?_⟩
  obtain ⟨hq0, hq1, hq2, hq3, hq4, hq5⟩ := groundAnchorBar_gather k u
  set b := groundAnchorBar k; set q := trussElemGather b *ᵥ u; set v := trussElemRotation b *ᵥ q
  have hv0 : v 0 = 0 := by
    simp [v, trussElemRotation_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six, hq0, hq1]
  have hv1 : v 1 = 0 := by
    simp [v, trussElemRotation_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six, hq0, hq1]
  have hv2 : v 2 = 0 := by
    simp [v, trussElemRotation_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six, hq2]
  have hqnz : q ≠ 0 := fun hq ↦ by
    rcases (by omega : d.1 % 3 = 0 ∨ d.1 % 3 = 1 ∨ d.1 % 3 = 2) with hr | hr | hr
    · exact hd ((Fin.ext (by dsimp [k]; omega) : (⟨3 * k.1, by omega⟩ : Fin 15) = d) ▸
        hq3.symm.trans (congr_fun hq 3))
    · exact hd ((Fin.ext (by dsimp [k]; omega) : (⟨3 * k.1 + 1, by omega⟩ : Fin 15) = d) ▸
        hq4.symm.trans (congr_fun hq 4))
    · exact hd ((Fin.ext (by dsimp [k]; omega) : (⟨3 * k.1 + 2, by omega⟩ : Fin 15) = d) ▸
        hq5.symm.trans (congr_fun hq 5))
  refine ⟨hv0, hv1, hv2, fun hvz ↦ hqnz ?_⟩
  calc q = (trussElemRotation b)ᵀ *ᵥ v := by
        rw [Matrix.mulVec_mulVec, transpose_mul_trussElemRotation, Matrix.one_mulVec]
    _ = 0 := by rw [hvz, Matrix.mulVec_zero]

/-- Strict positive-definiteness of `trussGlobalMass ρ x` when `0 < ρ` and `∀ i, 0 < x i`. -/
theorem posDef_trussGlobalMass {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 7)}
    (hx : ∀ i : Fin 7, 0 < x i) : (trussGlobalMass ρ x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨isSymm_trussGlobalMass ρ x, fun u hu ↦ ?_⟩
  rw [star_trivial, trussGlobalMass_def, dotProduct_assembled_eq]
  obtain ⟨b₀, _, _, _, hvnz⟩ := exists_groundAnchor_clamped_nonzero hu
  refine Finset.sum_pos' (fun b _ ↦ ?_) ⟨b₀, Finset.mem_univ b₀, ?_⟩
  · have hxb : 0 < trussBarDiamVec x b := by rw [trussBarDiamVec_apply]; exact hx _
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posDef_eulerBernoulliMassMatrix hρ (trussInitialLength_pos b) hxb).posSemidef).2
      (trussElemRotation b *ᵥ (trussElemGather b *ᵥ u))
  · have hxb₀ : 0 < trussBarDiamVec x b₀ := by rw [trussBarDiamVec_apply]; exact hx _
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp
      (posDef_eulerBernoulliMassMatrix hρ (trussInitialLength_pos b₀) hxb₀)).2 hvnz

/-- Strict positive-definiteness of `trussGlobalStiffness E x` when `0 < E` and `∀ i, 0 < x i`. -/
theorem posDef_trussGlobalStiffness {E : ℝ} (hE : 0 < E) {x : EuclideanSpace ℝ (Fin 7)}
    (hx : ∀ i : Fin 7, 0 < x i) : (trussGlobalStiffness E x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨isSymm_trussGlobalStiffness E x, fun u hu ↦ ?_⟩
  rw [star_trivial, trussGlobalStiffness_def, dotProduct_assembled_eq]
  obtain ⟨b₀, hv0, hv1, hv2, hvnz⟩ := exists_groundAnchor_clamped_nonzero hu
  refine Finset.sum_pos' (fun b _ ↦ ?_) ⟨b₀, Finset.mem_univ b₀, ?_⟩
  · simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_eulerBernoulliStiffnessMatrix hE.le (trussInitialLength_pos b)
        (trussBarDiamVec x b))).2 (trussElemRotation b *ᵥ (trussElemGather b *ᵥ u))
  · have hxb₀ : 0 < trussBarDiamVec x b₀ := by rw [trussBarDiamVec_apply]; exact hx _
    exact dotProduct_mulVec_eulerBernoulliStiffnessMatrix_pos_of_clamped hE
      (trussInitialLength_pos b₀) hxb₀ hv0 hv1 hv2 hvnz

end Papers.arxiv_2508_07222
