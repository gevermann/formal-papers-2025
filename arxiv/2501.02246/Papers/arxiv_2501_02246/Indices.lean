module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Bonte, Gauvain Devillez, Valentin
   Dusollier, Alain Hertz, Hadrien Mélot, "Extremal chemical graphs of maximum degree at most 3
   for 33 degree-based topological indices", arXiv:2501.02246, https://arxiv.org/abs/2501.02246.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb
public import PaperLib.Combinatorics.TopologicalIndex.Irregularity
public import PaperLib.Combinatorics.TopologicalIndex.Randic
public import Papers.arxiv_2501_02246.Defs

/-!
# Thirty-Three Degree-Based Topological Indices and Discriminant Signs

Definitions of all 33 degree-based topological indices studied on chemical graphs of maximum degree
at most `3` (together with the reduced reciprocal Randić index `rrRandicIndex`), bridges to
`SimpleGraph` topological indices on chemical graphs, and complete sign and equality certifications
for the switching discriminants `V₁`–`V₈` under standard Lean axioms.

## Main declarations

- **Thirty-three topological indices and `rrRandicIndex`**:
  `abcIndex`, `abscIndex`, `albertsonIndex`, `agIndex`, `agGaDiffIndex`, `extendedIndex`,
  `forgottenTopIndex`, `gaIndex`, `gourava1Index`, `gourava2Index`, `hGourava1Index`,
  `hGourava2Index`, `gouravaSCIndex`, `gouravaPCIndex`, `harmonicIndex`, `invDegIndex`,
  `invSumDegIndex`, `randicTopIndex`, `rRandicIndex`, `sigmaTopIndex`, `somborTopIndex`,
  `rSomborIndex`, `sumConnIndex`, `rSumConnIndex`, `zagreb1Index`, `zagreb2Index`,
  `aZagrebIndex`, `hZagreb1Index`, `hZagreb2Index`, `lnZagreb1Weight`, `lnZagreb1Index`,
  `lnZagreb2Weight`, `lnZagreb2Index`, `lnZagreb3Weight`, `lnZagreb3Index`, `mZagrebIndex`,
  and `rrRandicIndex` (each with a `*_def` theorem).
- **Bridges to `SimpleGraph` topological indices on chemical graphs**:
  `zagreb1Index_evalGraph_eq_firstZagrebIndex`,
  `zagreb2Index_evalGraph_eq_secondZagrebIndex`,
  `forgottenTopIndex_evalGraph_eq_forgottenIndex`,
  `somborTopIndex_evalGraph_eq_somborIndex`,
  `hZagreb1Index_evalGraph_eq_firstHyperZagrebIndex`,
  `hZagreb2Index_evalGraph_eq_generalRandicIndex`,
  `albertsonIndex_evalGraph_eq_albertsonIrregularity`,
  `sigmaTopIndex_evalGraph_eq_sigmaIrregularity`,
  `randicTopIndex_evalGraph_eq_randicIndex`,
  `rRandicIndex_evalGraph_eq_generalRandicIndex`,
  `gaIndex_evalGraph_eq_degreeTopologicalIndex`,
  `abcIndex_evalGraph_eq_degreeTopologicalIndex`,
  `agIndex_evalGraph_eq_degreeTopologicalIndex`,
  `invSumDegIndex_evalGraph_eq_degreeTopologicalIndex`,
  `lnZagreb1Index_evalGraph_eq_log_mulFirstZagrebIndex`,
  `lnZagreb2Index_evalGraph_eq_log_genMulFirstZagrebIndex`,
  `lnZagreb3Index_evalGraph_eq_log_mulSecondZagrebIndex`.
- **Discriminant sign and equality certifications (`V₁`–`V₈`)**:
  `TopologicalIndex.compl_valV1`, `TopologicalIndex.compl_valV3`, and `<index>_discriminants` /
  `<index>_coeffs` for all 34 indices.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`):
- Section 2, Table 1: all 33 degree-based
  topological indices.
- Section 5: discriminant sign and linear-relation verifications in
  `\label{cor_F12}`, and `\label{thmF12}`.
- Section 6: reduced reciprocal Randić index `rrRandicIndex` and negativity of `V₁, V₂, V₃, V₄`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02246

/-! ### 1. The 33 Degree-Based Topological Indices and `rrRandicIndex` -/

/-- Atom-bond connectivity index (`ABC`), with edge weight `\sqrt{(i + j - 2) / (i j)}`. -/
noncomputable def abcIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ Real.sqrt (((i : ℝ) + (j : ℝ) - 2) / ((i : ℝ) * (j : ℝ)))

theorem abcIndex_def : abcIndex =
    TopologicalIndex.ofWeight
      (fun i j ↦ Real.sqrt (((i : ℝ) + (j : ℝ) - 2) / ((i : ℝ) * (j : ℝ)))) := rfl

/-- Atom-bond sum-connectivity index (`ABSC`), with edge weight `\sqrt{(i + j - 2) / (i + j)}`. -/
noncomputable def abscIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ Real.sqrt (((i : ℝ) + (j : ℝ) - 2) / ((i : ℝ) + (j : ℝ)))

theorem abscIndex_def : abscIndex =
    TopologicalIndex.ofWeight
      (fun i j ↦ Real.sqrt (((i : ℝ) + (j : ℝ) - 2) / ((i : ℝ) + (j : ℝ)))) := rfl

/-- Albertson index (`Albertson`), with edge weight `|i - j|`. -/
noncomputable def albertsonIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ |(i : ℝ) - (j : ℝ)|

theorem albertsonIndex_def :
    albertsonIndex = TopologicalIndex.ofWeight (fun i j ↦ |(i : ℝ) - (j : ℝ)|) := rfl

/-- Arithmetic-geometric index (`AG`), with edge weight `(i + j) / (2 \sqrt{i j})`. -/
noncomputable def agIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ ((i : ℝ) + (j : ℝ)) / (2 * Real.sqrt ((i : ℝ) * (j : ℝ)))

theorem agIndex_def : agIndex =
    TopologicalIndex.ofWeight
      (fun i j ↦ ((i : ℝ) + (j : ℝ)) / (2 * Real.sqrt ((i : ℝ) * (j : ℝ)))) := rfl

/-- Difference between the arithmetic-geometric and geometric-arithmetic indices (`AG-GA`), with
edge weight `(i + j) / (2 \sqrt{i j}) - 2 \sqrt{i j} / (i + j)`. -/
noncomputable def agGaDiffIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦
    ((i : ℝ) + (j : ℝ)) / (2 * Real.sqrt ((i : ℝ) * (j : ℝ))) -
      2 * Real.sqrt ((i : ℝ) * (j : ℝ)) / ((i : ℝ) + (j : ℝ))

theorem agGaDiffIndex_def : agGaDiffIndex =
    TopologicalIndex.ofWeight (fun i j ↦
      ((i : ℝ) + (j : ℝ)) / (2 * Real.sqrt ((i : ℝ) * (j : ℝ))) -
        2 * Real.sqrt ((i : ℝ) * (j : ℝ)) / ((i : ℝ) + (j : ℝ))) := rfl

/-- Extended index (`Extended`), with edge weight `\frac{1}{2}(i / j + j / i)`. -/
noncomputable def extendedIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ (1 / 2 : ℝ) * ((i : ℝ) / (j : ℝ) + (j : ℝ) / (i : ℝ))

theorem extendedIndex_def : extendedIndex =
    TopologicalIndex.ofWeight
      (fun i j ↦ (1 / 2 : ℝ) * ((i : ℝ) / (j : ℝ) + (j : ℝ) / (i : ℝ))) := rfl

/-- Forgotten topological index (`Forgotten`), with edge weight `i^2 + j^2`. -/
def forgottenTopIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ (i : ℝ) ^ 2 + (j : ℝ) ^ 2

theorem forgottenTopIndex_def :
    forgottenTopIndex = TopologicalIndex.ofWeight (fun i j ↦ (i : ℝ) ^ 2 + (j : ℝ) ^ 2) := rfl

/-- Geometric-arithmetic index (`GA`), with edge weight `2 \sqrt{i j} / (i + j)`. -/
noncomputable def gaIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ 2 * Real.sqrt ((i : ℝ) * (j : ℝ)) / ((i : ℝ) + (j : ℝ))

theorem gaIndex_def : gaIndex =
    TopologicalIndex.ofWeight
      (fun i j ↦ 2 * Real.sqrt ((i : ℝ) * (j : ℝ)) / ((i : ℝ) + (j : ℝ))) := rfl

/-- First Gourava index (`Gourava1`), with edge weight `i + j + i j`. -/
def gourava1Index : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ (i : ℝ) + (j : ℝ) + (i : ℝ) * (j : ℝ)

theorem gourava1Index_def : gourava1Index =
    TopologicalIndex.ofWeight (fun i j ↦ (i : ℝ) + (j : ℝ) + (i : ℝ) * (j : ℝ)) := rfl

/-- Second Gourava index (`Gourava2`), with edge weight `(i + j) i j`. -/
def gourava2Index : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ ((i : ℝ) + (j : ℝ)) * ((i : ℝ) * (j : ℝ))

theorem gourava2Index_def : gourava2Index =
    TopologicalIndex.ofWeight (fun i j ↦ ((i : ℝ) + (j : ℝ)) * ((i : ℝ) * (j : ℝ))) := rfl

/-- First hyper-Gourava index (`hGourava1`), with edge weight `(i + j + i j)^2`. -/
def hGourava1Index : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ ((i : ℝ) + (j : ℝ) + (i : ℝ) * (j : ℝ)) ^ 2

theorem hGourava1Index_def : hGourava1Index =
    TopologicalIndex.ofWeight (fun i j ↦ ((i : ℝ) + (j : ℝ) + (i : ℝ) * (j : ℝ)) ^ 2) := rfl

/-- Second hyper-Gourava index (`hGourava2`), with edge weight `((i + j) i j)^2`. -/
def hGourava2Index : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ (((i : ℝ) + (j : ℝ)) * ((i : ℝ) * (j : ℝ))) ^ 2

theorem hGourava2Index_def : hGourava2Index =
    TopologicalIndex.ofWeight (fun i j ↦ (((i : ℝ) + (j : ℝ)) * ((i : ℝ) * (j : ℝ))) ^ 2) := rfl

/-- Gourava sum-connectivity index (`GouravaSC`), with edge weight `1 / \sqrt{i + j + i j}`. -/
noncomputable def gouravaSCIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ 1 / Real.sqrt ((i : ℝ) + (j : ℝ) + (i : ℝ) * (j : ℝ))

theorem gouravaSCIndex_def : gouravaSCIndex =
    TopologicalIndex.ofWeight
      (fun i j ↦ 1 / Real.sqrt ((i : ℝ) + (j : ℝ) + (i : ℝ) * (j : ℝ))) := rfl

/-- Gourava product-connectivity index (`GouravaPC`), with edge weight `\sqrt{i j (i + j)}`. -/
noncomputable def gouravaPCIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ Real.sqrt ((i : ℝ) * (j : ℝ) * ((i : ℝ) + (j : ℝ)))

theorem gouravaPCIndex_def : gouravaPCIndex =
    TopologicalIndex.ofWeight
      (fun i j ↦ Real.sqrt ((i : ℝ) * (j : ℝ) * ((i : ℝ) + (j : ℝ)))) := rfl

/-- Harmonic index (`Harmonic`), with edge weight `2 / (i + j)`. -/
noncomputable def harmonicIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ 2 / ((i : ℝ) + (j : ℝ))

theorem harmonicIndex_def :
    harmonicIndex = TopologicalIndex.ofWeight (fun i j ↦ 2 / ((i : ℝ) + (j : ℝ))) := rfl

/-- Inverse degree index (`InvDeg`), with edge weight `i^{-2} + j^{-2}`. -/
noncomputable def invDegIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ ((i : ℝ) ^ 2)⁻¹ + ((j : ℝ) ^ 2)⁻¹

theorem invDegIndex_def :
    invDegIndex = TopologicalIndex.ofWeight (fun i j ↦ ((i : ℝ) ^ 2)⁻¹ + ((j : ℝ) ^ 2)⁻¹) := rfl

/-- Inverse sum of degree index (`InvSumDeg`), with edge weight `i j / (i + j)`. -/
noncomputable def invSumDegIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ ((i : ℝ) * (j : ℝ)) / ((i : ℝ) + (j : ℝ))

theorem invSumDegIndex_def : invSumDegIndex =
    TopologicalIndex.ofWeight (fun i j ↦ ((i : ℝ) * (j : ℝ)) / ((i : ℝ) + (j : ℝ))) := rfl

/-- Randić index (`Randi'c`), with edge weight `1 / \sqrt{i j}`. -/
noncomputable def randicTopIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ 1 / Real.sqrt ((i : ℝ) * (j : ℝ))

theorem randicTopIndex_def : randicTopIndex =
    TopologicalIndex.ofWeight (fun i j ↦ 1 / Real.sqrt ((i : ℝ) * (j : ℝ))) := rfl

/-- Reciprocal Randić index (`rRandi'c`), with edge weight `\sqrt{i j}`. -/
noncomputable def rRandicIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ Real.sqrt ((i : ℝ) * (j : ℝ))

theorem rRandicIndex_def :
    rRandicIndex = TopologicalIndex.ofWeight (fun i j ↦ Real.sqrt ((i : ℝ) * (j : ℝ))) := rfl

/-- Sigma index (`Sigma`), with edge weight `(i - j)^2`. -/
def sigmaTopIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ ((i : ℝ) - (j : ℝ)) ^ 2

theorem sigmaTopIndex_def :
    sigmaTopIndex = TopologicalIndex.ofWeight (fun i j ↦ ((i : ℝ) - (j : ℝ)) ^ 2) := rfl

/-- Sombor index (`Sombor`), with edge weight `\sqrt{i^2 + j^2}`. -/
noncomputable def somborTopIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ Real.sqrt ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)

theorem somborTopIndex_def : somborTopIndex =
    TopologicalIndex.ofWeight (fun i j ↦ Real.sqrt ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)) := rfl

/-- Reduced Sombor index (`rSombor`), with edge weight `\sqrt{(i - 1)^2 + (j - 1)^2}`. -/
noncomputable def rSomborIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ Real.sqrt (((i : ℝ) - 1) ^ 2 + ((j : ℝ) - 1) ^ 2)

theorem rSomborIndex_def : rSomborIndex =
    TopologicalIndex.ofWeight (fun i j ↦ Real.sqrt (((i : ℝ) - 1) ^ 2 + ((j : ℝ) - 1) ^ 2)) := rfl

/-- Sum connectivity index (`SumConn`), with edge weight `1 / \sqrt{i + j}`. -/
noncomputable def sumConnIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ 1 / Real.sqrt ((i : ℝ) + (j : ℝ))

theorem sumConnIndex_def : sumConnIndex =
    TopologicalIndex.ofWeight (fun i j ↦ 1 / Real.sqrt ((i : ℝ) + (j : ℝ))) := rfl

/-- Reciprocal sum connectivity index (`rSumConn`), with edge weight `\sqrt{i + j}`. -/
noncomputable def rSumConnIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ Real.sqrt ((i : ℝ) + (j : ℝ))

theorem rSumConnIndex_def :
    rSumConnIndex = TopologicalIndex.ofWeight (fun i j ↦ Real.sqrt ((i : ℝ) + (j : ℝ))) := rfl

/-- First Zagreb index (`Zagreb1`), with edge weight `i + j`. -/
def zagreb1Index : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ (i : ℝ) + (j : ℝ)

theorem zagreb1Index_def :
    zagreb1Index = TopologicalIndex.ofWeight (fun i j ↦ (i : ℝ) + (j : ℝ)) := rfl

/-- Second Zagreb index (`Zagreb2`), with edge weight `i j`. -/
def zagreb2Index : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ (i : ℝ) * (j : ℝ)

theorem zagreb2Index_def :
    zagreb2Index = TopologicalIndex.ofWeight (fun i j ↦ (i : ℝ) * (j : ℝ)) := rfl

/-- Augmented Zagreb index (`aZagreb`), with edge weight `(i j / (i + j - 2))^3`. -/
noncomputable def aZagrebIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ (((i : ℝ) * (j : ℝ)) / ((i : ℝ) + (j : ℝ) - 2)) ^ 3

theorem aZagrebIndex_def : aZagrebIndex =
    TopologicalIndex.ofWeight
      (fun i j ↦ (((i : ℝ) * (j : ℝ)) / ((i : ℝ) + (j : ℝ) - 2)) ^ 3) := rfl

/-- First hyper-Zagreb index (`hZagreb1`), with edge weight `(i + j)^2`. -/
def hZagreb1Index : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ ((i : ℝ) + (j : ℝ)) ^ 2

theorem hZagreb1Index_def :
    hZagreb1Index = TopologicalIndex.ofWeight (fun i j ↦ ((i : ℝ) + (j : ℝ)) ^ 2) := rfl

/-- Second hyper-Zagreb index (`hZagreb2`), with edge weight `(i j)^2`. -/
def hZagreb2Index : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ ((i : ℝ) * (j : ℝ)) ^ 2

theorem hZagreb2Index_def :
    hZagreb2Index = TopologicalIndex.ofWeight (fun i j ↦ ((i : ℝ) * (j : ℝ)) ^ 2) := rfl

/-- Degree-pair weight `\ln(i + j)` of `lnZagreb1Index` (evaluated at positive degrees
`i, j ∈ {1, 2, 3}` on chemical graphs, where `3 ≤ i + j`). -/
noncomputable def lnZagreb1Weight (i j : ℕ) : ℝ :=
  Real.log ((i : ℝ) + (j : ℝ))

/-- Natural logarithm of the multiplicative sum Zagreb index (`lnZagreb1`), with edge weight
`\ln(i + j)`. -/
noncomputable def lnZagreb1Index : TopologicalIndex :=
  TopologicalIndex.ofWeight lnZagreb1Weight

theorem lnZagreb1Index_def : lnZagreb1Index = TopologicalIndex.ofWeight lnZagreb1Weight := rfl

/-- Degree-pair weight `2 (\ln(i) / i + \ln(j) / j)` of `lnZagreb2Index` (evaluated at positive
degrees `i, j ∈ {1, 2, 3}` on chemical graphs). -/
noncomputable def lnZagreb2Weight (i j : ℕ) : ℝ :=
  2 * (Real.log (i : ℝ) / (i : ℝ) + Real.log (j : ℝ) / (j : ℝ))

/-- Natural logarithm of the first multiplicative Zagreb index (`lnZagreb2`), with edge weight
`2 (\ln(i) / i + \ln(j) / j)`. -/
noncomputable def lnZagreb2Index : TopologicalIndex :=
  TopologicalIndex.ofWeight lnZagreb2Weight

theorem lnZagreb2Index_def : lnZagreb2Index = TopologicalIndex.ofWeight lnZagreb2Weight := rfl

/-- Degree-pair weight `\ln(i) + \ln(j)` of `lnZagreb3Index` (evaluated at positive degrees
`i, j ∈ {1, 2, 3}` on chemical graphs). -/
noncomputable def lnZagreb3Weight (i j : ℕ) : ℝ :=
  Real.log (i : ℝ) + Real.log (j : ℝ)

/-- Natural logarithm of the second multiplicative Zagreb index (`lnZagreb3`), with edge weight
`\ln(i) + \ln(j)`. -/
noncomputable def lnZagreb3Index : TopologicalIndex :=
  TopologicalIndex.ofWeight lnZagreb3Weight

theorem lnZagreb3Index_def : lnZagreb3Index = TopologicalIndex.ofWeight lnZagreb3Weight := rfl

/-- Modified first Zagreb index (`mZagreb`), with edge weight `i^{-3} + j^{-3}`. -/
noncomputable def mZagrebIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ ((i : ℝ) ^ 3)⁻¹ + ((j : ℝ) ^ 3)⁻¹

theorem mZagrebIndex_def :
    mZagrebIndex = TopologicalIndex.ofWeight (fun i j ↦ ((i : ℝ) ^ 3)⁻¹ + ((j : ℝ) ^ 3)⁻¹) := rfl

/-- Reduced reciprocal Randić index (`rrRandi'c`), with edge weight `\sqrt{(i - 1)(j - 1)}`. -/
noncomputable def rrRandicIndex : TopologicalIndex :=
  TopologicalIndex.ofWeight fun i j ↦ Real.sqrt (((i : ℝ) - 1) * ((j : ℝ) - 1))

theorem rrRandicIndex_def : rrRandicIndex =
    TopologicalIndex.ofWeight (fun i j ↦ Real.sqrt (((i : ℝ) - 1) * ((j : ℝ) - 1))) := rfl

/-! ### 2. Bridges to `SimpleGraph` Topological Indices on Chemical Graphs -/

section Bridges

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On any chemical graph `G`, `zagreb1Index.evalGraph G` equals `G.firstZagrebIndex`. -/
theorem zagreb1Index_evalGraph_eq_firstZagrebIndex (hG : IsChemicalGraph G) :
    zagreb1Index.evalGraph G = G.firstZagrebIndex := by
  rw [zagreb1Index_def, hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ add_comm _ _),
    G.firstZagrebIndex_def]

/-- On any chemical graph `G`, `zagreb2Index.evalGraph G` equals `G.secondZagrebIndex`. -/
theorem zagreb2Index_evalGraph_eq_secondZagrebIndex (hG : IsChemicalGraph G) :
    zagreb2Index.evalGraph G = G.secondZagrebIndex := by
  rw [zagreb2Index_def, hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ mul_comm _ _),
    G.secondZagrebIndex_def]

/-- On any chemical graph `G`, `forgottenTopIndex.evalGraph G` equals `G.forgottenIndex`. -/
theorem forgottenTopIndex_evalGraph_eq_forgottenIndex (hG : IsChemicalGraph G) :
    forgottenTopIndex.evalGraph G = G.forgottenIndex := by
  rw [forgottenTopIndex_def, hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ add_comm _ _),
    G.forgottenIndex_def]

/-- On any chemical graph `G`, `somborTopIndex.evalGraph G` equals `G.somborIndex`. -/
theorem somborTopIndex_evalGraph_eq_somborIndex (hG : IsChemicalGraph G) :
    somborTopIndex.evalGraph G = G.somborIndex := by
  rw [somborTopIndex_def,
    hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]),
    G.somborIndex_def]

/-- On any chemical graph `G`, `hZagreb1Index.evalGraph G` equals `G.firstHyperZagrebIndex`. -/
theorem hZagreb1Index_evalGraph_eq_firstHyperZagrebIndex (hG : IsChemicalGraph G) :
    hZagreb1Index.evalGraph G = G.firstHyperZagrebIndex := by
  rw [hZagreb1Index_def, hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ by rw [add_comm]),
    G.firstHyperZagrebIndex_def]

/-- On any chemical graph `G`, `albertsonIndex.evalGraph G` equals `G.albertsonIrregularity`. -/
theorem albertsonIndex_evalGraph_eq_albertsonIrregularity (hG : IsChemicalGraph G) :
    albertsonIndex.evalGraph G = G.albertsonIrregularity := by
  rw [albertsonIndex_def, hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ abs_sub_comm _ _),
    G.albertsonIrregularity_def]

/-- On any chemical graph `G`, `sigmaTopIndex.evalGraph G` equals `G.sigmaIrregularity`. -/
theorem sigmaTopIndex_evalGraph_eq_sigmaIrregularity (hG : IsChemicalGraph G) :
    sigmaTopIndex.evalGraph G = G.sigmaIrregularity := by
  rw [sigmaTopIndex_def, hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ by ring),
    G.sigmaIrregularity_def]

/-- On any chemical graph `G`, `randicTopIndex.evalGraph G` equals `G.randicIndex`. -/
theorem randicTopIndex_evalGraph_eq_randicIndex (hG : IsChemicalGraph G) :
    randicTopIndex.evalGraph G = G.randicIndex := by
  rw [randicTopIndex_def, hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ by rw [mul_comm]),
    G.randicIndex_eq_edgeDegreeSum_randicWeight]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ (SimpleGraph.randicWeight_def _ _).symm

/-- On any chemical graph `G`, `gaIndex.evalGraph G` equals
`G.degreeTopologicalIndex SimpleGraph.gaWeight`. -/
theorem gaIndex_evalGraph_eq_degreeTopologicalIndex (hG : IsChemicalGraph G) :
    gaIndex.evalGraph G = G.degreeTopologicalIndex SimpleGraph.gaWeight := by
  rw [gaIndex_def,
    hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun x y ↦ by rw [mul_comm (x : ℝ), add_comm]),
    G.degreeTopologicalIndex_eq_edgeDegreeSum SimpleGraph.gaWeight SimpleGraph.gaWeight_comm]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ (SimpleGraph.gaWeight_def _ _).symm

/-- On any chemical graph `G`, `abcIndex.evalGraph G` equals
`G.degreeTopologicalIndex SimpleGraph.abcWeight`. -/
theorem abcIndex_evalGraph_eq_degreeTopologicalIndex (hG : IsChemicalGraph G) :
    abcIndex.evalGraph G = G.degreeTopologicalIndex SimpleGraph.abcWeight := by
  rw [abcIndex_def,
    hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ by rw [add_comm, mul_comm]),
    G.degreeTopologicalIndex_eq_edgeDegreeSum SimpleGraph.abcWeight SimpleGraph.abcWeight_comm]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ (SimpleGraph.abcWeight_def _ _).symm

/-- On any chemical graph `G`, `agIndex.evalGraph G` equals
`G.degreeTopologicalIndex SimpleGraph.agWeight`. -/
theorem agIndex_evalGraph_eq_degreeTopologicalIndex (hG : IsChemicalGraph G) :
    agIndex.evalGraph G = G.degreeTopologicalIndex SimpleGraph.agWeight := by
  rw [agIndex_def,
    hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun x y ↦ by rw [add_comm, mul_comm (x : ℝ)]),
    G.degreeTopologicalIndex_eq_edgeDegreeSum SimpleGraph.agWeight SimpleGraph.agWeight_comm]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ (SimpleGraph.agWeight_def _ _).symm

/-- On any chemical graph `G`, `invSumDegIndex.evalGraph G` equals
`G.degreeTopologicalIndex SimpleGraph.isiWeight`. -/
theorem invSumDegIndex_evalGraph_eq_degreeTopologicalIndex (hG : IsChemicalGraph G) :
    invSumDegIndex.evalGraph G = G.degreeTopologicalIndex SimpleGraph.isiWeight := by
  rw [invSumDegIndex_def,
    hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ by rw [mul_comm, add_comm]),
    G.degreeTopologicalIndex_eq_edgeDegreeSum SimpleGraph.isiWeight SimpleGraph.isiWeight_comm]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ (SimpleGraph.isiWeight_def _ _).symm

/-- On any chemical graph `G`, `rRandicIndex.evalGraph G` equals
`G.generalRandicIndex (1 / 2)`. -/
theorem rRandicIndex_evalGraph_eq_generalRandicIndex (hG : IsChemicalGraph G) :
    rRandicIndex.evalGraph G = G.generalRandicIndex (1 / 2) := by
  rw [rRandicIndex_def,
    hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ by rw [mul_comm]),
    G.generalRandicIndex_def]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by rw [Nat.cast_mul, Real.sqrt_eq_rpow]

/-- On any chemical graph `G`, `hZagreb2Index.evalGraph G` equals `G.generalRandicIndex 2`. -/
theorem hZagreb2Index_evalGraph_eq_generalRandicIndex (hG : IsChemicalGraph G) :
    hZagreb2Index.evalGraph G = G.generalRandicIndex 2 := by
  rw [hZagreb2Index_def,
    hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ by rw [mul_comm]),
    G.generalRandicIndex_def]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by rw [Nat.cast_mul, Real.rpow_two]

/-- On any chemical graph `G`, `lnZagreb1Index.evalGraph G` equals
`Real.log G.mulFirstZagrebIndex`. -/
theorem lnZagreb1Index_evalGraph_eq_log_mulFirstZagrebIndex (hG : IsChemicalGraph G) :
    lnZagreb1Index.evalGraph G = Real.log G.mulFirstZagrebIndex := by
  rw [lnZagreb1Index_def,
    hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ by simp [lnZagreb1Weight, add_comm]),
    G.log_mulFirstZagrebIndex]
  rfl

/-- On any chemical graph `G`, `lnZagreb2Index.evalGraph G` equals
`Real.log (G.genMulFirstZagrebIndex 2)`. -/
theorem lnZagreb2Index_evalGraph_eq_log_genMulFirstZagrebIndex (hG : IsChemicalGraph G) :
    lnZagreb2Index.evalGraph G = Real.log (G.genMulFirstZagrebIndex 2) := by
  rw [lnZagreb2Index_def,
    hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ by simp [lnZagreb2Weight, add_comm]),
    G.log_genMulFirstZagrebIndex hG.one_le_degree 2, G.vertexDegreeFunctionIndex_def]
  have hw : lnZagreb2Weight = fun (x y : ℕ) ↦
      2 * (Real.log (x : ℝ) / (x : ℝ)) + 2 * (Real.log (y : ℝ) / (y : ℝ)) := by
    ext x y; simp only [lnZagreb2Weight]; ring
  have hsum := G.edgeDegreeSum_add_eq_sum_degree_mul (fun d ↦ 2 * (Real.log (d : ℝ) / (d : ℝ)))
  refine (G.edgeDegreeSum_congr _ _ fun u v _ ↦ by rw [hw]).trans (hsum.trans ?_)
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hpos : (0 : ℝ) < (G.degree u : ℝ) := by exact_mod_cast hG.one_le_degree u
  rw [Real.rpow_two, Real.log_pow]
  field_simp [hpos.ne']
  norm_num
  ring

/-- On any chemical graph `G`, `lnZagreb3Index.evalGraph G` equals
`Real.log G.mulSecondZagrebIndex`. -/
theorem lnZagreb3Index_evalGraph_eq_log_mulSecondZagrebIndex (hG : IsChemicalGraph G) :
    lnZagreb3Index.evalGraph G = Real.log G.mulSecondZagrebIndex := by
  rw [lnZagreb3Index_def,
    hG.ofWeight_evalGraph_eq_edgeDegreeSum _ (fun _ _ ↦ by simp [lnZagreb3Weight, add_comm]),
    G.log_mulSecondZagrebIndex]
  refine G.edgeDegreeSum_congr _ _ fun u v _ ↦ ?_
  have hu : (0 : ℝ) < (G.degree u : ℝ) := by exact_mod_cast hG.one_le_degree u
  have hv : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast hG.one_le_degree v
  exact (Real.log_mul hu.ne' hv.ne').symm

end Bridges

/-! ### 3. General Discriminant Identities and Private Arithmetic Helpers -/

/-- Exact duality between `V₁` and `V₃` under complementation: `f.compl.valV1 = f.valV3`. -/
@[simp, grind =]
theorem TopologicalIndex.compl_valV1 (f : TopologicalIndex) : f.compl.valV1 = f.valV3 := by
  rw [valV1_def, valV3_def]
  simp only [compl_c12, compl_c13, compl_c22, compl_c23, compl_c33]
  have h1 : -f.c13 - -f.c22 = f.c22 - f.c13 := by ring
  have h2 : -f.c13 - -f.c12 = f.c12 - f.c13 := by ring
  have h3 : -f.c23 - -f.c22 = f.c22 - f.c23 := by ring
  have h4 : -f.c33 - -f.c23 = f.c23 - f.c33 := by ring
  rw [h1, h2, h3, h4]

/-- Exact duality between `V₃` and `V₁` under complementation: `f.compl.valV3 = f.valV1`. -/
@[simp, grind =]
theorem TopologicalIndex.compl_valV3 (f : TopologicalIndex) : f.compl.valV3 = f.valV1 := by
  have h := compl_valV1 f.compl
  rw [compl_compl] at h
  exact h.symm

private lemma cor7a_of_linear {f : TopologicalIndex}
    (h1 : f.c22 - 2 * f.c23 + f.c33 < 0)
    (h2 : 0 < -f.c12 + f.c13 + f.c22 - f.c23)
    (h3 : 0 < f.c13 - 4 * f.c23 + 3 * f.c33)
    (h4 : 0 < f.c12 - 2 * f.c22 - f.c23 + 2 * f.c33) :
    (0 < f.valV1 ∧ 0 < f.valV2 ∧ 0 < f.valV5) ∧
    (0 < f.compl.valV3 ∧ 0 < f.compl.valV4 ∧ 0 < f.compl.valV6) := by
  have hm_pos : min (f.c23 - f.c22) (f.c33 - f.c23) = f.c33 - f.c23 := min_eq_right (by linarith)
  have hm_neg : min (f.c22 - f.c23) (f.c23 - f.c33) = f.c22 - f.c23 := min_eq_left (by linarith)
  have hm_tri : min (f.c13 - f.c12) (min (f.c23 - f.c22) (f.c33 - f.c23)) = f.c33 - f.c23 := by
    rw [hm_pos]; exact min_eq_right (by linarith)
  have hv1 : 0 < f.valV1 := by rw [TopologicalIndex.valV1_def, hm_tri, hm_pos]; linarith
  have hv2 : 0 < f.valV2 := by rw [TopologicalIndex.valV2_def, hm_neg]; linarith
  have hv5 : 0 < f.valV5 := by rw [TopologicalIndex.valV5_def]; linarith
  have hcv4 : 0 < f.compl.valV4 := by
    rw [TopologicalIndex.valV4_def]
    simp only [TopologicalIndex.compl_c12, TopologicalIndex.compl_c13, TopologicalIndex.compl_c22,
      TopologicalIndex.compl_c23, TopologicalIndex.compl_c33]
    have hsub1 : -f.c12 - -f.c13 = f.c13 - f.c12 := by ring
    have hsub2 : -f.c22 - -f.c23 = f.c23 - f.c22 := by ring
    have hsub3 : -f.c23 - -f.c33 = f.c33 - f.c23 := by ring
    rw [hsub1, hsub2, hsub3, hm_tri]; linarith
  have hcv6 : 0 < f.compl.valV6 := by
    rw [TopologicalIndex.compl_valV6, TopologicalIndex.valV6_def]; linarith
  exact ⟨⟨hv1, hv2, hv5⟩, ⟨by rwa [TopologicalIndex.compl_valV3], hcv4, hcv6⟩⟩

private lemma cor7a_of_eq {f : TopologicalIndex} {x12 x13 x22 x23 x33 : ℝ}
    (hc : f.c12 = x12 ∧ f.c13 = x13 ∧ f.c22 = x22 ∧ f.c23 = x23 ∧ f.c33 = x33)
    (h1 : x22 - 2 * x23 + x33 < 0)
    (h2 : 0 < -x12 + x13 + x22 - x23)
    (h3 : 0 < x13 - 4 * x23 + 3 * x33)
    (h4 : 0 < x12 - 2 * x22 - x23 + 2 * x33) :
    (0 < f.valV1 ∧ 0 < f.valV2 ∧ 0 < f.valV5) ∧
    (0 < f.compl.valV3 ∧ 0 < f.compl.valV4 ∧ 0 < f.compl.valV6) := by
  rcases hc with ⟨hc12, hc13, hc22, hc23, hc33⟩
  exact cor7a_of_linear (by linarith) (by linarith) (by linarith) (by linarith)

private lemma cor7b_of_eq {f : TopologicalIndex} {x12 x13 x22 x23 x33 : ℝ}
    (hc : f.c12 = x12 ∧ f.c13 = x13 ∧ f.c22 = x22 ∧ f.c23 = x23 ∧ f.c33 = x33)
    (h1 : 0 < x22 - 2 * x23 + x33)
    (h2 : -x12 + x13 + x22 - x23 < 0)
    (h3 : x13 - 4 * x23 + 3 * x33 < 0)
    (h4 : x12 - 2 * x22 - x23 + 2 * x33 < 0) :
    (0 < f.compl.valV1 ∧ 0 < f.compl.valV2 ∧ 0 < f.compl.valV5) ∧
    (0 < f.valV3 ∧ 0 < f.valV4 ∧ 0 < f.valV6) := by
  rcases hc with ⟨hc12, hc13, hc22, hc23, hc33⟩
  have h := cor7a_of_linear (f := f.compl)
    (by simp only [TopologicalIndex.compl_c22, TopologicalIndex.compl_c23,
      TopologicalIndex.compl_c33]; linarith)
    (by simp only [TopologicalIndex.compl_c12, TopologicalIndex.compl_c13,
      TopologicalIndex.compl_c22, TopologicalIndex.compl_c23]; linarith)
    (by simp only [TopologicalIndex.compl_c13, TopologicalIndex.compl_c23,
      TopologicalIndex.compl_c33]; linarith)
    (by simp only [TopologicalIndex.compl_c12, TopologicalIndex.compl_c22,
      TopologicalIndex.compl_c23, TopologicalIndex.compl_c33]; linarith)
  simpa only [TopologicalIndex.compl_compl] using h

private lemma cor10_of_linear {f : TopologicalIndex}
    (k1 : 0 < f.c22 - 2 * f.c23 + f.c33)
    (k2 : 0 < f.c12 - f.c13 - f.c22 + f.c23)
    (k3 : 0 < -f.c12 + 2 * f.c13 - 2 * f.c22 + f.c23)
    (k4 : 0 < -2 * f.c12 + 3 * f.c13 - 2 * f.c23 + f.c33) :
    (0 < f.valV1 ∧ 0 < f.valV6 ∧ 0 < f.valV7 ∧ 0 < f.valV8) ∧
    (0 < f.compl.valV3 ∧ 0 < f.compl.valV4 ∧ f.compl.valV6 < 0) := by
  have hm_pos : min (f.c23 - f.c22) (f.c33 - f.c23) = f.c23 - f.c22 := min_eq_left (by linarith)
  have hm_tri : min (f.c13 - f.c12) (min (f.c23 - f.c22) (f.c33 - f.c23)) = f.c13 - f.c12 := by
    rw [hm_pos]; exact min_eq_left (by linarith)
  have hv1 : 0 < f.valV1 := by rw [TopologicalIndex.valV1_def, hm_tri, hm_pos]; linarith
  have hv6 : 0 < f.valV6 := by rw [TopologicalIndex.valV6_def]; linarith
  have hv7 : 0 < f.valV7 := by rw [TopologicalIndex.valV7_def]; linarith
  have hv8 : 0 < f.valV8 := by rw [TopologicalIndex.valV8_def]; linarith
  have hcv4 : 0 < f.compl.valV4 := by
    rw [TopologicalIndex.valV4_def]
    simp only [TopologicalIndex.compl_c12, TopologicalIndex.compl_c13, TopologicalIndex.compl_c22,
      TopologicalIndex.compl_c23, TopologicalIndex.compl_c33]
    have hsub1 : -f.c12 - -f.c13 = f.c13 - f.c12 := by ring
    have hsub2 : -f.c22 - -f.c23 = f.c23 - f.c22 := by ring
    have hsub3 : -f.c23 - -f.c33 = f.c33 - f.c23 := by ring
    rw [hsub1, hsub2, hsub3, hm_tri]; linarith
  have hcv6 : f.compl.valV6 < 0 := by rw [TopologicalIndex.compl_valV6]; linarith
  exact ⟨⟨hv1, hv6, hv7, hv8⟩, ⟨by rwa [TopologicalIndex.compl_valV3], hcv4, hcv6⟩⟩

private lemma cor10_of_eq {f : TopologicalIndex} {x12 x13 x22 x23 x33 : ℝ}
    (hc : f.c12 = x12 ∧ f.c13 = x13 ∧ f.c22 = x22 ∧ f.c23 = x23 ∧ f.c33 = x33)
    (k1 : 0 < x22 - 2 * x23 + x33)
    (k2 : 0 < x12 - x13 - x22 + x23)
    (k3 : 0 < -x12 + 2 * x13 - 2 * x22 + x23)
    (k4 : 0 < -2 * x12 + 3 * x13 - 2 * x23 + x33) :
    (0 < f.valV1 ∧ 0 < f.valV6 ∧ 0 < f.valV7 ∧ 0 < f.valV8) ∧
    (0 < f.compl.valV3 ∧ 0 < f.compl.valV4 ∧ f.compl.valV6 < 0) := by
  rcases hc with ⟨hc12, hc13, hc22, hc23, hc33⟩
  exact cor10_of_linear (by linarith) (by linarith) (by linarith) (by linarith)

private lemma cor13a_of_additive {φ : ℕ → ℝ} (hpos : 0 < φ 1 - 4 * φ 2 + 3 * φ 3) :
    let f := TopologicalIndex.ofWeight (fun i j ↦ φ i + φ j)
    (0 < f.valV1 ∧ 0 < f.valV5 ∧ f.valV7 = 0) ∧
    (0 < f.compl.valV3 ∧ 0 < f.compl.valV4 ∧ f.compl.valV6 = 0) := by
  intro f
  have hsub : ∀ x y : ℝ, (x + φ 3) - (x + φ 2) = φ 3 - φ 2 ∧ (φ 3 + y) - (φ 2 + y) = φ 3 - φ 2 :=
    fun _ _ ↦ ⟨by ring, by ring⟩
  have hd1 : f.c13 - f.c12 = φ 3 - φ 2 := by
    simp only [f, TopologicalIndex.ofWeight_c13, TopologicalIndex.ofWeight_c12]; ring
  have hd2 : f.c23 - f.c22 = φ 3 - φ 2 := by
    simp only [f, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c22]; ring
  have hd3 : f.c33 - f.c23 = φ 3 - φ 2 := by
    simp only [f, TopologicalIndex.ofWeight_c33, TopologicalIndex.ofWeight_c23]; ring
  have hv1 : 0 < f.valV1 := by
    rw [TopologicalIndex.valV1_def, hd1, hd2, hd3, min_self, min_self]
    simp only [f, TopologicalIndex.ofWeight_c13, TopologicalIndex.ofWeight_c22]; linarith
  have hv5 : 0 < f.valV5 := by
    rw [TopologicalIndex.valV5_def]
    simp only [f, TopologicalIndex.ofWeight_c13, TopologicalIndex.ofWeight_c23,
      TopologicalIndex.ofWeight_c33]; linarith
  have hv7 : f.valV7 = 0 := by
    rw [TopologicalIndex.valV7_def]
    simp only [f, TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]; ring
  have hcv4 : 0 < f.compl.valV4 := by
    rw [TopologicalIndex.valV4_def]
    simp only [TopologicalIndex.compl_c12, TopologicalIndex.compl_c13, TopologicalIndex.compl_c22,
      TopologicalIndex.compl_c23, TopologicalIndex.compl_c33]
    have hs1 : -f.c12 - -f.c13 = φ 3 - φ 2 := by linarith
    have hs2 : -f.c22 - -f.c23 = φ 3 - φ 2 := by linarith
    have hs3 : -f.c23 - -f.c33 = φ 3 - φ 2 := by linarith
    rw [hs1, hs2, hs3, min_self, min_self]
    simp only [f, TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c22,
      TopologicalIndex.ofWeight_c23]; linarith
  have hcv6 : f.compl.valV6 = 0 := by
    rw [TopologicalIndex.compl_valV6, TopologicalIndex.valV6_def]
    simp only [f, TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23,
      TopologicalIndex.ofWeight_c33]; ring
  exact ⟨⟨hv1, hv5, hv7⟩, ⟨by rwa [TopologicalIndex.compl_valV3], hcv4, hcv6⟩⟩

private lemma sqrt_bounds {n a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 < n)
    (h2 : n < b ^ 2) : a < Real.sqrt n ∧ Real.sqrt n < b := by
  have hn : 0 ≤ n := by nlinarith
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn
  have hnn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sqrt_two_bounds : (7071 / 5000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt_three_bounds : (433 / 250 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 17321 / 10000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt_five_bounds : (559 / 250 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 22361 / 10000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt_six_bounds : (12247 / 5000 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 4899 / 2000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt_seven_bounds :
    (26457 / 10000 : ℝ) < Real.sqrt 7 ∧ Real.sqrt 7 < 13229 / 5000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt_ten_bounds : (15811 / 5000 : ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 < 31623 / 10000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt_eleven_bounds :
    (16583 / 5000 : ℝ) < Real.sqrt 11 ∧ Real.sqrt 11 < 33167 / 10000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt_thirteen_bounds :
    (7211 / 2000 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 4507 / 1250 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt_fifteen_bounds :
    (38729 / 10000 : ℝ) < Real.sqrt 15 ∧ Real.sqrt 15 < 3873 / 1000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt_thirty_bounds :
    (13693 / 2500 : ℝ) < Real.sqrt 30 ∧ Real.sqrt 30 < 54773 / 10000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt_eq_of_sq {a c : ℝ} (hc : 0 ≤ c) (h : a = c ^ 2) : Real.sqrt a = c := by
  rw [h, Real.sqrt_sq hc]

private lemma sqrt_eq_mul_sqrt {a c b : ℝ} (hc : 0 ≤ c) (h : a = c ^ 2 * b) :
    Real.sqrt a = c * Real.sqrt b := by
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma div_sqrt_eq_mul_sqrt {a d b₁ c b₂ : ℝ} (hd : d ≠ 0) (hb₂ : 0 < b₂)
    (hb : b₁ = b₂) (h : a = c * d * b₂) :
    a / (d * Real.sqrt b₁) = c * Real.sqrt b₂ := by
  subst hb
  have hsb : Real.sqrt b₁ ≠ 0 := (Real.sqrt_pos.mpr hb₂).ne'
  rw [div_eq_iff (mul_ne_zero hd hsb), h]
  calc c * d * b₁ = c * d * (Real.sqrt b₁ * Real.sqrt b₁) := by rw [Real.mul_self_sqrt hb₂.le]
    _ = c * Real.sqrt b₁ * (d * Real.sqrt b₁) := by ring

private lemma one_div_sqrt_eq_mul_sqrt {a b₁ c b₂ : ℝ} (hb₂ : 0 < b₂) (hb : b₁ = b₂)
    (h : a = c * b₂) :
    a / Real.sqrt b₁ = c * Real.sqrt b₂ := by
  simpa using div_sqrt_eq_mul_sqrt one_ne_zero hb₂ hb (by linarith)

/-! ### 4. Discriminant Sign Lemmas for `F₁ ∪ F₂` (13 Indices) -/

/-- Discriminant positivity certification for `abscIndex` (`V₁, V₂, V₅ > 0` on `ABSC` and
`V₃, V₄, V₆ > 0` on its complement). -/
theorem abscIndex_discriminants :
    (0 < abscIndex.valV1 ∧ 0 < abscIndex.valV2 ∧ 0 < abscIndex.valV5) ∧
    (0 < abscIndex.compl.valV3 ∧ 0 < abscIndex.compl.valV4 ∧ 0 < abscIndex.compl.valV6) := by
  have hc : abscIndex.c12 = 1 / 3 * Real.sqrt 3 ∧ abscIndex.c13 = 1 / 2 * Real.sqrt 2 ∧
      abscIndex.c22 = 1 / 2 * Real.sqrt 2 ∧ abscIndex.c23 = 1 / 5 * Real.sqrt 15 ∧
      abscIndex.c33 = 1 / 3 * Real.sqrt 6 := by
    rw [abscIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    exact ⟨sqrt_eq_mul_sqrt (by norm_num) (by norm_num),
      sqrt_eq_mul_sqrt (by norm_num) (by norm_num),
      sqrt_eq_mul_sqrt (by norm_num) (by norm_num),
      sqrt_eq_mul_sqrt (by norm_num) (by norm_num),
      sqrt_eq_mul_sqrt (by norm_num) (by norm_num)⟩
  have h2 := sqrt_two_bounds; have h3 := sqrt_three_bounds
  have h6 := sqrt_six_bounds; have h15 := sqrt_fifteen_bounds
  exact cor7a_of_eq hc (by linarith) (by linarith) (by linarith) (by linarith)

/-- Discriminant positivity certification for `agIndex` (`V₁, V₂, V₅ > 0` on `AG` and
`V₃, V₄, V₆ > 0` on its complement). -/
theorem agIndex_discriminants :
    (0 < agIndex.valV1 ∧ 0 < agIndex.valV2 ∧ 0 < agIndex.valV5) ∧
    (0 < agIndex.compl.valV3 ∧ 0 < agIndex.compl.valV4 ∧ 0 < agIndex.compl.valV6) := by
  have hc : agIndex.c12 = 3 / 4 * Real.sqrt 2 ∧ agIndex.c13 = 2 / 3 * Real.sqrt 3 ∧
      agIndex.c22 = 1 ∧ agIndex.c23 = 5 / 12 * Real.sqrt 6 ∧ agIndex.c33 = 1 := by
    rw [agIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    refine ⟨div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_,
      div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
    · rw [sqrt_eq_of_sq (c := 2) (by norm_num) (by norm_num)]; norm_num
    · rw [sqrt_eq_of_sq (c := 3) (by norm_num) (by norm_num)]; norm_num
  have h2 := sqrt_two_bounds; have h3 := sqrt_three_bounds; have h6 := sqrt_six_bounds
  exact cor7a_of_eq hc (by linarith) (by linarith) (by linarith) (by linarith)

/-- Discriminant positivity certification for `gaIndex` (`V₁, V₂, V₅ > 0` on `\overline{GA}` and
`V₃, V₄, V₆ > 0` on `GA`). -/
theorem gaIndex_discriminants :
    (0 < gaIndex.compl.valV1 ∧ 0 < gaIndex.compl.valV2 ∧ 0 < gaIndex.compl.valV5) ∧
    (0 < gaIndex.valV3 ∧ 0 < gaIndex.valV4 ∧ 0 < gaIndex.valV6) := by
  have hc : gaIndex.c12 = 2 / 3 * Real.sqrt 2 ∧ gaIndex.c13 = 1 / 2 * Real.sqrt 3 ∧
      gaIndex.c22 = 1 ∧ gaIndex.c23 = 2 / 5 * Real.sqrt 6 ∧ gaIndex.c33 = 1 := by
    rw [gaIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    refine ⟨by norm_num; ring, by norm_num; ring, ?_, by norm_num; ring, ?_⟩
    · rw [sqrt_eq_of_sq (c := 2) (by norm_num) (by norm_num)]; norm_num
    · rw [sqrt_eq_of_sq (c := 3) (by norm_num) (by norm_num)]; norm_num
  have h2 := sqrt_two_bounds; have h3 := sqrt_three_bounds; have h6 := sqrt_six_bounds
  exact cor7b_of_eq hc (by linarith) (by linarith) (by linarith) (by linarith)

/-- Discriminant positivity certification for `agGaDiffIndex` (`V₁, V₂, V₅ > 0` on `AG-GA` and
`V₃, V₄, V₆ > 0` on its complement), proved by superadditivity of `V₁`–`V₄` and linearity of
`V₅, V₆` from `AG + \overline{GA}`. -/
theorem agGaDiffIndex_discriminants :
    (0 < agGaDiffIndex.valV1 ∧ 0 < agGaDiffIndex.valV2 ∧ 0 < agGaDiffIndex.valV5) ∧
    (0 < agGaDiffIndex.compl.valV3 ∧ 0 < agGaDiffIndex.compl.valV4 ∧
      0 < agGaDiffIndex.compl.valV6) := by
  have hdiff : agGaDiffIndex.c12 = agIndex.c12 - gaIndex.c12 ∧
      agGaDiffIndex.c13 = agIndex.c13 - gaIndex.c13 ∧
      agGaDiffIndex.c22 = agIndex.c22 - gaIndex.c22 ∧
      agGaDiffIndex.c23 = agIndex.c23 - gaIndex.c23 ∧
      agGaDiffIndex.c33 = agIndex.c33 - gaIndex.c33 := by
    rw [agGaDiffIndex_def, agIndex_def, gaIndex_def]; simp
  rcases hdiff with ⟨hc12, hc13, hc22, hc23, hc33⟩
  have hag := agIndex_discriminants
  have hga := gaIndex_discriminants
  have h1 : agGaDiffIndex.c22 - 2 * agGaDiffIndex.c23 + agGaDiffIndex.c33 < 0 := by
    have ha : agIndex.c22 - 2 * agIndex.c23 + agIndex.c33 < 0 := by
      have := hag.2.2.2; rw [TopologicalIndex.compl_valV6, TopologicalIndex.valV6_def] at this
      linarith
    have hg : 0 < gaIndex.c22 - 2 * gaIndex.c23 + gaIndex.c33 := by
      simpa only [TopologicalIndex.valV6_def] using hga.2.2.2
    linarith
  have h2 : 0 < -agGaDiffIndex.c12 + agGaDiffIndex.c13 + agGaDiffIndex.c22 -
      agGaDiffIndex.c23 := by
    have ha : 0 < -agIndex.c12 + agIndex.c13 + agIndex.c22 - agIndex.c23 := by
      have := hag.1.2.1; rw [TopologicalIndex.valV2_def] at this
      linarith [min_le_left (agIndex.c22 - agIndex.c23) (agIndex.c23 - agIndex.c33)]
    have hg : 0 < gaIndex.c12 - gaIndex.c13 - gaIndex.c22 + gaIndex.c23 := by
      have := hga.1.2.1; rw [TopologicalIndex.valV2_def] at this
      simp only [TopologicalIndex.compl_c12, TopologicalIndex.compl_c13,
        TopologicalIndex.compl_c22, TopologicalIndex.compl_c23,
        TopologicalIndex.compl_c33] at this
      linarith [min_le_left (-gaIndex.c22 - -gaIndex.c23) (-gaIndex.c23 - -gaIndex.c33)]
    linarith
  have h3 : 0 < agGaDiffIndex.c13 - 4 * agGaDiffIndex.c23 + 3 * agGaDiffIndex.c33 := by
    have ha := hag.1.2.2; rw [TopologicalIndex.valV5_def] at ha
    have hg := hga.1.2.2
    rw [TopologicalIndex.compl_valV5, TopologicalIndex.valV5_def] at hg
    linarith
  have h4 : 0 < agGaDiffIndex.c12 - 2 * agGaDiffIndex.c22 - agGaDiffIndex.c23 +
      2 * agGaDiffIndex.c33 := by
    have ha := hag.2.2.1; rw [TopologicalIndex.valV4_def] at ha
    simp only [TopologicalIndex.compl_c12, TopologicalIndex.compl_c13,
      TopologicalIndex.compl_c22, TopologicalIndex.compl_c23, TopologicalIndex.compl_c33] at ha
    have hm1 := (min_le_right (-agIndex.c12 - -agIndex.c13)
      (min (-agIndex.c22 - -agIndex.c23) (-agIndex.c23 - -agIndex.c33))).trans (min_le_right _ _)
    have hg := hga.2.2.1; rw [TopologicalIndex.valV4_def] at hg
    have hm2 := (min_le_right (gaIndex.c12 - gaIndex.c13)
      (min (gaIndex.c22 - gaIndex.c23) (gaIndex.c23 - gaIndex.c33))).trans (min_le_right _ _)
    linarith
  exact cor7a_of_linear h1 h2 h3 h4

/-- Discriminant positivity certification for `extendedIndex` (`V₁, V₂, V₅ > 0` on `Extended` and
`V₃, V₄, V₆ > 0` on its complement). -/
theorem extendedIndex_discriminants :
    (0 < extendedIndex.valV1 ∧ 0 < extendedIndex.valV2 ∧ 0 < extendedIndex.valV5) ∧
    (0 < extendedIndex.compl.valV3 ∧ 0 < extendedIndex.compl.valV4 ∧
      0 < extendedIndex.compl.valV6) := by
  have hc : extendedIndex.c12 = 5 / 4 ∧ extendedIndex.c13 = 5 / 3 ∧ extendedIndex.c22 = 1 ∧
      extendedIndex.c23 = 13 / 12 ∧ extendedIndex.c33 = 1 := by
    rw [extendedIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    norm_num
  exact cor7a_of_eq hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Discriminant positivity certification for `gouravaSCIndex` (`V₁, V₂, V₅ > 0` on
`\overline{GouravaSC}` and `V₃, V₄, V₆ > 0` on `GouravaSC`). -/
theorem gouravaSCIndex_discriminants :
    (0 < gouravaSCIndex.compl.valV1 ∧ 0 < gouravaSCIndex.compl.valV2 ∧
      0 < gouravaSCIndex.compl.valV5) ∧
    (0 < gouravaSCIndex.valV3 ∧ 0 < gouravaSCIndex.valV4 ∧ 0 < gouravaSCIndex.valV6) := by
  have hc : gouravaSCIndex.c12 = 1 / 5 * Real.sqrt 5 ∧
      gouravaSCIndex.c13 = 1 / 7 * Real.sqrt 7 ∧ gouravaSCIndex.c22 = 1 / 4 * Real.sqrt 2 ∧
      gouravaSCIndex.c23 = 1 / 11 * Real.sqrt 11 ∧
      gouravaSCIndex.c33 = 1 / 15 * Real.sqrt 15 := by
    rw [gouravaSCIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    refine ⟨one_div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num),
      one_div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num), ?_,
      one_div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num),
      one_div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num)⟩
    rw [sqrt_eq_mul_sqrt (c := 2) (b := 2) (by norm_num) (by norm_num)]
    exact div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) rfl (by norm_num)
  have h2 := sqrt_two_bounds; have h5 := sqrt_five_bounds; have h7 := sqrt_seven_bounds
  have h11 := sqrt_eleven_bounds; have h15 := sqrt_fifteen_bounds
  exact cor7b_of_eq hc (by linarith) (by linarith) (by linarith) (by linarith)

/-- Discriminant positivity certification for `harmonicIndex` (`V₁, V₂, V₅ > 0` on
`\overline{Harmonic}` and `V₃, V₄, V₆ > 0` on `Harmonic`). -/
theorem harmonicIndex_discriminants :
    (0 < harmonicIndex.compl.valV1 ∧ 0 < harmonicIndex.compl.valV2 ∧
      0 < harmonicIndex.compl.valV5) ∧
    (0 < harmonicIndex.valV3 ∧ 0 < harmonicIndex.valV4 ∧ 0 < harmonicIndex.valV6) := by
  have hc : harmonicIndex.c12 = 2 / 3 ∧ harmonicIndex.c13 = 1 / 2 ∧ harmonicIndex.c22 = 1 / 2 ∧
      harmonicIndex.c23 = 2 / 5 ∧ harmonicIndex.c33 = 1 / 3 := by
    rw [harmonicIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    norm_num
  exact cor7b_of_eq hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Discriminant positivity certification for `randicTopIndex` (`V₁, V₂, V₅ > 0` on
`\overline{Randi'c}` and `V₃, V₄, V₆ > 0` on `Randi'c`). -/
theorem randicTopIndex_discriminants :
    (0 < randicTopIndex.compl.valV1 ∧ 0 < randicTopIndex.compl.valV2 ∧
      0 < randicTopIndex.compl.valV5) ∧
    (0 < randicTopIndex.valV3 ∧ 0 < randicTopIndex.valV4 ∧ 0 < randicTopIndex.valV6) := by
  have hc : randicTopIndex.c12 = 1 / 2 * Real.sqrt 2 ∧
      randicTopIndex.c13 = 1 / 3 * Real.sqrt 3 ∧ randicTopIndex.c22 = 1 / 2 ∧
      randicTopIndex.c23 = 1 / 6 * Real.sqrt 6 ∧ randicTopIndex.c33 = 1 / 3 := by
    rw [randicTopIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    refine ⟨one_div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num),
      one_div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num), ?_,
      one_div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num), ?_⟩
    · rw [sqrt_eq_of_sq (c := 2) (by norm_num) (by norm_num)]
    · rw [sqrt_eq_of_sq (c := 3) (by norm_num) (by norm_num)]
  have h2 := sqrt_two_bounds; have h3 := sqrt_three_bounds; have h6 := sqrt_six_bounds
  exact cor7b_of_eq hc (by linarith) (by linarith) (by linarith) (by linarith)

/-- Discriminant positivity certification for `somborTopIndex` (`V₁, V₂, V₅ > 0` on `Sombor` and
`V₃, V₄, V₆ > 0` on its complement). -/
theorem somborTopIndex_discriminants :
    (0 < somborTopIndex.valV1 ∧ 0 < somborTopIndex.valV2 ∧ 0 < somborTopIndex.valV5) ∧
    (0 < somborTopIndex.compl.valV3 ∧ 0 < somborTopIndex.compl.valV4 ∧
      0 < somborTopIndex.compl.valV6) := by
  have hc : somborTopIndex.c12 = Real.sqrt 5 ∧ somborTopIndex.c13 = Real.sqrt 10 ∧
      somborTopIndex.c22 = 2 * Real.sqrt 2 ∧ somborTopIndex.c23 = Real.sqrt 13 ∧
      somborTopIndex.c33 = 3 * Real.sqrt 2 := by
    rw [somborTopIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    exact ⟨by norm_num, by norm_num, sqrt_eq_mul_sqrt (by norm_num) (by norm_num),
      by norm_num, sqrt_eq_mul_sqrt (by norm_num) (by norm_num)⟩
  have h2 := sqrt_two_bounds; have h5 := sqrt_five_bounds
  have h10 := sqrt_ten_bounds; have h13 := sqrt_thirteen_bounds
  exact cor7a_of_eq hc (by linarith) (by linarith) (by linarith) (by linarith)

/-- Discriminant positivity certification for `rSomborIndex` (`V₁, V₂, V₅ > 0` on `rSombor` and
`V₃, V₄, V₆ > 0` on its complement). -/
theorem rSomborIndex_discriminants :
    (0 < rSomborIndex.valV1 ∧ 0 < rSomborIndex.valV2 ∧ 0 < rSomborIndex.valV5) ∧
    (0 < rSomborIndex.compl.valV3 ∧ 0 < rSomborIndex.compl.valV4 ∧
      0 < rSomborIndex.compl.valV6) := by
  have hc : rSomborIndex.c12 = 1 ∧ rSomborIndex.c13 = 2 ∧ rSomborIndex.c22 = Real.sqrt 2 ∧
      rSomborIndex.c23 = Real.sqrt 5 ∧ rSomborIndex.c33 = 2 * Real.sqrt 2 := by
    rw [rSomborIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    exact ⟨sqrt_eq_of_sq (by norm_num) (by norm_num), sqrt_eq_of_sq (by norm_num) (by norm_num),
      by norm_num, by norm_num, sqrt_eq_mul_sqrt (by norm_num) (by norm_num)⟩
  have h2 := sqrt_two_bounds; have h5 := sqrt_five_bounds
  exact cor7a_of_eq hc (by linarith) (by linarith) (by linarith) (by linarith)

/-- Discriminant positivity certification for `sumConnIndex` (`V₁, V₂, V₅ > 0` on
`\overline{SumConn}` and `V₃, V₄, V₆ > 0` on `SumConn`). -/
theorem sumConnIndex_discriminants :
    (0 < sumConnIndex.compl.valV1 ∧ 0 < sumConnIndex.compl.valV2 ∧
      0 < sumConnIndex.compl.valV5) ∧
    (0 < sumConnIndex.valV3 ∧ 0 < sumConnIndex.valV4 ∧ 0 < sumConnIndex.valV6) := by
  have hc : sumConnIndex.c12 = 1 / 3 * Real.sqrt 3 ∧ sumConnIndex.c13 = 1 / 2 ∧
      sumConnIndex.c22 = 1 / 2 ∧ sumConnIndex.c23 = 1 / 5 * Real.sqrt 5 ∧
      sumConnIndex.c33 = 1 / 6 * Real.sqrt 6 := by
    rw [sumConnIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    refine ⟨one_div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num), ?_, ?_,
      one_div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num),
      one_div_sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num)⟩
    · rw [sqrt_eq_of_sq (c := 2) (by norm_num) (by norm_num)]
    · rw [sqrt_eq_of_sq (c := 2) (by norm_num) (by norm_num)]
  have h3 := sqrt_three_bounds; have h5 := sqrt_five_bounds; have h6 := sqrt_six_bounds
  exact cor7b_of_eq hc (by linarith) (by linarith) (by linarith) (by linarith)

/-- Discriminant positivity certification for `rSumConnIndex` (`V₁, V₂, V₅ > 0` on `rSumConn` and
`V₃, V₄, V₆ > 0` on its complement). -/
theorem rSumConnIndex_discriminants :
    (0 < rSumConnIndex.valV1 ∧ 0 < rSumConnIndex.valV2 ∧ 0 < rSumConnIndex.valV5) ∧
    (0 < rSumConnIndex.compl.valV3 ∧ 0 < rSumConnIndex.compl.valV4 ∧
      0 < rSumConnIndex.compl.valV6) := by
  have hc : rSumConnIndex.c12 = Real.sqrt 3 ∧ rSumConnIndex.c13 = 2 ∧
      rSumConnIndex.c22 = 2 ∧ rSumConnIndex.c23 = Real.sqrt 5 ∧
      rSumConnIndex.c33 = Real.sqrt 6 := by
    rw [rSumConnIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    exact ⟨by norm_num, sqrt_eq_of_sq (by norm_num) (by norm_num),
      sqrt_eq_of_sq (by norm_num) (by norm_num), by norm_num, by norm_num⟩
  have h3 := sqrt_three_bounds; have h5 := sqrt_five_bounds; have h6 := sqrt_six_bounds
  exact cor7a_of_eq hc (by linarith) (by linarith) (by linarith) (by linarith)

/-- Discriminant positivity certification for `lnZagreb1Index` (`V₁, V₂, V₅ > 0` on `lnZagreb1` and
`V₃, V₄, V₆ > 0` on its complement), via integer comparisons `24 < 25`, `15 < 16`, `625 < 864`,
and `80 < 108`. -/
theorem lnZagreb1Index_discriminants :
    (0 < lnZagreb1Index.valV1 ∧ 0 < lnZagreb1Index.valV2 ∧ 0 < lnZagreb1Index.valV5) ∧
    (0 < lnZagreb1Index.compl.valV3 ∧ 0 < lnZagreb1Index.compl.valV4 ∧
      0 < lnZagreb1Index.compl.valV6) := by
  have hc : lnZagreb1Index.c12 = Real.log 3 ∧ lnZagreb1Index.c13 = Real.log 4 ∧
      lnZagreb1Index.c22 = Real.log 4 ∧ lnZagreb1Index.c23 = Real.log 5 ∧
      lnZagreb1Index.c33 = Real.log 6 := by
    rw [lnZagreb1Index_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33,
      lnZagreb1Weight]
    norm_num
  have h24_25 : Real.log 4 - 2 * Real.log 5 + Real.log 6 < 0 := by
    have hlt : Real.log (4 * 6 : ℝ) < Real.log ((5 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hlt; push_cast at hlt; linarith
  have h15_16 : 0 < -Real.log 3 + Real.log 4 + Real.log 4 - Real.log 5 := by
    have hlt : Real.log (3 * 5 : ℝ) < Real.log (4 * 4 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at hlt
    linarith
  have h625_864 : 0 < Real.log 4 - 4 * Real.log 5 + 3 * Real.log 6 := by
    have hlt : Real.log ((5 : ℝ) ^ 4) < Real.log (4 * (6 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hlt
    push_cast at hlt; linarith
  have h80_108 : 0 < Real.log 3 - 2 * Real.log 4 - Real.log 5 + 2 * Real.log 6 := by
    have hlt : Real.log ((4 : ℝ) ^ 2 * 5) < Real.log (3 * (6 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hlt
    push_cast at hlt; linarith
  exact cor7a_of_eq hc h24_25 h15_16 h625_864 h80_108

/-! ### 5. Discriminant Sign Lemmas for `F₃ ∪ F₄` (10 Indices) -/

private lemma rational_cor10 {w : ℕ → ℕ → ℝ}
    (k1 : 0 < w 2 2 - 2 * w 2 3 + w 3 3)
    (k2 : 0 < w 1 2 - w 1 3 - w 2 2 + w 2 3)
    (k3 : 0 < -w 1 2 + 2 * w 1 3 - 2 * w 2 2 + w 2 3)
    (k4 : 0 < -2 * w 1 2 + 3 * w 1 3 - 2 * w 2 3 + w 3 3) :
    let f := TopologicalIndex.ofWeight w
    (0 < f.valV1 ∧ 0 < f.valV6 ∧ 0 < f.valV7 ∧ 0 < f.valV8) ∧
    (0 < f.compl.valV3 ∧ 0 < f.compl.valV4 ∧ f.compl.valV6 < 0) :=
  cor10_of_linear k1 k2 k3 k4

/-- Discriminant sign certification for `gourava1Index`. -/
theorem gourava1Index_discriminants :
    (0 < gourava1Index.valV1 ∧ 0 < gourava1Index.valV6 ∧ 0 < gourava1Index.valV7 ∧
      0 < gourava1Index.valV8) ∧
    (0 < gourava1Index.compl.valV3 ∧ 0 < gourava1Index.compl.valV4 ∧
      gourava1Index.compl.valV6 < 0) := by
  rw [gourava1Index_def]
  exact rational_cor10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Discriminant sign certification for `gourava2Index`. -/
theorem gourava2Index_discriminants :
    (0 < gourava2Index.valV1 ∧ 0 < gourava2Index.valV6 ∧ 0 < gourava2Index.valV7 ∧
      0 < gourava2Index.valV8) ∧
    (0 < gourava2Index.compl.valV3 ∧ 0 < gourava2Index.compl.valV4 ∧
      gourava2Index.compl.valV6 < 0) := by
  rw [gourava2Index_def]
  exact rational_cor10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Discriminant sign certification for `hGourava1Index`. -/
theorem hGourava1Index_discriminants :
    (0 < hGourava1Index.valV1 ∧ 0 < hGourava1Index.valV6 ∧ 0 < hGourava1Index.valV7 ∧
      0 < hGourava1Index.valV8) ∧
    (0 < hGourava1Index.compl.valV3 ∧ 0 < hGourava1Index.compl.valV4 ∧
      hGourava1Index.compl.valV6 < 0) := by
  rw [hGourava1Index_def]
  exact rational_cor10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Discriminant sign certification for `hGourava2Index`. -/
theorem hGourava2Index_discriminants :
    (0 < hGourava2Index.valV1 ∧ 0 < hGourava2Index.valV6 ∧ 0 < hGourava2Index.valV7 ∧
      0 < hGourava2Index.valV8) ∧
    (0 < hGourava2Index.compl.valV3 ∧ 0 < hGourava2Index.compl.valV4 ∧
      hGourava2Index.compl.valV6 < 0) := by
  rw [hGourava2Index_def]
  exact rational_cor10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Discriminant sign certification for `gouravaPCIndex`. -/
theorem gouravaPCIndex_discriminants :
    (0 < gouravaPCIndex.valV1 ∧ 0 < gouravaPCIndex.valV6 ∧ 0 < gouravaPCIndex.valV7 ∧
      0 < gouravaPCIndex.valV8) ∧
    (0 < gouravaPCIndex.compl.valV3 ∧ 0 < gouravaPCIndex.compl.valV4 ∧
      gouravaPCIndex.compl.valV6 < 0) := by
  have hc : gouravaPCIndex.c12 = Real.sqrt 6 ∧ gouravaPCIndex.c13 = 2 * Real.sqrt 3 ∧
      gouravaPCIndex.c22 = 4 ∧ gouravaPCIndex.c23 = Real.sqrt 30 ∧
      gouravaPCIndex.c33 = 3 * Real.sqrt 6 := by
    rw [gouravaPCIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    exact ⟨by norm_num, sqrt_eq_mul_sqrt (by norm_num) (by norm_num),
      sqrt_eq_of_sq (by norm_num) (by norm_num), by norm_num,
      sqrt_eq_mul_sqrt (by norm_num) (by norm_num)⟩
  have h3 := sqrt_three_bounds; have h6 := sqrt_six_bounds; have h30 := sqrt_thirty_bounds
  exact cor10_of_eq hc (by linarith) (by linarith) (by linarith) (by linarith)

/-- Discriminant sign certification for `invSumDegIndex`. -/
theorem invSumDegIndex_discriminants :
    (0 < invSumDegIndex.valV1 ∧ 0 < invSumDegIndex.valV6 ∧ 0 < invSumDegIndex.valV7 ∧
      0 < invSumDegIndex.valV8) ∧
    (0 < invSumDegIndex.compl.valV3 ∧ 0 < invSumDegIndex.compl.valV4 ∧
      invSumDegIndex.compl.valV6 < 0) := by
  rw [invSumDegIndex_def]
  exact rational_cor10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Discriminant sign certification for `rRandicIndex`. -/
theorem rRandicIndex_discriminants :
    (0 < rRandicIndex.valV1 ∧ 0 < rRandicIndex.valV6 ∧ 0 < rRandicIndex.valV7 ∧
      0 < rRandicIndex.valV8) ∧
    (0 < rRandicIndex.compl.valV3 ∧ 0 < rRandicIndex.compl.valV4 ∧
      rRandicIndex.compl.valV6 < 0) := by
  have hc : rRandicIndex.c12 = Real.sqrt 2 ∧ rRandicIndex.c13 = Real.sqrt 3 ∧
      rRandicIndex.c22 = 2 ∧ rRandicIndex.c23 = Real.sqrt 6 ∧ rRandicIndex.c33 = 3 := by
    rw [rRandicIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    exact ⟨by norm_num, by norm_num, sqrt_eq_of_sq (by norm_num) (by norm_num),
      by norm_num, sqrt_eq_of_sq (by norm_num) (by norm_num)⟩
  have h2 := sqrt_two_bounds; have h3 := sqrt_three_bounds; have h6 := sqrt_six_bounds
  exact cor10_of_eq hc (by linarith) (by linarith) (by linarith) (by linarith)

/-- Discriminant sign certification for `zagreb2Index`. -/
theorem zagreb2Index_discriminants :
    (0 < zagreb2Index.valV1 ∧ 0 < zagreb2Index.valV6 ∧ 0 < zagreb2Index.valV7 ∧
      0 < zagreb2Index.valV8) ∧
    (0 < zagreb2Index.compl.valV3 ∧ 0 < zagreb2Index.compl.valV4 ∧
      zagreb2Index.compl.valV6 < 0) := by
  rw [zagreb2Index_def]
  exact rational_cor10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Discriminant sign certification for `hZagreb1Index`. -/
theorem hZagreb1Index_discriminants :
    (0 < hZagreb1Index.valV1 ∧ 0 < hZagreb1Index.valV6 ∧ 0 < hZagreb1Index.valV7 ∧
      0 < hZagreb1Index.valV8) ∧
    (0 < hZagreb1Index.compl.valV3 ∧ 0 < hZagreb1Index.compl.valV4 ∧
      hZagreb1Index.compl.valV6 < 0) := by
  rw [hZagreb1Index_def]
  exact rational_cor10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Discriminant sign certification for `hZagreb2Index`. -/
theorem hZagreb2Index_discriminants :
    (0 < hZagreb2Index.valV1 ∧ 0 < hZagreb2Index.valV6 ∧ 0 < hZagreb2Index.valV7 ∧
      0 < hZagreb2Index.valV8) ∧
    (0 < hZagreb2Index.compl.valV3 ∧ 0 < hZagreb2Index.compl.valV4 ∧
      hZagreb2Index.compl.valV6 < 0) := by
  rw [hZagreb2Index_def]
  exact rational_cor10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### 6. Discriminant Sign & Vanishing Lemmas for `F₁ ∪ F₃ ∪ F₅` (6 Indices) -/

/-- Discriminant certification for `forgottenTopIndex` (`V₁, V₅ > 0`, `V₇ = 0`, and on its
complement `V₃, V₄ > 0`, `V₆ = 0`). -/
theorem forgottenTopIndex_discriminants :
    (0 < forgottenTopIndex.valV1 ∧ 0 < forgottenTopIndex.valV5 ∧ forgottenTopIndex.valV7 = 0) ∧
    (0 < forgottenTopIndex.compl.valV3 ∧ 0 < forgottenTopIndex.compl.valV4 ∧
      forgottenTopIndex.compl.valV6 = 0) := by
  rw [forgottenTopIndex_def]; exact cor13a_of_additive (φ := fun d ↦ (d : ℝ) ^ 2) (by norm_num)

/-- Discriminant certification for `invDegIndex` (`V₁, V₅ > 0`, `V₇ = 0`, and on its complement
`V₃, V₄ > 0`, `V₆ = 0`). -/
theorem invDegIndex_discriminants :
    (0 < invDegIndex.valV1 ∧ 0 < invDegIndex.valV5 ∧ invDegIndex.valV7 = 0) ∧
    (0 < invDegIndex.compl.valV3 ∧ 0 < invDegIndex.compl.valV4 ∧
      invDegIndex.compl.valV6 = 0) := by
  rw [invDegIndex_def]; exact cor13a_of_additive (φ := fun d ↦ ((d : ℝ) ^ 2)⁻¹) (by norm_num)

/-- Discriminant certification for `zagreb1Index` (`V₁, V₅ > 0`, `V₇ = 0`, and on its complement
`V₃, V₄ > 0`, `V₆ = 0`). -/
theorem zagreb1Index_discriminants :
    (0 < zagreb1Index.valV1 ∧ 0 < zagreb1Index.valV5 ∧ zagreb1Index.valV7 = 0) ∧
    (0 < zagreb1Index.compl.valV3 ∧ 0 < zagreb1Index.compl.valV4 ∧
      zagreb1Index.compl.valV6 = 0) := by
  rw [zagreb1Index_def]; exact cor13a_of_additive (φ := fun d ↦ (d : ℝ)) (by norm_num)

/-- Discriminant certification for `lnZagreb3Index` (`V₁, V₅ > 0`, `V₇ = 0`, and on its complement
`V₃, V₄ > 0`, `V₆ = 0`), via `16 < 27`. -/
theorem lnZagreb3Index_discriminants :
    (0 < lnZagreb3Index.valV1 ∧ 0 < lnZagreb3Index.valV5 ∧ lnZagreb3Index.valV7 = 0) ∧
    (0 < lnZagreb3Index.compl.valV3 ∧ 0 < lnZagreb3Index.compl.valV4 ∧
      lnZagreb3Index.compl.valV6 = 0) := by
  have hpos : 0 < Real.log (1 : ℕ) - 4 * Real.log (2 : ℕ) + 3 * Real.log (3 : ℕ) := by
    have hlt : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    push_cast at hlt ⊢; rw [Real.log_one]; linarith
  exact cor13a_of_additive (φ := fun d ↦ Real.log (d : ℝ)) hpos

/-- Discriminant certification for `mZagrebIndex` (`V₁, V₅ > 0`, `V₇ = 0`, and on its complement
`V₃, V₄ > 0`, `V₆ = 0`). -/
theorem mZagrebIndex_discriminants :
    (0 < mZagrebIndex.valV1 ∧ 0 < mZagrebIndex.valV5 ∧ mZagrebIndex.valV7 = 0) ∧
    (0 < mZagrebIndex.compl.valV3 ∧ 0 < mZagrebIndex.compl.valV4 ∧
      mZagrebIndex.compl.valV6 = 0) := by
  rw [mZagrebIndex_def]; exact cor13a_of_additive (φ := fun d ↦ ((d : ℝ) ^ 3)⁻¹) (by norm_num)

/-- Discriminant certification for `lnZagreb2Index` (`V₁, V₅ > 0`, `V₇ = 0` on
`\overline{lnZagreb2}`, and `V₃, V₄ > 0`, `V₆ = 0` on `lnZagreb2`), via `9 < 16`. -/
theorem lnZagreb2Index_discriminants :
    (0 < lnZagreb2Index.compl.valV1 ∧ 0 < lnZagreb2Index.compl.valV5 ∧
      lnZagreb2Index.compl.valV7 = 0) ∧
    (0 < lnZagreb2Index.valV3 ∧ 0 < lnZagreb2Index.valV4 ∧ lnZagreb2Index.valV6 = 0) := by
  let ψ : ℕ → ℝ := fun d ↦ -(2 * (Real.log (d : ℝ) / (d : ℝ)))
  have hce : lnZagreb2Index.compl = TopologicalIndex.ofWeight (fun i j ↦ ψ i + ψ j) := by
    ext <;> simp only [TopologicalIndex.compl_c12, TopologicalIndex.compl_c13,
      TopologicalIndex.compl_c22, TopologicalIndex.compl_c23, TopologicalIndex.compl_c33,
      lnZagreb2Index_def, TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23,
      TopologicalIndex.ofWeight_c33, lnZagreb2Weight, ψ] <;> ring
  have hpos : 0 < ψ 1 - 4 * ψ 2 + 3 * ψ 3 := by
    have hlt : Real.log ((3 : ℝ) ^ 2) < Real.log ((2 : ℝ) ^ 4) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    simp only [ψ]; push_cast at hlt ⊢; rw [Real.log_one]; linarith
  have hmain := cor13a_of_additive (φ := ψ) hpos
  dsimp only at hmain
  rw [← hce, TopologicalIndex.compl_compl] at hmain
  exact hmain

/-! ### 7. Discriminant Certifications for `Sigma`, `ABC`, `aZagreb`, `Albertson`, `rrRandic` -/

/-- Discriminant sign and linear-relation certification for `sigmaTopIndex` (`V₁, V₂ > 0`,
`V₅ = 0` on `Sigma`, and `V₃, V₆ > 0`, `V₅ + V₇ = 2 V₆` on `\overline{Sigma}`). -/
theorem sigmaTopIndex_discriminants :
    (0 < sigmaTopIndex.valV1 ∧ 0 < sigmaTopIndex.valV2 ∧ sigmaTopIndex.valV5 = 0) ∧
    (0 < sigmaTopIndex.compl.valV3 ∧ 0 < sigmaTopIndex.compl.valV6 ∧
      sigmaTopIndex.compl.valV5 + sigmaTopIndex.compl.valV7 = 2 * sigmaTopIndex.compl.valV6) := by
  have hc : sigmaTopIndex.c12 = 1 ∧ sigmaTopIndex.c13 = 4 ∧ sigmaTopIndex.c22 = 0 ∧
      sigmaTopIndex.c23 = 1 ∧ sigmaTopIndex.c33 = 0 := by
    rw [sigmaTopIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    norm_num
  rcases hc with ⟨hc12, hc13, hc22, hc23, hc33⟩
  rw [TopologicalIndex.compl_valV3, TopologicalIndex.compl_valV5, TopologicalIndex.compl_valV6,
    TopologicalIndex.compl_valV7, TopologicalIndex.valV1_def, TopologicalIndex.valV2_def,
    TopologicalIndex.valV5_def, TopologicalIndex.valV6_def, TopologicalIndex.valV7_def,
    hc12, hc13, hc22, hc23, hc33]
  norm_num

/-- Discriminant sign and linear-relation certification for `abcIndex` (`V₁, V₂ > 0`, `V₅ < 0` on
`ABC`, and `V₃, V₆ > 0`, `V₅ + V₇ = 4 V₆` on `\overline{ABC}`). -/
theorem abcIndex_discriminants :
    (0 < abcIndex.valV1 ∧ 0 < abcIndex.valV2 ∧ abcIndex.valV5 < 0) ∧
    (0 < abcIndex.compl.valV3 ∧ 0 < abcIndex.compl.valV6 ∧
      abcIndex.compl.valV5 + abcIndex.compl.valV7 = 4 * abcIndex.compl.valV6) := by
  have hc : abcIndex.c12 = 1 / 2 * Real.sqrt 2 ∧ abcIndex.c13 = 1 / 3 * Real.sqrt 6 ∧
      abcIndex.c22 = 1 / 2 * Real.sqrt 2 ∧ abcIndex.c23 = 1 / 2 * Real.sqrt 2 ∧
      abcIndex.c33 = 2 / 3 := by
    rw [abcIndex_def]
    simp only [TopologicalIndex.ofWeight_c12, TopologicalIndex.ofWeight_c13,
      TopologicalIndex.ofWeight_c22, TopologicalIndex.ofWeight_c23, TopologicalIndex.ofWeight_c33]
    exact ⟨sqrt_eq_mul_sqrt (by norm_num) (by norm_num),
      sqrt_eq_mul_sqrt (by norm_num) (by norm_num),
      sqrt_eq_mul_sqrt (by norm_num) (by norm_num),
      sqrt_eq_mul_sqrt (by norm_num) (by norm_num),
      sqrt_eq_of_sq (by norm_num) (by norm_num)⟩
  rcases hc with ⟨hc12, hc13, hc22, hc23, hc33⟩
  have h2 := sqrt_two_bounds; have h6 := sqrt_six_bounds
  have hm1 : min (abcIndex.c23 - abcIndex.c22) (abcIndex.c33 - abcIndex.c23) =
      abcIndex.c33 - abcIndex.c23 := min_eq_right (by linarith)
  have hm2 : min (abcIndex.c13 - abcIndex.c12)
      (min (abcIndex.c23 - abcIndex.c22) (abcIndex.c33 - abcIndex.c23)) =
      abcIndex.c33 - abcIndex.c23 := by rw [hm1]; exact min_eq_right (by linarith)
  have hm3 : min (abcIndex.c22 - abcIndex.c23) (abcIndex.c23 - abcIndex.c33) =
      abcIndex.c22 - abcIndex.c23 := min_eq_left (by linarith)
  have hv1 : 0 < abcIndex.valV1 := by rw [TopologicalIndex.valV1_def, hm2, hm1]; linarith
  have hv2 : 0 < abcIndex.valV2 := by rw [TopologicalIndex.valV2_def, hm3]; linarith
  have hv5 : abcIndex.valV5 < 0 := by rw [TopologicalIndex.valV5_def]; linarith
  have hcv6 : 0 < abcIndex.compl.valV6 := by
    rw [TopologicalIndex.compl_valV6, TopologicalIndex.valV6_def]; linarith
  have hrel : abcIndex.compl.valV5 + abcIndex.compl.valV7 = 4 * abcIndex.compl.valV6 := by
    rw [TopologicalIndex.compl_valV5, TopologicalIndex.compl_valV6, TopologicalIndex.compl_valV7,
      TopologicalIndex.valV5_def, TopologicalIndex.valV6_def, TopologicalIndex.valV7_def,
      hc12, hc13, hc22, hc23, hc33]
    ring
  exact ⟨⟨hv1, hv2, hv5⟩, ⟨by rwa [TopologicalIndex.compl_valV3], hcv6, hrel⟩⟩

@[simp, grind =] theorem aZagrebIndex_c12 : aZagrebIndex.c12 = 8 := by
  rw [aZagrebIndex_def, TopologicalIndex.ofWeight_c12]; norm_num

@[simp, grind =] theorem aZagrebIndex_c13 : aZagrebIndex.c13 = 27 / 8 := by
  rw [aZagrebIndex_def, TopologicalIndex.ofWeight_c13]; norm_num

@[simp, grind =] theorem aZagrebIndex_c22 : aZagrebIndex.c22 = 8 := by
  rw [aZagrebIndex_def, TopologicalIndex.ofWeight_c22]; norm_num

@[simp, grind =] theorem aZagrebIndex_c23 : aZagrebIndex.c23 = 8 := by
  rw [aZagrebIndex_def, TopologicalIndex.ofWeight_c23]; norm_num

@[simp, grind =] theorem aZagrebIndex_c33 : aZagrebIndex.c33 = 729 / 64 := by
  rw [aZagrebIndex_def, TopologicalIndex.ofWeight_c33]; norm_num

/-- Exact rational evaluations of all five edge weights `(8, 27/8, 8, 8, 729/64)` of
`aZagrebIndex`. -/
theorem aZagrebIndex_coeffs :
    aZagrebIndex.c12 = 8 ∧ aZagrebIndex.c13 = 27 / 8 ∧ aZagrebIndex.c22 = 8 ∧
    aZagrebIndex.c23 = 8 ∧ aZagrebIndex.c33 = 729 / 64 :=
  ⟨aZagrebIndex_c12, aZagrebIndex_c13, aZagrebIndex_c22, aZagrebIndex_c23, aZagrebIndex_c33⟩

/-- Discriminant signs and linear relation `V₆ > 0`, `V₅ + V₇ = 4 V₆` for `aZagrebIndex`. -/
theorem aZagrebIndex_discriminants :
    0 < aZagrebIndex.valV6 ∧
    aZagrebIndex.valV5 + aZagrebIndex.valV7 = 4 * aZagrebIndex.valV6 ∧
    aZagrebIndex.valV1 < 0 ∧ aZagrebIndex.valV2 < 0 ∧
    aZagrebIndex.valV3 < 0 ∧ aZagrebIndex.valV4 < 0 := by
  rw [TopologicalIndex.valV1_def, TopologicalIndex.valV2_def, TopologicalIndex.valV3_def,
    TopologicalIndex.valV4_def, TopologicalIndex.valV5_def, TopologicalIndex.valV6_def,
    TopologicalIndex.valV7_def, aZagrebIndex_c12, aZagrebIndex_c13, aZagrebIndex_c22,
    aZagrebIndex_c23, aZagrebIndex_c33]
  norm_num

@[simp, grind =] theorem albertsonIndex_c12 : albertsonIndex.c12 = 1 := by
  rw [albertsonIndex_def, TopologicalIndex.ofWeight_c12]; norm_num

@[simp, grind =] theorem albertsonIndex_c13 : albertsonIndex.c13 = 2 := by
  rw [albertsonIndex_def, TopologicalIndex.ofWeight_c13]; norm_num

@[simp, grind =] theorem albertsonIndex_c22 : albertsonIndex.c22 = 0 := by
  rw [albertsonIndex_def, TopologicalIndex.ofWeight_c22]; norm_num

@[simp, grind =] theorem albertsonIndex_c23 : albertsonIndex.c23 = 1 := by
  rw [albertsonIndex_def, TopologicalIndex.ofWeight_c23]; norm_num

@[simp, grind =] theorem albertsonIndex_c33 : albertsonIndex.c33 = 0 := by
  rw [albertsonIndex_def, TopologicalIndex.ofWeight_c33]; norm_num

/-- Exact integer evaluations `(1, 2, 0, 1, 0)` of the five edge weights of `albertsonIndex`. -/
theorem albertsonIndex_coeffs :
    albertsonIndex.c12 = 1 ∧ albertsonIndex.c13 = 2 ∧ albertsonIndex.c22 = 0 ∧
    albertsonIndex.c23 = 1 ∧ albertsonIndex.c33 = 0 :=
  ⟨albertsonIndex_c12, albertsonIndex_c13, albertsonIndex_c22, albertsonIndex_c23,
    albertsonIndex_c33⟩

/-- Exact discriminant evaluations `V₁ = 0`, `V₂ = 0`, `V₃ = -4`, `V₄ = -4` for `albertsonIndex`.
-/
theorem albertsonIndex_discriminants :
    albertsonIndex.valV1 = 0 ∧ albertsonIndex.valV2 = 0 ∧
    albertsonIndex.valV3 = -4 ∧ albertsonIndex.valV4 = -4 := by
  rw [TopologicalIndex.valV1_def, TopologicalIndex.valV2_def, TopologicalIndex.valV3_def,
    TopologicalIndex.valV4_def, albertsonIndex_c12, albertsonIndex_c13, albertsonIndex_c22,
    albertsonIndex_c23, albertsonIndex_c33]
  norm_num

@[simp, grind =] theorem rrRandicIndex_c12 : rrRandicIndex.c12 = 0 := by
  rw [rrRandicIndex_def, TopologicalIndex.ofWeight_c12]; norm_num

@[simp, grind =] theorem rrRandicIndex_c13 : rrRandicIndex.c13 = 0 := by
  rw [rrRandicIndex_def, TopologicalIndex.ofWeight_c13]; norm_num

@[simp, grind =] theorem rrRandicIndex_c22 : rrRandicIndex.c22 = 1 := by
  rw [rrRandicIndex_def, TopologicalIndex.ofWeight_c22]
  exact sqrt_eq_of_sq (by norm_num) (by norm_num)

@[simp, grind =] theorem rrRandicIndex_c23 : rrRandicIndex.c23 = Real.sqrt 2 := by
  rw [rrRandicIndex_def, TopologicalIndex.ofWeight_c23]; norm_num

@[simp, grind =] theorem rrRandicIndex_c33 : rrRandicIndex.c33 = 2 := by
  rw [rrRandicIndex_def, TopologicalIndex.ofWeight_c33]
  exact sqrt_eq_of_sq (by norm_num) (by norm_num)

/-- Exact evaluations `(0, 0, 1, \sqrt{2}, 2)` of the five edge weights of `rrRandicIndex`. -/
theorem rrRandicIndex_coeffs :
    rrRandicIndex.c12 = 0 ∧ rrRandicIndex.c13 = 0 ∧ rrRandicIndex.c22 = 1 ∧
    rrRandicIndex.c23 = Real.sqrt 2 ∧ rrRandicIndex.c33 = 2 :=
  ⟨rrRandicIndex_c12, rrRandicIndex_c13, rrRandicIndex_c22, rrRandicIndex_c23, rrRandicIndex_c33⟩

/-- Strict negativity of `V₁, V₂, V₃, V₄` for the reduced reciprocal Randić index
`rrRandicIndex`. -/
theorem rrRandicIndex_discriminants :
    rrRandicIndex.valV1 < 0 ∧ rrRandicIndex.valV2 < 0 ∧
    rrRandicIndex.valV3 < 0 ∧ rrRandicIndex.valV4 < 0 := by
  have h2 := sqrt_two_bounds.2
  have hv1 : rrRandicIndex.valV1 < 0 := by
    have hle := rrRandicIndex.valV1_le (i := 1) (j := 2) (by simp) (by simp)
    simp only [TopologicalIndex.coeff_31, TopologicalIndex.coeff_21, TopologicalIndex.coeff_32,
      TopologicalIndex.coeff_22, rrRandicIndex_c12, rrRandicIndex_c13, rrRandicIndex_c22,
      rrRandicIndex_c23] at hle
    linarith
  have hv2 : rrRandicIndex.valV2 < 0 := by
    have hle := rrRandicIndex.valV2_le (i := 3) (by simp)
    simp only [TopologicalIndex.coeff_23, TopologicalIndex.coeff_33, rrRandicIndex_c12,
      rrRandicIndex_c13, rrRandicIndex_c23, rrRandicIndex_c33] at hle
    linarith
  have hv3 : rrRandicIndex.valV3 < 0 := by
    have hle := rrRandicIndex.valV3_le (i := 3) (j := 3) (by simp) (by simp)
    simp only [TopologicalIndex.coeff_23, TopologicalIndex.coeff_33, rrRandicIndex_c13,
      rrRandicIndex_c22, rrRandicIndex_c23, rrRandicIndex_c33] at hle
    linarith
  have hv4 : rrRandicIndex.valV4 < 0 := by
    have hle := rrRandicIndex.valV4_le (i := 3) (j := 3) (by simp) (by simp)
    simp only [TopologicalIndex.coeff_23, TopologicalIndex.coeff_33, rrRandicIndex_c12,
      rrRandicIndex_c22, rrRandicIndex_c23, rrRandicIndex_c33] at hle
    linarith
  exact ⟨hv1, hv2, hv3, hv4⟩

end Papers.arxiv_2501_02246
