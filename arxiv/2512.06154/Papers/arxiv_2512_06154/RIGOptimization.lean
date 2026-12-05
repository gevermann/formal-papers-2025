module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barproda Halder, Pasan Dissanayake,
   Sanghamitra Dutta, "Learning Invariant Graph Representations Through Redundant Information",
   arXiv:2512.06154 (v1), https://arxiv.org/abs/2512.06154v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06154.RIGFramework
public import Papers.arxiv_2512_06154.IntersectionInfo

/-!
# RIG Variational Lower-Bound Chain and Eq. (13) Optimization

Formalization of Section 3.1 of Halder, Dissanayake, and Dutta (`arXiv:2512.06154v1`) under
standard Lean axioms:

- **Section 1 (Variational Lower-Bound Chain)**:
  both the fixed-codomain intersection-information surrogate objective
  `rigIntersectionObjective` and the canonical codomain-independent surrogate
  `rigIntersectionObjectiveCanonical`, together with the two-branch data-processing and
  intersection-information lower-bound chains showing that causal and spurious branch predictions
  lower-bound $\mathcal{J}_{\mathrm{RIG}}(P)$ under Step 1 representation alignment
  (Def. 2 / Eq. (12) `\label{def:griffithRed}`, Eq. (13) `\label{eq:red}`).
- **Section 2 (Eq. 13 Optimization and Finite Canonical Attainment)**:
  the measurable feasible alignment pair set `eq13FeasibleSet` and `ℝ≥0∞`-valued optimality
  predicate `IsEq13Optimal` for Eq. (13), together with
  `exists_eq13Optimal_attaining_intersectionInfoCanonical` proving that an optimal pair over
  `Fin (Fintype.card GC + 1)` always exists and attains `intersectionInfoCanonical P`.

## Main declarations

- **Variational lower-bound chain**: `rigIntersectionObjective`, `rigIntersectionObjectiveRV`,
  `rigIntersectionObjectiveCanonical`, `rigIntersectionObjectiveCanonicalRV`,
  `two_branch_rig_lower_bound_chain`, `two_branch_rig_canonical_lower_bound_chain`,
  `two_branch_prediction_le_rigObjective`, `two_branch_prediction_le_rigObjective_canonical`,
  `two_branch_prediction_le_rigObjectiveRV`,
  `two_branch_prediction_le_rigObjectiveRV_canonical`.
- **Eq. (13) optimization and finite canonical attainment**: `eq13FeasibleSet`,
  `const_pair_mem_eq13FeasibleSet`, `eq13FeasibleSet_nonempty`, `IsEq13Optimal`,
  `isEq13Optimal_iff_toReal_le`, `isEq13Optimal_iff_first_le`,
  `isEq13Optimal_iff_eq_intersectionInfo`, `isEq13Optimal_of_eq_intersectionInfoCanonical`,
  `exists_eq13Optimal_attaining_intersectionInfoCanonical`,
  `exists_eq13Optimal_attaining_intersectionInfoCanonicalRV`,
  `rigIntersectionObjectiveCanonical_eq_of_isEq13Optimal`, `exists_bool_eq13Optimal_witness`.

## Source correspondence

In `main.tex`:
- Section 3.1 Step 1 (Def. 2 / Eq. (12) `\label{def:griffithRed}`, lines 380–398, 438–441):
  `rigIntersectionObjective`, `rigIntersectionObjectiveRV`, `rigIntersectionObjectiveCanonical`,
  `rigIntersectionObjectiveCanonicalRV`, `two_branch_rig_lower_bound_chain`,
  `two_branch_rig_canonical_lower_bound_chain`, `two_branch_prediction_le_rigObjective`,
  `two_branch_prediction_le_rigObjective_canonical`.
- Eq. (13) (`\label{eq:red}`, lines 403–406):
  `eq13FeasibleSet`, `IsEq13Optimal`, `exists_eq13Optimal_attaining_intersectionInfoCanonical`,
  `exists_bool_eq13Optimal_witness`.

## Formalization notes

In `eq13FeasibleSet` and `IsEq13Optimal` (Eq. (13), `main.tex:403–406`), candidate encoders
$p = (f_{\theta_c}, f_{\theta_s})$ are required to be measurable
(`Measurable p.1 ∧ Measurable p.2`) and optimality is stated directly in `ℝ≥0∞` via
`mutualInfoRV coordY (p.2 ∘ coordB) P` so that general measurable spaces require no finiteness
assumption (`isEq13Optimal_iff_toReal_le` recovers the `.toReal` formulation on finite discrete
spaces).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2512_06154

/-! ### Section 1: Variational Lower-Bound Chain (Fixed-U and Canonical) -/

section VariationalLowerBoundChain

section IntersectionObjectiveDefs

variable {Ω Y GC GS : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Y] [MeasurableSpace GC] [MeasurableSpace GS]

/-- **Intersection-information surrogate RIG objective (Section 3.1 Step 1, Def. 2 / Eq. (12)
`\label{def:griffithRed}`, lines 380–398)**:
$\mathrm{RIG}_\cap(P, U) = I_P(Y; \hat{G}_c) + \mathrm{Red}_\cap(Y : \hat{G}_c, \hat{G}_s)$. -/
def rigIntersectionObjective (P : Measure (Y × GC × GS)) (U : Type*)
    [MeasurableSpace U] : ℝ :=
  (mutualInfoRV coordY coordA P).toReal + intersectionInfo P U

/-- Definitional unfolding of `rigIntersectionObjective`. -/
lemma rigIntersectionObjective_def (P : Measure (Y × GC × GS)) (U : Type*)
    [MeasurableSpace U] :
    rigIntersectionObjective P U =
      (mutualInfoRV coordY coordA P).toReal + intersectionInfo P U := by rfl

/-- Random-variable interface for the intersection-information surrogate RIG objective
$I_P(y; \hat{g}_c) + \mathrm{Red}_\cap(y : \hat{g}_c, \hat{g}_s)$. -/
def rigIntersectionObjectiveRV (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω)
    (U : Type*) [MeasurableSpace U] : ℝ :=
  rigIntersectionObjective (jointLaw y gHatC gHatS P) U

/-- Definitional unfolding of `rigIntersectionObjectiveRV`. -/
lemma rigIntersectionObjectiveRV_def (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS)
    (P : Measure Ω) (U : Type*) [MeasurableSpace U] :
    rigIntersectionObjectiveRV y gHatC gHatS P U =
      rigIntersectionObjective (jointLaw y gHatC gHatS P) U := by rfl

/-- The intersection-information surrogate RIG objective is always nonnegative. -/
theorem rigIntersectionObjective_nonneg (P : Measure (Y × GC × GS)) (U : Type*)
    [MeasurableSpace U] :
    0 ≤ rigIntersectionObjective P U :=
  add_nonneg ENNReal.toReal_nonneg (intersectionInfo_nonneg P U)

/-- Random-variable nonnegativity of `rigIntersectionObjectiveRV`. -/
theorem rigIntersectionObjectiveRV_nonneg (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS)
    (P : Measure Ω) (U : Type*) [MeasurableSpace U] :
    0 ≤ rigIntersectionObjectiveRV y gHatC gHatS P U :=
  rigIntersectionObjective_nonneg (jointLaw y gHatC gHatS P) U

/-- **Canonical codomain-independent intersection-information surrogate RIG objective
(Section 3.1 Step 1, Def. 2 / Eq. (12) `\label{def:griffithRed}`, lines 380–398)**:
$\mathrm{RIG}_\cap^{\mathrm{can}}(P) =
I_P(Y; \hat{G}_c) + \mathrm{Red}_\cap^{\mathrm{can}}(Y : \hat{G}_c, \hat{G}_s)$. -/
def rigIntersectionObjectiveCanonical (P : Measure (Y × GC × GS)) : ℝ :=
  (mutualInfoRV coordY coordA P).toReal + intersectionInfoCanonical P

/-- Definitional unfolding of `rigIntersectionObjectiveCanonical`. -/
lemma rigIntersectionObjectiveCanonical_def (P : Measure (Y × GC × GS)) :
    rigIntersectionObjectiveCanonical P =
      (mutualInfoRV coordY coordA P).toReal + intersectionInfoCanonical P := by rfl

/-- Random-variable interface for the canonical codomain-independent surrogate RIG objective
$I_P(y; \hat{g}_c) + \mathrm{Red}_\cap^{\mathrm{can}}(y : \hat{g}_c, \hat{g}_s)$. -/
def rigIntersectionObjectiveCanonicalRV (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS)
    (P : Measure Ω) : ℝ :=
  rigIntersectionObjectiveCanonical (jointLaw y gHatC gHatS P)

/-- Definitional unfolding of `rigIntersectionObjectiveCanonicalRV`. -/
lemma rigIntersectionObjectiveCanonicalRV_def (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS)
    (P : Measure Ω) :
    rigIntersectionObjectiveCanonicalRV y gHatC gHatS P =
      rigIntersectionObjectiveCanonical (jointLaw y gHatC gHatS P) := by rfl

/-- The canonical intersection-information surrogate RIG objective is always nonnegative. -/
theorem rigIntersectionObjectiveCanonical_nonneg (P : Measure (Y × GC × GS)) :
    0 ≤ rigIntersectionObjectiveCanonical P :=
  add_nonneg ENNReal.toReal_nonneg (intersectionInfoCanonical_nonneg P)

/-- Random-variable nonnegativity of `rigIntersectionObjectiveCanonicalRV`. -/
theorem rigIntersectionObjectiveCanonicalRV_nonneg (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS)
    (P : Measure Ω) :
    0 ≤ rigIntersectionObjectiveCanonicalRV y gHatC gHatS P :=
  rigIntersectionObjectiveCanonical_nonneg (jointLaw y gHatC gHatS P)

/-- Under the Step 1 representation alignment constraint
$f_{\theta_c}(\hat{G}_c) = f_{\theta_s}(\hat{G}_s)$ ($P$-a.e., Eq. (13) `\label{eq:red}`), the
mutual informations $I_P(Y; f_{\theta_s}(\hat{G}_s))$ and $I_P(Y; f_{\theta_c}(\hat{G}_c))$
coincide. -/
theorem mutualInfoRV_fThetaS_eq_fThetaC_of_ae_eq {U : Type*}
    [MeasurableSpace U] (P : Measure (Y × GC × GS))
    {fThetaC : GC → U} {fThetaS : GS → U}
    (hAlign : ∀ᵐ z ∂P, fThetaC z.2.1 = fThetaS z.2.2) :
    mutualInfoRV coordY (fThetaS ∘ coordB) P = mutualInfoRV coordY (fThetaC ∘ coordA) P := by
  rw [mutualInfoRV_def, mutualInfoRV_def]
  exact congrArg mutualInfo (Measure.map_congr (hAlign.mono fun _ hz ↦ Prod.ext rfl hz.symm))

end IntersectionObjectiveDefs

section LowerBoundChainTheorems

variable {Ω Y GC GS YC YS U : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace GC] [MeasurableSingletonClass GC]
  [MeasurableSpace GS] [MeasurableSingletonClass GS]

omit [MeasurableSingletonClass GC] in
private lemma mutualInfoRV_comp_coordB_ne_top [Finite Y] [Finite GS] [MeasurableSpace U]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] (fThetaS : GS → U) :
    mutualInfoRV coordY (fThetaS ∘ coordB) P ≠ ∞ := by
  have hle : mutualInfoRV (id ∘ coordY) (fThetaS ∘ coordB) P ≤ mutualInfoRV coordY coordB P :=
    mutualInfoRV_comp_le measurable_coordY.aemeasurable measurable_coordB.aemeasurable
      measurable_id Measurable.of_discrete
  exact ne_top_of_le_ne_top (mutualInfoRV_ne_top_of_fintype coordY coordB P) hle

/-- **Intersection-information objective lower-bounds the BROJA RIG objective
(Section 3.1 line 439 (i))**:
$\mathrm{RIG}_\cap(P, U) \le \mathcal{J}_{\mathrm{RIG}}(P)$. -/
theorem rigIntersectionObjective_le_rigObjective
    [Finite Y] [Nonempty Y] [Finite GC] [Nonempty GC] [Finite GS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    (U : Type*) [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U] :
    rigIntersectionObjective P U ≤ rigObjective P := by
  rw [rigIntersectionObjective_def, rigObjective_def]
  exact add_le_add_right (intersectionInfo_le_brojaRedundantInfo P U) _

/-- Random-variable form of `rigIntersectionObjective_le_rigObjective`. -/
theorem rigIntersectionObjectiveRV_le_rigObjectiveRV
    [Finite Y] [Nonempty Y] [Finite GC] [Nonempty GC] [Finite GS]
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P)
    (hS : AEMeasurable gHatS P) (U : Type*) [Finite U] [MeasurableSpace U]
    [MeasurableSingletonClass U] :
    rigIntersectionObjectiveRV y gHatC gHatS P U ≤ rigObjectiveRV y gHatC gHatS P := by
  have _ : IsProbabilityMeasure (jointLaw y gHatC gHatS P) := by
    have _ := hy.prodMk (hC.prodMk hS); rw [jointLaw_def]; infer_instance
  rw [rigIntersectionObjectiveRV_def, rigObjectiveRV_def]
  exact rigIntersectionObjective_le_rigObjective (jointLaw y gHatC gHatS P) U

/-- **Canonical intersection-information objective lower-bounds the BROJA RIG objective
(Section 3.1 line 439 (i))**:
$\mathrm{RIG}_\cap^{\mathrm{can}}(P) \le \mathcal{J}_{\mathrm{RIG}}(P)$. -/
theorem rigIntersectionObjectiveCanonical_le_rigObjective
    [Finite Y] [Nonempty Y] [Finite GC] [Nonempty GC] [Finite GS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] :
    rigIntersectionObjectiveCanonical P ≤ rigObjective P := by
  rw [rigIntersectionObjectiveCanonical_def, rigObjective_def]
  exact add_le_add_right (intersectionInfoCanonical_le_brojaRedundantInfo P) _

/-- Random-variable form of `rigIntersectionObjectiveCanonical_le_rigObjective`. -/
theorem rigIntersectionObjectiveCanonicalRV_le_rigObjectiveRV
    [Finite Y] [Nonempty Y] [Finite GC] [Nonempty GC] [Finite GS]
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P)
    (hS : AEMeasurable gHatS P) :
    rigIntersectionObjectiveCanonicalRV y gHatC gHatS P ≤ rigObjectiveRV y gHatC gHatS P := by
  have _ : IsProbabilityMeasure (jointLaw y gHatC gHatS P) := by
    have _ := hy.prodMk (hC.prodMk hS); rw [jointLaw_def]; infer_instance
  rw [rigIntersectionObjectiveCanonicalRV_def, rigObjectiveRV_def]
  exact rigIntersectionObjectiveCanonical_le_rigObjective (jointLaw y gHatC gHatS P)

/-- Every fixed-codomain surrogate objective is bounded above by the canonical codomain-independent
surrogate objective. -/
theorem rigIntersectionObjective_le_rigIntersectionObjectiveCanonical
    [Finite Y] [Finite GC] [Finite GS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    (U : Type*) [MeasurableSpace U] [MeasurableSingletonClass U] :
    rigIntersectionObjective P U ≤ rigIntersectionObjectiveCanonical P := by
  rw [rigIntersectionObjective_def, rigIntersectionObjectiveCanonical_def]
  exact add_le_add_right (intersectionInfo_le_intersectionInfoCanonical P U) _

/-- The canonical surrogate objective coincides with the fixed-codomain surrogate over
`Fin (Fintype.card GC + 1)`. -/
theorem rigIntersectionObjectiveCanonical_eq_rigIntersectionObjective_fin
    [Finite Y] [Fintype GC] [Finite GS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] :
    rigIntersectionObjectiveCanonical P =
      rigIntersectionObjective P (Fin (Fintype.card GC + 1)) := by
  rw [rigIntersectionObjectiveCanonical_def, rigIntersectionObjective_def,
    intersectionInfoCanonical_eq_intersectionInfo_fin]

omit [MeasurableSingletonClass GS] in
/-- **Causal branch data-processing bound (Section 3.1 line 438)**:
for any causal encoder-classifier pipeline $\mathrm{predC} : \mathrm{GC} \to \mathrm{YC}$
($\hat{Y}_c = g_{\phi_c}(f_{\eta_c}(\hat{G}_c))$),
$(I_P(Y; \hat{Y}_c))_{\mathbb{R}} \le (I_P(Y; \hat{G}_c))_{\mathbb{R}}$. -/
theorem toReal_mutualInfoRV_predC_le [Finite Y] [Finite GC] [MeasurableSpace YC]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    {predC : GC → YC} (hpredC : Measurable predC) :
    (mutualInfoRV coordY (predC ∘ coordA) P).toReal ≤ (mutualInfoRV coordY coordA P).toReal := by
  have hle : mutualInfoRV (id ∘ coordY) (predC ∘ coordA) P ≤ mutualInfoRV coordY coordA P :=
    mutualInfoRV_comp_le measurable_coordY.aemeasurable measurable_coordA.aemeasurable
      measurable_id hpredC
  exact ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype coordY coordA P) hle

omit [MeasurableSingletonClass GC] in
/-- **Codomain-free spurious branch data-processing bound (Section 3.1 line 440 (iii))**:
for any measurable space codomain $U$, spurious representation encoder $f_{\theta_s} :
\mathrm{GS} \to U$, and measurable head $g_{\phi_s} : U \to \mathrm{YS}$,
$(I_P(Y; \hat{Y}_s))_{\mathbb{R}} \le (I_P(Y; f_{\theta_s}(\hat{G}_s)))_{\mathbb{R}}$. -/
theorem toReal_mutualInfoRV_predS_le_repS_of_measurable
    [Finite Y] [Finite GS] [MeasurableSpace U] [MeasurableSpace YS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    (fThetaS : GS → U) {gPhiS : U → YS} (hgPhiS : Measurable gPhiS) :
    (mutualInfoRV coordY ((gPhiS ∘ fThetaS) ∘ coordB) P).toReal ≤
      (mutualInfoRV coordY (fThetaS ∘ coordB) P).toReal := by
  have hrep : AEMeasurable (fThetaS ∘ coordB : Y × GC × GS → U) P :=
    (Measurable.of_discrete.comp measurable_coordB).aemeasurable
  have hle : mutualInfoRV (id ∘ coordY) (gPhiS ∘ (fThetaS ∘ coordB)) P ≤
      mutualInfoRV coordY (fThetaS ∘ coordB) P :=
    mutualInfoRV_comp_le measurable_coordY.aemeasurable hrep measurable_id hgPhiS
  exact ENNReal.toReal_mono (mutualInfoRV_comp_coordB_ne_top P fThetaS) hle

omit [MeasurableSingletonClass GC] in
/-- **Spurious branch data-processing bound (Section 3.1 line 440 (iii))**:
for any finite spurious representation encoder $f_{\theta_s} : \mathrm{GS} \to U$ and spurious
classifier head $g_{\phi_s} : U \to \mathrm{YS}$
($\hat{Y}_s = g_{\phi_s}(f_{\theta_s}(\hat{G}_s))$),
$(I_P(Y; \hat{Y}_s))_{\mathbb{R}} \le (I_P(Y; f_{\theta_s}(\hat{G}_s)))_{\mathbb{R}}$. -/
theorem toReal_mutualInfoRV_predS_le_repS
    [Finite Y] [Finite GS] [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace YS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    (fThetaS : GS → U) {gPhiS : U → YS} (hgPhiS : Measurable gPhiS) :
    (mutualInfoRV coordY ((gPhiS ∘ fThetaS) ∘ coordB) P).toReal ≤
      (mutualInfoRV coordY (fThetaS ∘ coordB) P).toReal := by
  have hrep : AEMeasurable (fThetaS ∘ coordB : Y × GC × GS → U) P :=
    (Measurable.of_discrete.comp measurable_coordB).aemeasurable
  have hle : mutualInfoRV (id ∘ coordY) (gPhiS ∘ (fThetaS ∘ coordB)) P ≤
      mutualInfoRV coordY (fThetaS ∘ coordB) P :=
    mutualInfoRV_comp_le measurable_coordY.aemeasurable hrep measurable_id hgPhiS
  exact ENNReal.toReal_mono
    (mutualInfoRV_ne_top_of_fintype coordY (fThetaS ∘ coordB) P) hle

/-- **Step 1 aligned representation lower-bounds intersection information
(Section 3.1 Eq. (13) `\label{eq:red}` and line 440 (ii))**:
under $f_{\theta_c}(\hat{G}_c) = f_{\theta_s}(\hat{G}_s)$ ($P$-a.e.),
$(I_P(Y; f_{\theta_s}(\hat{G}_s)))_{\mathbb{R}} \le
\mathrm{Red}_\cap(Y : \hat{G}_c, \hat{G}_s)$. -/
theorem toReal_mutualInfoRV_repS_le_intersectionInfo
    [Finite Y] [Finite GC] [Finite GS]
    [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    {fThetaC : GC → U} {fThetaS : GS → U}
    (hAlign : ∀ᵐ z ∂P, fThetaC z.2.1 = fThetaS z.2.2) :
    (mutualInfoRV coordY (fThetaS ∘ coordB) P).toReal ≤ intersectionInfo P U := by
  rw [mutualInfoRV_fThetaS_eq_fThetaC_of_ae_eq P hAlign]
  exact le_intersectionInfo_of_ae_eq P hAlign

/-- **Codomain-independent Step 1 aligned representation lower-bounds canonical intersection
information (Section 3.1 Eq. (13) `\label{eq:red}` and line 440 (ii))**:
for any measurable singleton codomain $U$ (with no finiteness assumption on $U$), under
$f_{\theta_c}(\hat{G}_c) = f_{\theta_s}(\hat{G}_s)$ ($P$-a.e.),
$(I_P(Y; f_{\theta_s}(\hat{G}_s)))_{\mathbb{R}} \le
\mathrm{Red}_\cap^{\mathrm{can}}(Y : \hat{G}_c, \hat{G}_s)$. -/
theorem toReal_mutualInfoRV_repS_le_intersectionInfoCanonical
    [Finite Y] [Finite GC] [Finite GS]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    {fThetaC : GC → U} {fThetaS : GS → U}
    (hAlign : ∀ᵐ z ∂P, fThetaC z.2.1 = fThetaS z.2.2) :
    (mutualInfoRV coordY (fThetaS ∘ coordB) P).toReal ≤ intersectionInfoCanonical P := by
  rw [mutualInfoRV_fThetaS_eq_fThetaC_of_ae_eq P hAlign]
  exact le_intersectionInfoCanonical_of_ae_eq P hAlign

/-- **Two-branch RIG lower-bound chain (Section 3.1 Step 2, lines 438–441, Fig. 4
`\label{fig:framework}`)**:
under the Step 1 alignment constraint $f_{\theta_c}(\hat{G}_c) = f_{\theta_s}(\hat{G}_s)$
($P$-a.e., Eq. (13) `\label{eq:red}`),
$$(I_P(Y; \hat{Y}_c))_{\mathbb{R}} + (I_P(Y; \hat{Y}_s))_{\mathbb{R}}
  \le (I_P(Y; \hat{G}_c))_{\mathbb{R}} + (I_P(Y; f_{\theta_s}(\hat{G}_s)))_{\mathbb{R}}
  \le \mathrm{RIG}_\cap(P, U) \le \mathcal{J}_{\mathrm{RIG}}(P).$$ -/
theorem two_branch_rig_lower_bound_chain
    [Finite Y] [Nonempty Y] [Finite GC] [Nonempty GC] [Finite GS] [Finite U]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace YC] [MeasurableSpace YS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    {predC : GC → YC} (hpredC : Measurable predC)
    {fThetaC : GC → U} {fThetaS : GS → U} (hAlign : ∀ᵐ z ∂P, fThetaC z.2.1 = fThetaS z.2.2)
    {gPhiS : U → YS} (hgPhiS : Measurable gPhiS) :
    ((mutualInfoRV coordY (predC ∘ coordA) P).toReal +
        (mutualInfoRV coordY ((gPhiS ∘ fThetaS) ∘ coordB) P).toReal ≤
      (mutualInfoRV coordY coordA P).toReal +
        (mutualInfoRV coordY (fThetaS ∘ coordB) P).toReal) ∧
    ((mutualInfoRV coordY coordA P).toReal +
        (mutualInfoRV coordY (fThetaS ∘ coordB) P).toReal ≤
      rigIntersectionObjective P U) ∧
    (rigIntersectionObjective P U ≤ rigObjective P) :=
  ⟨add_le_add (toReal_mutualInfoRV_predC_le P hpredC)
      (toReal_mutualInfoRV_predS_le_repS P fThetaS hgPhiS),
    add_le_add_right (toReal_mutualInfoRV_repS_le_intersectionInfo P hAlign) _,
    rigIntersectionObjective_le_rigObjective P U⟩

/-- **Codomain-independent two-branch RIG lower-bound chain (Section 3.1 Step 2, lines 438–441,
Fig. 4 `\label{fig:framework}`)**:
for any measurable singleton codomain $U$ (with no finiteness assumption on $U$), under
$f_{\theta_c}(\hat{G}_c) = f_{\theta_s}(\hat{G}_s)$ ($P$-a.e., Eq. (13) `\label{eq:red}`),
$$(I_P(Y; \hat{Y}_c))_{\mathbb{R}} + (I_P(Y; \hat{Y}_s))_{\mathbb{R}}
  \le (I_P(Y; \hat{G}_c))_{\mathbb{R}} + (I_P(Y; f_{\theta_s}(\hat{G}_s)))_{\mathbb{R}}
  \le \mathrm{RIG}_\cap^{\mathrm{can}}(P) \le \mathcal{J}_{\mathrm{RIG}}(P).$$ -/
theorem two_branch_rig_canonical_lower_bound_chain
    [Finite Y] [Nonempty Y] [Finite GC] [Nonempty GC] [Finite GS]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace YC] [MeasurableSpace YS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    {predC : GC → YC} (hpredC : Measurable predC)
    {fThetaC : GC → U} {fThetaS : GS → U} (hAlign : ∀ᵐ z ∂P, fThetaC z.2.1 = fThetaS z.2.2)
    {gPhiS : U → YS} (hgPhiS : Measurable gPhiS) :
    ((mutualInfoRV coordY (predC ∘ coordA) P).toReal +
        (mutualInfoRV coordY ((gPhiS ∘ fThetaS) ∘ coordB) P).toReal ≤
      (mutualInfoRV coordY coordA P).toReal +
        (mutualInfoRV coordY (fThetaS ∘ coordB) P).toReal) ∧
    ((mutualInfoRV coordY coordA P).toReal +
        (mutualInfoRV coordY (fThetaS ∘ coordB) P).toReal ≤
      rigIntersectionObjectiveCanonical P) ∧
    (rigIntersectionObjectiveCanonical P ≤ rigObjective P) :=
  ⟨add_le_add (toReal_mutualInfoRV_predC_le P hpredC)
      (toReal_mutualInfoRV_predS_le_repS_of_measurable P fThetaS hgPhiS),
    add_le_add_right (toReal_mutualInfoRV_repS_le_intersectionInfoCanonical P hAlign) _,
    rigIntersectionObjectiveCanonical_le_rigObjective P⟩

/-- **Combined two-branch prediction lower bound on the RIG objective
(Section 3.1 Step 2, lines 438–441)**:
under $f_{\theta_c}(\hat{G}_c) = f_{\theta_s}(\hat{G}_s)$ ($P$-a.e.),
$(I_P(Y; \hat{Y}_c))_{\mathbb{R}} + (I_P(Y; \hat{Y}_s))_{\mathbb{R}} \le
\mathcal{J}_{\mathrm{RIG}}(P)$. -/
theorem two_branch_prediction_le_rigObjective
    [Finite Y] [Nonempty Y] [Finite GC] [Nonempty GC] [Finite GS] [Finite U]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace YC] [MeasurableSpace YS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    {predC : GC → YC} (hpredC : Measurable predC)
    {fThetaC : GC → U} {fThetaS : GS → U} (hAlign : ∀ᵐ z ∂P, fThetaC z.2.1 = fThetaS z.2.2)
    {gPhiS : U → YS} (hgPhiS : Measurable gPhiS) :
    (mutualInfoRV coordY (predC ∘ coordA) P).toReal +
      (mutualInfoRV coordY ((gPhiS ∘ fThetaS) ∘ coordB) P).toReal ≤ rigObjective P := by
  obtain ⟨h1, h2, h3⟩ := two_branch_rig_lower_bound_chain P hpredC hAlign hgPhiS
  exact (h1.trans h2).trans h3

/-- **Codomain-independent combined two-branch prediction lower bound on the RIG objective
(Section 3.1 Step 2, lines 438–441)**:
for any measurable singleton codomain $U$ (no finiteness assumption on $U$), under
$f_{\theta_c}(\hat{G}_c) = f_{\theta_s}(\hat{G}_s)$ ($P$-a.e.),
$(I_P(Y; \hat{Y}_c))_{\mathbb{R}} + (I_P(Y; \hat{Y}_s))_{\mathbb{R}} \le
\mathcal{J}_{\mathrm{RIG}}(P)$. -/
theorem two_branch_prediction_le_rigObjective_canonical
    [Finite Y] [Nonempty Y] [Finite GC] [Nonempty GC] [Finite GS]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace YC] [MeasurableSpace YS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    {predC : GC → YC} (hpredC : Measurable predC)
    {fThetaC : GC → U} {fThetaS : GS → U} (hAlign : ∀ᵐ z ∂P, fThetaC z.2.1 = fThetaS z.2.2)
    {gPhiS : U → YS} (hgPhiS : Measurable gPhiS) :
    (mutualInfoRV coordY (predC ∘ coordA) P).toReal +
      (mutualInfoRV coordY ((gPhiS ∘ fThetaS) ∘ coordB) P).toReal ≤ rigObjective P := by
  obtain ⟨h1, h2, h3⟩ := two_branch_rig_canonical_lower_bound_chain P hpredC hAlign hgPhiS
  exact (h1.trans h2).trans h3

/-- Random-variable formulation of the two-branch prediction lower bound on the RIG objective:
if $f_{\theta_c}(\hat{g}_c(\omega)) = f_{\theta_s}(\hat{g}_s(\omega))$ for $P$-almost every
$\omega$, then
$(I_P(y; \mathrm{predC} \circ \hat{g}_c))_{\mathbb{R}} +
(I_P(y; g_{\phi_s} \circ f_{\theta_s} \circ \hat{g}_s))_{\mathbb{R}} \le
\mathcal{J}_{\mathrm{RIG}}(y, \hat{g}_c, \hat{g}_s; P)$. -/
theorem two_branch_prediction_le_rigObjectiveRV
    [Finite Y] [Nonempty Y] [Finite GC] [Nonempty GC] [Finite GS] [Finite U]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace YC] [MeasurableSpace YS]
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P)
    {predC : GC → YC} (hpredC : Measurable predC) {fThetaC : GC → U} {fThetaS : GS → U}
    (hAlign : ∀ᵐ ω ∂P, fThetaC (gHatC ω) = fThetaS (gHatS ω))
    {gPhiS : U → YS} (hgPhiS : Measurable gPhiS) :
    (mutualInfoRV y (predC ∘ gHatC) P).toReal +
      (mutualInfoRV y ((gPhiS ∘ fThetaS) ∘ gHatS) P).toReal ≤
      rigObjectiveRV y gHatC gHatS P := by
  let JL := jointLaw y gHatC gHatS P
  have hJL_meas : AEMeasurable (fun ω ↦ (y ω, gHatC ω, gHatS ω)) P := hy.prodMk (hC.prodMk hS)
  have _ : IsProbabilityMeasure JL := by dsimp only [JL]; rw [jointLaw_def]; infer_instance
  have hAlign' : ∀ᵐ z ∂JL, fThetaC z.2.1 = fThetaS z.2.2 := by
    dsimp only [JL]; rw [jointLaw_def, ae_map_iff hJL_meas MeasurableSet.of_discrete]; exact hAlign
  have hmiC : mutualInfoRV y (predC ∘ gHatC) P = mutualInfoRV coordY (predC ∘ coordA) JL := by
    dsimp only [JL]; rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_coordY.prodMk (hpredC.comp measurable_coordA)).aemeasurable hJL_meas]; rfl
  have hmiS : mutualInfoRV y ((gPhiS ∘ fThetaS) ∘ gHatS) P =
      mutualInfoRV coordY ((gPhiS ∘ fThetaS) ∘ coordB) JL := by
    dsimp only [JL]; rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_coordY.prodMk
          ((hgPhiS.comp Measurable.of_discrete).comp measurable_coordB)).aemeasurable hJL_meas]
    rfl
  rw [hmiC, hmiS, rigObjectiveRV_def]
  exact two_branch_prediction_le_rigObjective JL hpredC hAlign' hgPhiS

/-- Codomain-independent random-variable formulation of the two-branch prediction lower bound on
the RIG objective (no finiteness assumption on $U$):
if $f_{\theta_c}(\hat{g}_c(\omega)) = f_{\theta_s}(\hat{g}_s(\omega))$ for $P$-almost every
$\omega$, then
$(I_P(y; \mathrm{predC} \circ \hat{g}_c))_{\mathbb{R}} +
(I_P(y; g_{\phi_s} \circ f_{\theta_s} \circ \hat{g}_s))_{\mathbb{R}} \le
\mathcal{J}_{\mathrm{RIG}}(y, \hat{g}_c, \hat{g}_s; P)$. -/
theorem two_branch_prediction_le_rigObjectiveRV_canonical
    [Finite Y] [Nonempty Y] [Finite GC] [Nonempty GC] [Finite GS]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace YC] [MeasurableSpace YS]
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P)
    {predC : GC → YC} (hpredC : Measurable predC) {fThetaC : GC → U} {fThetaS : GS → U}
    (hAlign : ∀ᵐ ω ∂P, fThetaC (gHatC ω) = fThetaS (gHatS ω))
    {gPhiS : U → YS} (hgPhiS : Measurable gPhiS) :
    (mutualInfoRV y (predC ∘ gHatC) P).toReal +
      (mutualInfoRV y ((gPhiS ∘ fThetaS) ∘ gHatS) P).toReal ≤
      rigObjectiveRV y gHatC gHatS P := by
  let JL := jointLaw y gHatC gHatS P
  have hJL_meas : AEMeasurable (fun ω ↦ (y ω, gHatC ω, gHatS ω)) P := hy.prodMk (hC.prodMk hS)
  have _ : IsProbabilityMeasure JL := by dsimp only [JL]; rw [jointLaw_def]; infer_instance
  have hAlign' : ∀ᵐ z ∂JL, fThetaC z.2.1 = fThetaS z.2.2 := by
    dsimp only [JL]; rw [jointLaw_def, ae_map_iff hJL_meas MeasurableSet.of_discrete]; exact hAlign
  have hmiC : mutualInfoRV y (predC ∘ gHatC) P = mutualInfoRV coordY (predC ∘ coordA) JL := by
    dsimp only [JL]; rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_coordY.prodMk (hpredC.comp measurable_coordA)).aemeasurable hJL_meas]; rfl
  have hmiS : mutualInfoRV y ((gPhiS ∘ fThetaS) ∘ gHatS) P =
      mutualInfoRV coordY ((gPhiS ∘ fThetaS) ∘ coordB) JL := by
    dsimp only [JL]; rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_coordY.prodMk
          ((hgPhiS.comp Measurable.of_discrete).comp measurable_coordB)).aemeasurable hJL_meas]
    rfl
  rw [hmiC, hmiS, rigObjectiveRV_def]
  exact two_branch_prediction_le_rigObjective_canonical JL hpredC hAlign' hgPhiS

end LowerBoundChainTheorems

end VariationalLowerBoundChain

/-! ### Section 2: Eq. (13) Optimization and Finite Canonical Attainment -/

section Eq13Optimization

section Eq13Defs

variable {Y GC GS : Type*} [MeasurableSpace Y] [MeasurableSpace GC] [MeasurableSpace GS]

/-- **Eq. (13) feasible alignment pair set (`\label{eq:red}`, `main.tex` lines 403–406)**:
measurable pairs $(f_{\theta_c}, f_{\theta_s}) \in (\mathrm{GC} \to U) \times (\mathrm{GS} \to U)$
satisfying $f_{\theta_c}(\hat{G}_c) = f_{\theta_s}(\hat{G}_s)$ $P$-almost everywhere. -/
def eq13FeasibleSet (P : Measure (Y × GC × GS)) (U : Type*) [MeasurableSpace U] :
    Set ((GC → U) × (GS → U)) :=
  {p | Measurable p.1 ∧ Measurable p.2 ∧ ∀ᵐ z ∂P, p.1 z.2.1 = p.2 z.2.2}

/-- Definitional unfolding of `eq13FeasibleSet`. -/
lemma eq13FeasibleSet_def (P : Measure (Y × GC × GS)) (U : Type*) [MeasurableSpace U] :
    eq13FeasibleSet P U =
      {p | Measurable p.1 ∧ Measurable p.2 ∧ ∀ᵐ z ∂P, p.1 z.2.1 = p.2 z.2.2} := by rfl

/-- Membership characterization for `eq13FeasibleSet`. -/
@[simp, grind =] lemma mem_eq13FeasibleSet_iff (P : Measure (Y × GC × GS)) (U : Type*)
    [MeasurableSpace U] (p : (GC → U) × (GS → U)) :
    p ∈ eq13FeasibleSet P U ↔
      Measurable p.1 ∧ Measurable p.2 ∧ ∀ᵐ z ∂P, p.1 z.2.1 = p.2 z.2.2 := by rfl

/-- Any constant pair `(fun _ ↦ u, fun _ ↦ u)` lies in `eq13FeasibleSet P U`. -/
theorem const_pair_mem_eq13FeasibleSet (P : Measure (Y × GC × GS)) {U : Type*}
    [MeasurableSpace U] (u : U) :
    ((fun _ : GC ↦ u), (fun _ : GS ↦ u)) ∈ eq13FeasibleSet P U := by
  rw [mem_eq13FeasibleSet_iff]
  exact ⟨measurable_const, measurable_const, Filter.Eventually.of_forall fun _ ↦ rfl⟩

/-- For any nonempty codomain $U$, `eq13FeasibleSet P U` is nonempty. -/
theorem eq13FeasibleSet_nonempty (P : Measure (Y × GC × GS)) (U : Type*) [MeasurableSpace U]
    [Nonempty U] :
    (eq13FeasibleSet P U).Nonempty :=
  ⟨(fun _ ↦ Classical.arbitrary U, fun _ ↦ Classical.arbitrary U),
    const_pair_mem_eq13FeasibleSet P (Classical.arbitrary U)⟩

/-- **Eq. (13) optimality predicate (`\label{eq:red}`, `main.tex` lines 403–406)**:
$p = (f_{\theta_c}, f_{\theta_s})$ lies in `eq13FeasibleSet P U` and maximizes
$I_P(Y; f_{\theta_s}(\hat{G}_s))$ in `ℝ≥0∞` over `eq13FeasibleSet P U`. -/
def IsEq13Optimal (P : Measure (Y × GC × GS)) (U : Type*) [MeasurableSpace U]
    (p : (GC → U) × (GS → U)) : Prop :=
  p ∈ eq13FeasibleSet P U ∧
    ∀ p' ∈ eq13FeasibleSet P U,
      mutualInfoRV coordY (p'.2 ∘ coordB) P ≤ mutualInfoRV coordY (p.2 ∘ coordB) P

/-- Definitional unfolding of `IsEq13Optimal`. -/
lemma isEq13Optimal_def (P : Measure (Y × GC × GS)) (U : Type*) [MeasurableSpace U]
    (p : (GC → U) × (GS → U)) :
    IsEq13Optimal P U p =
      (p ∈ eq13FeasibleSet P U ∧
        ∀ p' ∈ eq13FeasibleSet P U,
          mutualInfoRV coordY (p'.2 ∘ coordB) P ≤ mutualInfoRV coordY (p.2 ∘ coordB) P) := by
  rfl

/-- Characterization of `IsEq13Optimal`. -/
theorem isEq13Optimal_iff (P : Measure (Y × GC × GS)) (U : Type*) [MeasurableSpace U]
    (p : (GC → U) × (GS → U)) :
    IsEq13Optimal P U p ↔
      p ∈ eq13FeasibleSet P U ∧
        ∀ p' ∈ eq13FeasibleSet P U,
          mutualInfoRV coordY (p'.2 ∘ coordB) P ≤ mutualInfoRV coordY (p.2 ∘ coordB) P := by
  rfl

end Eq13Defs

section Eq13Attainment

variable {Ω Y GC GS U : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace GC] [MeasurableSingletonClass GC]
  [MeasurableSpace GS] [MeasurableSingletonClass GS]

omit [MeasurableSingletonClass GC] in
private lemma mutualInfoRV_comp_coordB_eq13_ne_top [Finite Y] [Finite GS] [MeasurableSpace U]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] (fB : GS → U) :
    mutualInfoRV coordY (fB ∘ coordB) P ≠ ∞ := by
  have hle : mutualInfoRV (id ∘ coordY) (fB ∘ coordB) P ≤ mutualInfoRV coordY coordB P :=
    mutualInfoRV_comp_le measurable_coordY.aemeasurable measurable_coordB.aemeasurable
      measurable_id Measurable.of_discrete
  exact ne_top_of_le_ne_top (mutualInfoRV_ne_top_of_fintype coordY coordB P) hle

omit [MeasurableSingletonClass GC] in
/-- On finite discrete spaces, `IsEq13Optimal` is equivalent to real-valued mutual-information
optimality over `eq13FeasibleSet P U` (for any measurable codomain $U$). -/
theorem isEq13Optimal_iff_toReal_le [Finite Y] [Finite GS] [MeasurableSpace U]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] (p : (GC → U) × (GS → U)) :
    IsEq13Optimal P U p ↔
      p ∈ eq13FeasibleSet P U ∧
        ∀ p' ∈ eq13FeasibleSet P U,
          (mutualInfoRV coordY (p'.2 ∘ coordB) P).toReal ≤
            (mutualInfoRV coordY (p.2 ∘ coordB) P).toReal := by
  rw [isEq13Optimal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p' _ ↦ ?_
  exact (ENNReal.toReal_le_toReal (mutualInfoRV_comp_coordB_eq13_ne_top P p'.2)
    (mutualInfoRV_comp_coordB_eq13_ne_top P p.2)).symm

omit [MeasurableSingletonClass Y] [MeasurableSingletonClass GC]
  [MeasurableSingletonClass GS] in
/-- For every feasible pair `p ∈ eq13FeasibleSet P U`, optimizing
`mutualInfoRV coordY (p.2 ∘ coordB) P` is equivalent to optimizing
`mutualInfoRV coordY (p.1 ∘ coordA) P` in `ℝ≥0∞`. -/
theorem isEq13Optimal_iff_first_le [MeasurableSpace U] (P : Measure (Y × GC × GS))
    (p : (GC → U) × (GS → U)) :
    IsEq13Optimal P U p ↔
      p ∈ eq13FeasibleSet P U ∧
        ∀ p' ∈ eq13FeasibleSet P U,
          mutualInfoRV coordY (p'.1 ∘ coordA) P ≤ mutualInfoRV coordY (p.1 ∘ coordA) P := by
  rw [isEq13Optimal_iff]
  refine and_congr_right fun hp ↦ forall₂_congr fun p' hp' ↦ ?_
  rw [mem_eq13FeasibleSet_iff] at hp hp'
  rw [mutualInfoRV_fThetaS_eq_fThetaC_of_ae_eq P hp.2.2,
    mutualInfoRV_fThetaS_eq_fThetaC_of_ae_eq P hp'.2.2]

/-- On finite spaces with a finite measurable singleton codomain $U$, any Eq. (13)-optimal pair
attains the fixed-codomain intersection information
$\mathrm{Red}_\cap(Y : \hat{G}_c, \hat{G}_s; U)$, and conversely any feasible pair attaining it
is Eq. (13)-optimal. -/
theorem isEq13Optimal_iff_eq_intersectionInfo [Finite Y] [Finite GC] [Finite GS]
    [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] (p : (GC → U) × (GS → U)) :
    IsEq13Optimal P U p ↔
      p ∈ eq13FeasibleSet P U ∧
        (mutualInfoRV coordY (p.2 ∘ coordB) P).toReal = intersectionInfo P U := by
  rw [isEq13Optimal_iff_toReal_le]
  constructor
  · rintro ⟨hp, hmax⟩
    refine ⟨hp, le_antisymm (toReal_mutualInfoRV_repS_le_intersectionInfo P hp.2.2) ?_⟩
    rw [intersectionInfo_def]
    refine Real.sSup_le ?_ ENNReal.toReal_nonneg
    rintro r ⟨fA, fB, _, _, _, hae, rfl⟩
    have hmem : (fA, fB) ∈ eq13FeasibleSet P U :=
      ⟨Measurable.of_discrete, Measurable.of_discrete, hae⟩
    have hEq := congrArg ENNReal.toReal (mutualInfoRV_fThetaS_eq_fThetaC_of_ae_eq P hae)
    exact hEq ▸ hmax (fA, fB) hmem
  · rintro ⟨hp, hval⟩
    refine ⟨hp, fun p' hp' ↦ ?_⟩
    exact hval ▸ toReal_mutualInfoRV_repS_le_intersectionInfo P hp'.2.2

/-- Any Eq. (13)-feasible pair into any measurable singleton codomain $U$ attaining
`intersectionInfoCanonical P` is Eq. (13)-optimal over $U$. -/
theorem isEq13Optimal_of_eq_intersectionInfoCanonical [Finite Y] [Finite GC] [Finite GS]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] {p : (GC → U) × (GS → U)}
    (hp : p ∈ eq13FeasibleSet P U)
    (hval : (mutualInfoRV coordY (p.2 ∘ coordB) P).toReal = intersectionInfoCanonical P) :
    IsEq13Optimal P U p := by
  rw [isEq13Optimal_iff_toReal_le]
  refine ⟨hp, fun p' hp' ↦ ?_⟩
  exact hval ▸ toReal_mutualInfoRV_repS_le_intersectionInfoCanonical P hp'.2.2

/-- **Existence of an Eq. (13)-optimal solution attaining canonical intersection information
(`\label{eq:red}`, `main.tex` lines 403–406)**:
over the canonical finite alphabet `U := Fin (Fintype.card GC + 1)`, there exists an
Eq. (13)-optimal pair $p^* = (f_{\theta_c}^*, f_{\theta_s}^*)$ such that
$(I_P(Y; f_{\theta_s}^*(\hat{G}_s)))_{\mathbb{R}} =
\mathrm{Red}_\cap^{\mathrm{can}}(Y : \hat{G}_c, \hat{G}_s)$. -/
theorem exists_eq13Optimal_attaining_intersectionInfoCanonical
    [Finite Y] [Fintype GC] [Finite GS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] :
    ∃ pOpt : (GC → Fin (Fintype.card GC + 1)) × (GS → Fin (Fintype.card GC + 1)),
      IsEq13Optimal P (Fin (Fintype.card GC + 1)) pOpt ∧
        (mutualInfoRV coordY (pOpt.2 ∘ coordB) P).toReal = intersectionInfoCanonical P := by
  classical
  let U := Fin (Fintype.card GC + 1)
  let _ : Fintype GS := Fintype.ofFinite GS
  let S : Finset ((GC → U) × (GS → U)) := Finset.univ.filter (· ∈ eq13FeasibleSet P U)
  have hSne : S.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := eq13FeasibleSet_nonempty P U
    exact ⟨p₀, Finset.mem_filter.2 ⟨Finset.mem_univ p₀, hp₀⟩⟩
  obtain ⟨pOpt, hpOpt_mem, hpOpt_max⟩ :=
    Finset.exists_max_image S (fun p ↦ (mutualInfoRV coordY (p.2 ∘ coordB) P).toReal) hSne
  have hpOpt_feas : pOpt ∈ eq13FeasibleSet P U := (Finset.mem_filter.1 hpOpt_mem).2
  have hOpt : IsEq13Optimal P U pOpt := (isEq13Optimal_iff_toReal_le P pOpt).2
    ⟨hpOpt_feas, fun p' hp' ↦ hpOpt_max p' (Finset.mem_filter.2 ⟨Finset.mem_univ p', hp'⟩)⟩
  refine ⟨pOpt, hOpt, ?_⟩
  rw [intersectionInfoCanonical_eq_intersectionInfo_fin]
  exact ((isEq13Optimal_iff_eq_intersectionInfo P pOpt).1 hOpt).2

/-- Random-variable formulation of `exists_eq13Optimal_attaining_intersectionInfoCanonical`:
there exists an Eq. (13)-optimal pair $p^*$ over `Fin (Fintype.card GC + 1)` attaining
$\mathrm{Red}_\cap^{\mathrm{can}}(y : \hat{g}_c, \hat{g}_s)$. -/
theorem exists_eq13Optimal_attaining_intersectionInfoCanonicalRV
    [Finite Y] [Fintype GC] [Finite GS]
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P) :
    ∃ pOpt : (GC → Fin (Fintype.card GC + 1)) × (GS → Fin (Fintype.card GC + 1)),
      IsEq13Optimal (jointLaw y gHatC gHatS P) (Fin (Fintype.card GC + 1)) pOpt ∧
        (mutualInfoRV y (pOpt.2 ∘ gHatS) P).toReal =
          intersectionInfoCanonicalRV y gHatC gHatS P := by
  have _ : IsProbabilityMeasure (jointLaw y gHatC gHatS P) := by
    have _ := hy.prodMk (hC.prodMk hS); rw [jointLaw_def]; infer_instance
  obtain ⟨pOpt, hOpt, hval⟩ :=
    exists_eq13Optimal_attaining_intersectionInfoCanonical (jointLaw y gHatC gHatS P)
  have hmi : mutualInfoRV y (pOpt.2 ∘ gHatS) P =
      mutualInfoRV coordY (pOpt.2 ∘ coordB) (jointLaw y gHatC gHatS P) := by
    rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_coordY.prodMk (Measurable.of_discrete.comp measurable_coordB)).aemeasurable
        (hy.prodMk (hC.prodMk hS))]
    rfl
  exact ⟨pOpt, hOpt, hmi ▸ intersectionInfoCanonicalRV_def y gHatC gHatS P ▸ hval⟩

/-- Any Eq. (13)-optimal pair attaining canonical intersection information realizes the canonical
surrogate RIG objective $\mathrm{RIG}_\cap^{\mathrm{can}}(P) \le \mathcal{J}_{\mathrm{RIG}}(P)$. -/
theorem rigIntersectionObjectiveCanonical_eq_of_isEq13Optimal
    [Finite Y] [Fintype GC] [Finite GS]
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    {pOpt : (GC → Fin (Fintype.card GC + 1)) × (GS → Fin (Fintype.card GC + 1))}
    (hOpt : IsEq13Optimal P (Fin (Fintype.card GC + 1)) pOpt) :
    (mutualInfoRV coordY coordA P).toReal +
        (mutualInfoRV coordY (pOpt.2 ∘ coordB) P).toReal =
      rigIntersectionObjectiveCanonical P := by
  have hval := ((isEq13Optimal_iff_eq_intersectionInfo P pOpt).1 hOpt).2
  rw [rigIntersectionObjectiveCanonical_def, intersectionInfoCanonical_eq_intersectionInfo_fin,
    hval]

/-- Concrete non-vacuity witness on `Bool` showing an Eq. (13)-optimal pair over
`Fin (Fintype.card Bool + 1)` attaining strictly positive canonical intersection information
$\log 2 > 0$. -/
theorem exists_bool_eq13Optimal_witness :
    ∃ (P : Measure (Bool × Bool × Bool))
      (pOpt : (Bool → Fin (Fintype.card Bool + 1)) ×
        (Bool → Fin (Fintype.card Bool + 1))),
      IsProbabilityMeasure P ∧
        IsEq13Optimal P (Fin (Fintype.card Bool + 1)) pOpt ∧
        (mutualInfoRV coordY (pOpt.2 ∘ coordB) P).toReal = Real.log 2 ∧
        0 < (mutualInfoRV coordY (pOpt.2 ∘ coordB) P).toReal := by
  obtain ⟨P, hP, _, _, hred, _, _, hint⟩ := exists_bool_pure_redundancy_witness
  have hcan : intersectionInfoCanonical P = Real.log 2 :=
    le_antisymm ((intersectionInfoCanonical_le_brojaRedundantInfo P).trans_eq hred)
      (hint ▸ intersectionInfo_le_intersectionInfoCanonical P Bool)
  obtain ⟨pOpt, hpOpt, hval⟩ := exists_eq13Optimal_attaining_intersectionInfoCanonical P
  exact ⟨P, pOpt, hP, hpOpt, hval.trans hcan, (hval.trans hcan) ▸ Real.log_pos one_lt_two⟩

end Eq13Attainment

end Eq13Optimization

end Papers.arxiv_2512_06154

end
