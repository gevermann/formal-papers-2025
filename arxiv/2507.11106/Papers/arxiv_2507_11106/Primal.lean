module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Inmaculada Espejo, Raúl
   Páez, Antonio M. Rodríguez-Chía, "A Mathematical Optimization Approach to Multisphere
   Support Vector Data Description", arXiv:2507.11106, https://arxiv.org/abs/2507.11106.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Primal Multisphere Support Vector Data Description (MSVDD) and MISOCO Reformulation

Formalization of the primal mathematical optimization model $\mathrm{(F_{MSVDD})}$ from
Blanco, Espejo, Páez, and Rodríguez-Chía (`arXiv:2507.11106`, Sections 2 and 3), stated over a
general real normed/inner product feature space `H` (including Euclidean spaces
`EuclideanSpace ℝ (Fin d)` and infinite-dimensional Hilbert feature spaces) and finite sample and
sphere index types `ι` and `κ`.

## Main declarations

- `Papers.«arxiv-2507.11106».DetectionLabel`: outlier detection outcome (`regular` vs. `outlier`).
- `Papers.«arxiv-2507.11106».hypersphere`: closed Euclidean hypersphere
  $\mathbb{S}(\mathbf{c}, r) = \overline{B}(\mathbf{c}, r) = \{\mathbf{x} \in H : \|\mathbf{x} -
  \mathbf{c}\| \le r\}$.
- `Papers.«arxiv-2507.11106».svddUnconstrainedObj`,
  `Papers.«arxiv-2507.11106».IsSVDDPrimalFeasible`,
  `Papers.«arxiv-2507.11106».svddPrimalObj`,
  `Papers.«arxiv-2507.11106».svddDecisionRule`,
  `Papers.«arxiv-2507.11106».svddDecisionRule_eq_regular_iff_mem_closedBall`: single-sphere SVDD
  formulation, epigraph equivalence (`isMinOn_svddUnconstrainedObj_iff`), and ball decision rule.
- `Papers.«arxiv-2507.11106».msvddBigM`,
  `Papers.«arxiv-2507.11106».IsMSVDDPrimalFeasible`,
  `Papers.«arxiv-2507.11106».msvddPrimalObj`,
  `Papers.«arxiv-2507.11106».IsMSVDDPrimalOptimal`,
  `Papers.«arxiv-2507.11106».IsMSVDDBilinearFeasible`,
  `Papers.«arxiv-2507.11106».IsMSVDDBilinearOptimal`,
  `Papers.«arxiv-2507.11106».msvddDecisionRule`,
  `Papers.«arxiv-2507.11106».msvddDecisionRule_eq_regular_iff_mem_iUnion_closedBall`,
  `Papers.«arxiv-2507.11106».msvddSymmetryBreaking`: primal MSVDD model $\mathrm{(F_{MSVDD})}$,
  bilinear MSVDD formulation, decision rule, and symmetry-breaking constraints.
- `Papers.«arxiv-2507.11106».norm_sub_sq_le_msvddBigM_of_mem_convexHull`,
  `Papers.«arxiv-2507.11106».msvdd_bigM_constraint_iff_bilinear`,
  `Papers.«arxiv-2507.11106».isMSVDDBilinearFeasible_of_isMSVDDPrimalFeasible`,
  `Papers.«arxiv-2507.11106».isMSVDDPrimalFeasible_iff_bilinear`,
  `Papers.«arxiv-2507.11106».xi_eq_max_zero_sub_of_isMSVDDPrimalOptimal`,
  `Papers.«arxiv-2507.11106».msvdd_constraint_iff_mem_rotatedSecondOrderCone`,
  `Papers.«arxiv-2507.11106».msvdd_constraint_iff_mem_secondOrderCone`,
  `Papers.«arxiv-2507.11106».isMSVDDPrimalFeasible_iff_secondOrderCone`: convex-hull big-$M$
  validity, McCormick envelope and bilinear feasibility equivalences, optimal slack identity, and
  Mixed-Integer Second-Order Cone (MISOCO) reformulations.

## Source correspondence

Anchored to `MSVDD_arxiv.tex` (`arXiv:2507.11106`):
- Section `\label{sec:prelim}` (eqs. (1)–(6)): `hypersphere`, `svddUnconstrainedObj`,
  `IsSVDDPrimalFeasible`, `svddPrimalObj`, `isMinOn_svddUnconstrainedObj_iff`,
  `svddDecisionRule`, `svddDecisionRule_eq_regular_iff_mem_closedBall`.
- Section `\label{sec:msvdd}` (`\label{msvdd:obj}`–`\label{ctr:9_0}`, bilinear formulation, Remark
  3.1, symmetry-breaking inequalities): `msvddBigM`, `IsMSVDDPrimalFeasible`, `msvddPrimalObj`,
  `IsMSVDDPrimalOptimal`, `IsMSVDDBilinearFeasible`, `IsMSVDDBilinearOptimal`,
  `msvddDecisionRule`, `msvddDecisionRule_eq_regular_iff_mem_iUnion_closedBall`,
  `msvddSymmetryBreaking`, `msvdd_bigM_constraint_iff_bilinear`,
  `isMSVDDBilinearFeasible_of_isMSVDDPrimalFeasible`, `isMSVDDPrimalFeasible_iff_bilinear`,
  `xi_eq_max_zero_sub_of_isMSVDDPrimalOptimal`, `msvdd_constraint_iff_mem_rotatedSecondOrderCone`,
  `msvdd_constraint_iff_mem_secondOrderCone`, `isMSVDDPrimalFeasible_iff_secondOrderCone`.

## Formalization notes

None in this module; see `Papers/arxiv-2507.11106/README.md` (`## Formalization Notes`) for
notes on Proposition 3.2, Proposition 3.3, Proposition 3.4, and the big-$M$ sign in Theorem 3.1.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_11106

/-! ### Detection Labels and Euclidean Hyperspheres -/

section Hypersphere

/-- Classification label produced by an SVDD or MSVDD outlier decision rule. -/
inductive DetectionLabel : Type
  | regular : DetectionLabel
  | outlier : DetectionLabel
  deriving DecidableEq, Repr

/-- Closed Euclidean hypersphere $\mathbb{S}(\mathbf{c}, r) = \overline{B}(\mathbf{c}, r)$
in a pseudometric space `H`. -/
abbrev hypersphere {H : Type*} [PseudoMetricSpace H] (c : H) (r : ℝ) : Set H :=
  Metric.closedBall c r

lemma hypersphere_eq_closedBall {H : Type*} [PseudoMetricSpace H] (c : H) (r : ℝ) :
    hypersphere c r = Metric.closedBall c r := rfl

lemma hypersphere_def {H : Type*} [NormedAddCommGroup H] (c : H) (r : ℝ) :
    hypersphere c r = {x : H | ‖x - c‖ ≤ r} := by
  ext x
  simp [Metric.mem_closedBall, dist_eq_norm]

lemma mem_hypersphere_iff {H : Type*} [NormedAddCommGroup H]
    {c x : H} {r : ℝ} :
    x ∈ hypersphere c r ↔ ‖x - c‖ ≤ r :=
  Metric.mem_closedBall.trans (by rw [dist_eq_norm])

/-- For nonnegative radius $r \ge 0$, membership in `hypersphere c r` is equivalent to the
squared-norm bound $\|\mathbf{x} - \mathbf{c}\|^2 \le r^2$. -/
theorem mem_hypersphere_iff_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    {c x : H} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ hypersphere c r ↔ ‖x - c‖ ^ 2 ≤ r ^ 2 := by
  rw [mem_hypersphere_iff]
  exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
    fun h ↦ (sq_le_sq₀ (norm_nonneg _) hr).mp h⟩

end Hypersphere

/-! ### Classical Single-Sphere SVDD -/

section SingleSVDD

variable {ι H : Type*} [NormedAddCommGroup H]

/-- Unconstrained single-sphere SVDD goodness measure
$R + \sum_{i \in N} C \max\{0, \|\mathbf{x}_i - \mathbf{c}\|^2 - R\}$. -/
noncomputable def svddUnconstrainedObj [Fintype ι] (x : ι → H) (C R : ℝ) (c : H) : ℝ :=
  R + ∑ i : ι, C * max 0 (‖x i - c‖ ^ 2 - R)

lemma svddUnconstrainedObj_def [Fintype ι] (x : ι → H) (C R : ℝ) (c : H) :
    svddUnconstrainedObj x C R c = R + ∑ i : ι, C * max 0 (‖x i - c‖ ^ 2 - R) := rfl

/-- Primal feasibility predicate for single-sphere SVDD with squared radius $R$, center
$\mathbf{c}$, and slack variables $\xi_i$. -/
def IsSVDDPrimalFeasible (x : ι → H) (R : ℝ) (c : H) (ξ : ι → ℝ) : Prop :=
  0 ≤ R ∧ (∀ i : ι, 0 ≤ ξ i) ∧ ∀ i : ι, ‖x i - c‖ ^ 2 ≤ R + ξ i

lemma isSVDDPrimalFeasible_def (x : ι → H) (R : ℝ) (c : H) (ξ : ι → ℝ) :
    IsSVDDPrimalFeasible x R c ξ =
      (0 ≤ R ∧ (∀ i : ι, 0 ≤ ξ i) ∧ ∀ i : ι, ‖x i - c‖ ^ 2 ≤ R + ξ i) := rfl

/-- Single-sphere SVDD slack-form primal objective $R + C \sum_{i \in N} \xi_i$. -/
def svddPrimalObj [Fintype ι] (C R : ℝ) (ξ : ι → ℝ) : ℝ :=
  R + C * ∑ i : ι, ξ i

lemma svddPrimalObj_def [Fintype ι] (C R : ℝ) (ξ : ι → ℝ) :
    svddPrimalObj C R ξ = R + C * ∑ i : ι, ξ i := rfl

/-- Single-sphere SVDD outlier decision rule classifying $\mathbf{y}$ as `regular` iff
$\|\mathbf{y} - \mathbf{c}^*\|^2 \le R^*$. -/
noncomputable def svddDecisionRule (c : H) (R : ℝ) (y : H) : DetectionLabel :=
  if ‖y - c‖ ^ 2 ≤ R then DetectionLabel.regular else DetectionLabel.outlier

lemma svddDecisionRule_def (c : H) (R : ℝ) (y : H) :
    svddDecisionRule c R y =
      if ‖y - c‖ ^ 2 ≤ R then DetectionLabel.regular else DetectionLabel.outlier := rfl

/-- For nonnegative squared radius $R \ge 0$, the single-sphere SVDD decision rule classifies
$\mathbf{y}$ as `regular` if and only if $\mathbf{y} \in \overline{B}(\mathbf{c}, \sqrt{R})$. -/
theorem svddDecisionRule_eq_regular_iff_mem_closedBall {c y : H} {R : ℝ} (hR : 0 ≤ R) :
    svddDecisionRule c R y = DetectionLabel.regular ↔
      y ∈ Metric.closedBall c (Real.sqrt R) := by
  rw [svddDecisionRule_def, Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖y - c‖ ^ 2 ≤ R ↔ ‖y - c‖ ≤ Real.sqrt R := by
    calc
      ‖y - c‖ ^ 2 ≤ R ↔ ‖y - c‖ ^ 2 ≤ (Real.sqrt R) ^ 2 := by rw [Real.sq_sqrt hR]
      _ ↔ ‖y - c‖ ≤ Real.sqrt R := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg R)
  rw [← hsq]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- For $C \ge 0$ and any primal feasible $(R, \mathbf{c}, \boldsymbol{\xi})$, the unconstrained
SVDD objective at $(R, \mathbf{c})$ never exceeds the slack-form objective. -/
theorem svddUnconstrainedObj_le_svddPrimalObj [Fintype ι] {x : ι → H} {C R : ℝ} {c : H}
    {ξ : ι → ℝ} (hC : 0 ≤ C) (hfeas : IsSVDDPrimalFeasible x R c ξ) :
    svddUnconstrainedObj x C R c ≤ svddPrimalObj C R ξ := by
  rcases hfeas with ⟨_, hξ, hball⟩
  rw [svddUnconstrainedObj_def, svddPrimalObj_def, Finset.mul_sum]
  gcongr with i _
  exact max_le (hξ i) (by linarith [hball i])

/-- Given $R \ge 0$ and $\mathbf{c} \in H$, choosing minimal slacks
$\xi_i = \max\{0, \|\mathbf{x}_i - \mathbf{c}\|^2 - R\}$ yields a primal feasible tuple whose
slack objective equals `svddUnconstrainedObj x C R c`. -/
theorem exists_isSVDDPrimalFeasible_eq_svddUnconstrainedObj [Fintype ι] (x : ι → H) (C : ℝ)
    {R : ℝ} (hR : 0 ≤ R) (c : H) :
    ∃ ξ : ι → ℝ, IsSVDDPrimalFeasible x R c ξ ∧
      svddPrimalObj C R ξ = svddUnconstrainedObj x C R c := by
  refine ⟨fun i ↦ max 0 (‖x i - c‖ ^ 2 - R), ⟨hR, fun _ ↦ le_max_left _ _, fun i ↦ ?_⟩, ?_⟩
  · have h := le_max_right (0 : ℝ) (‖x i - c‖ ^ 2 - R)
    linarith
  · rw [svddPrimalObj_def, svddUnconstrainedObj_def, Finset.mul_sum]

/-- Exact equivalence between minimizing the unconstrained SVDD objective over $R \ge 0$,
$\mathbf{c} \in H$ and minimizing the slack-constrained SVDD primal problem for $C \ge 0$. -/
theorem isMinOn_svddUnconstrainedObj_iff [Fintype ι] {x : ι → H} {C : ℝ} (hC : 0 ≤ C)
    {R : ℝ} (hR : 0 ≤ R) {c : H} :
    (∀ R' c', 0 ≤ R' → svddUnconstrainedObj x C R c ≤ svddUnconstrainedObj x C R' c') ↔
      ∃ ξ : ι → ℝ, IsSVDDPrimalFeasible x R c ξ ∧
        ∀ R' c' ξ', IsSVDDPrimalFeasible x R' c' ξ' →
          svddPrimalObj C R ξ ≤ svddPrimalObj C R' ξ' := by
  constructor
  · intro hmin
    obtain ⟨ξ, hfeas, hobj⟩ := exists_isSVDDPrimalFeasible_eq_svddUnconstrainedObj x C hR c
    refine ⟨ξ, hfeas, fun R' c' ξ' hfeas' ↦ ?_⟩
    rw [hobj]
    exact (hmin R' c' hfeas'.1).trans (svddUnconstrainedObj_le_svddPrimalObj hC hfeas')
  · rintro ⟨ξ, hfeas, hopt⟩ R' c' hR'
    obtain ⟨ξ', hfeas', hobj'⟩ := exists_isSVDDPrimalFeasible_eq_svddUnconstrainedObj x C hR' c'
    calc
      svddUnconstrainedObj x C R c ≤ svddPrimalObj C R ξ :=
        svddUnconstrainedObj_le_svddPrimalObj hC hfeas
      _ ≤ svddPrimalObj C R' ξ' := hopt R' c' ξ' hfeas'
      _ = svddUnconstrainedObj x C R' c' := hobj'

end SingleSVDD

/-! ### Primal Multisphere SVDD Formulation $\mathrm{(F_{MSVDD})}$ -/

section PrimalMSVDD

variable {ι κ H : Type*} [NormedAddCommGroup H]

/-- Big-$M$ constant $\Delta_i := \max_{i' \in N} \|\mathbf{x}_i - \mathbf{x}_{i'}\|^2$ for
observation $i \in \iota$ in the primal MSVDD formulation. -/
noncomputable def msvddBigM [Fintype ι] (x : ι → H) (i : ι) : ℝ :=
  Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun i' ↦ ‖x i - x i'‖ ^ 2

lemma msvddBigM_def [Fintype ι] (x : ι → H) (i : ι) :
    msvddBigM x i = Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun i' ↦ ‖x i - x i'‖ ^ 2 := rfl

/-- Pairwise squared distance $\|\mathbf{x}_i - \mathbf{x}_{i'}\|^2$ is bounded above by
`msvddBigM x i`. -/
theorem norm_sub_sq_le_msvddBigM [Fintype ι] (x : ι → H) (i i' : ι) :
    ‖x i - x i'‖ ^ 2 ≤ msvddBigM x i :=
  Finset.le_sup' (fun k ↦ ‖x i - x k‖ ^ 2) (Finset.mem_univ i')

/-- `msvddBigM x i` is nonnegative for every $i \in \iota$. -/
theorem msvddBigM_nonneg [Fintype ι] (x : ι → H) (i : ι) : 0 ≤ msvddBigM x i :=
  (sq_nonneg _).trans (norm_sub_sq_le_msvddBigM x i i)

/-- For any center $\mathbf{c}$ in the convex hull of $\{\mathbf{x}_{i'} : i' \in \iota\}$,
$\|\mathbf{x}_i - \mathbf{c}\|^2 \le \Delta_i$, certifying validity of the big-$M$ constant
$\Delta_i$. -/
theorem norm_sub_sq_le_msvddBigM_of_mem_convexHull [Fintype ι] [NormedSpace ℝ H]
    (x : ι → H) (i : ι) {c : H} (hc : c ∈ convexHull ℝ (Set.range x)) :
    ‖x i - c‖ ^ 2 ≤ msvddBigM x i := by
  have hconv : Convex ℝ {y : H | ‖x i - y‖ ^ 2 ≤ msvddBigM x i} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    have hlin : x i - (a • y₁ + b • y₂) = a • (x i - y₁) + b • (x i - y₂) := by
      calc
        x i - (a • y₁ + b • y₂) = (a + b) • x i - (a • y₁ + b • y₂) := by rw [hab, one_smul]
        _ = a • (x i - y₁) + b • (x i - y₂) := by
          simp only [add_smul, smul_sub]
          abel
    have hnorm : ‖x i - (a • y₁ + b • y₂)‖ ≤ a * ‖x i - y₁‖ + b * ‖x i - y₂‖ := by
      rw [hlin]
      calc
        ‖a • (x i - y₁) + b • (x i - y₂)‖ ≤ ‖a • (x i - y₁)‖ + ‖b • (x i - y₂)‖ :=
          norm_add_le _ _
        _ = a * ‖x i - y₁‖ + b * ‖x i - y₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖x i - (a • y₁ + b • y₂)‖ ^ 2 ≤ (a * ‖x i - y₁‖ + b * ‖x i - y₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hquad :
        (a * ‖x i - y₁‖ + b * ‖x i - y₂‖) ^ 2 ≤ a * ‖x i - y₁‖ ^ 2 + b * ‖x i - y₂‖ ^ 2 := by
      have hab' : b = 1 - a := by linarith
      subst hab'
      nlinarith [sq_nonneg (‖x i - y₁‖ - ‖x i - y₂‖), mul_nonneg ha hb]
    calc
      ‖x i - (a • y₁ + b • y₂)‖ ^ 2 ≤ a * ‖x i - y₁‖ ^ 2 + b * ‖x i - y₂‖ ^ 2 := hsq.trans hquad
      _ ≤ a * msvddBigM x i + b * msvddBigM x i :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
      _ = (a + b) * msvddBigM x i := by ring
      _ = msvddBigM x i := by rw [hab, one_mul]
  refine convexHull_min ?_ hconv hc
  rintro _ ⟨i', rfl⟩
  exact norm_sub_sq_le_msvddBigM x i i'

/-- Primal feasibility predicate for the Multisphere SVDD formulation $\mathrm{(F_{MSVDD})}$:
nonnegative squared radii $R_j \ge 0$, nonnegative outlier slacks $\xi_i \ge 0$, binary cluster
assignments $z_{ij} \in \{0, 1\}$ partitioning observations ($\sum_{j \in P} z_{ij} = 1$), and
big-$M$ linearized ball constraints
$\|\mathbf{x}_i - \mathbf{c}_j\|^2 \le R_j + \xi_i + \Delta_i (1 - z_{ij})$. -/
def IsMSVDDPrimalFeasible [Fintype κ] (x : ι → H) (Δ : ι → ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) : Prop :=
  (∀ j : κ, 0 ≤ R j) ∧
  (∀ i : ι, 0 ≤ ξ i) ∧
  (∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1) ∧
  (∀ i : ι, ∑ j : κ, z i j = 1) ∧
  (∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ R j + ξ i + Δ i * (1 - z i j))

lemma isMSVDDPrimalFeasible_def [Fintype κ] (x : ι → H) (Δ : ι → ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) :
    IsMSVDDPrimalFeasible x Δ R c ξ z =
      ((∀ j : κ, 0 ≤ R j) ∧ (∀ i : ι, 0 ≤ ξ i) ∧
        (∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1) ∧ (∀ i : ι, ∑ j : κ, z i j = 1) ∧
        (∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ R j + ξ i + Δ i * (1 - z i j))) := rfl

/-- Objective function $\sum_{j \in P} R_j + \sum_{i \in N} C \xi_i$ of $\mathrm{(F_{MSVDD})}$. -/
def msvddPrimalObj [Fintype ι] [Fintype κ] (C : ℝ) (R : κ → ℝ) (ξ : ι → ℝ) : ℝ :=
  ∑ j : κ, R j + ∑ i : ι, C * ξ i

lemma msvddPrimalObj_def [Fintype ι] [Fintype κ] (C : ℝ) (R : κ → ℝ) (ξ : ι → ℝ) :
    msvddPrimalObj C R ξ = ∑ j : κ, R j + ∑ i : ι, C * ξ i := rfl

/-- Global optimality predicate for the primal MSVDD formulation $\mathrm{(F_{MSVDD})}$. -/
def IsMSVDDPrimalOptimal [Fintype ι] [Fintype κ] (x : ι → H) (Δ : ι → ℝ) (C : ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) : Prop :=
  IsMSVDDPrimalFeasible x Δ R c ξ z ∧
    ∀ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
      IsMSVDDPrimalFeasible x Δ R' c' ξ' z' →
        msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ'

lemma isMSVDDPrimalOptimal_def [Fintype ι] [Fintype κ] (x : ι → H) (Δ : ι → ℝ) (C : ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) :
    IsMSVDDPrimalOptimal x Δ C R c ξ z =
      (IsMSVDDPrimalFeasible x Δ R c ξ z ∧
        ∀ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
          IsMSVDDPrimalFeasible x Δ R' c' ξ' z' →
            msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ') := rfl

/-- Primal MSVDD outlier decision rule: $\mathbf{y} \in H$ is classified as `regular` iff
$\|\mathbf{y} - \bar{\mathbf{c}}_j\|^2 \le \bar{R}_j$ for at least one hypersphere $j \in P$. -/
noncomputable def msvddDecisionRule (c : κ → H) (R : κ → ℝ) (y : H) : DetectionLabel := by
  classical
  exact if ∃ j : κ, ‖y - c j‖ ^ 2 ≤ R j then DetectionLabel.regular else DetectionLabel.outlier

lemma msvddDecisionRule_def (c : κ → H) (R : κ → ℝ) (y : H) :
    msvddDecisionRule c R y =
      @ite _ (∃ j : κ, ‖y - c j‖ ^ 2 ≤ R j) (Classical.propDecidable _)
        DetectionLabel.regular DetectionLabel.outlier := by
  unfold msvddDecisionRule
  congr 1

/-- For nonnegative squared radii $R_j \ge 0$, the primal MSVDD decision rule classifies
$\mathbf{y}$ as `regular` if and only if $\mathbf{y}$ lies in the union of closed balls
$\bigcup_{j \in P} \overline{B}(\mathbf{c}_j, \sqrt{R_j})$. -/
theorem msvddDecisionRule_eq_regular_iff_mem_iUnion_closedBall
    {c : κ → H} {R : κ → ℝ} (hR : ∀ j : κ, 0 ≤ R j) (y : H) :
    msvddDecisionRule c R y = DetectionLabel.regular ↔
      y ∈ ⋃ j : κ, Metric.closedBall (c j) (Real.sqrt (R j)) := by
  have hex : (∃ j : κ, ‖y - c j‖ ^ 2 ≤ R j) ↔
      ∃ j : κ, y ∈ Metric.closedBall (c j) (Real.sqrt (R j)) := by
    refine exists_congr fun j ↦ ?_
    have h := svddDecisionRule_eq_regular_iff_mem_closedBall (c := c j) (y := y) (hR j)
    rw [svddDecisionRule_def] at h
    split_ifs at h with hj
    · exact iff_of_true hj (h.mp rfl)
    · exact iff_of_false hj (fun hy ↦ absurd (h.mpr hy) (by decide))
  rw [msvddDecisionRule_def]
  split_ifs with h
  · rw [Set.mem_iUnion, ← hex]
    exact iff_of_true rfl h
  · rw [Set.mem_iUnion, ← hex]
    exact iff_of_false (by decide) h

/-- **McCormick envelope bilinear equivalence (`MSVDD_arxiv.tex`, eq. (8))**: for nonnegative
$R_j \ge 0$, $\xi_i \ge 0$, binary assignment variables $z_{ij} \in \{0, 1\}$, and valid big-$M$
bounds $\|\mathbf{x}_i - \mathbf{c}_j\|^2 \le \Delta_i$, the linearized constraint
$\|\mathbf{x}_i - \mathbf{c}_j\|^2 \le R_j + \xi_i + \Delta_i(1 - z_{ij})$ is equivalent to the
bilinear constraint $\|\mathbf{x}_i - \mathbf{c}_j\|^2 z_{ij} \le R_j + \xi_i$. -/
theorem msvdd_bigM_constraint_iff_bilinear
    {x : ι → H} {Δ : ι → ℝ} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hR : ∀ j : κ, 0 ≤ R j) (hξ : ∀ i : ι, 0 ≤ ξ i)
    (hzbin : ∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1)
    (hbigM : ∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ Δ i) (i : ι) (j : κ) :
    ‖x i - c j‖ ^ 2 ≤ R j + ξ i + Δ i * (1 - z i j) ↔
      ‖x i - c j‖ ^ 2 * z i j ≤ R j + ξ i := by
  rcases hzbin i j with hz0 | hz1
  · rw [hz0, sub_zero, mul_one, mul_zero]
    exact iff_of_true (by linarith [hR j, hξ i, hbigM i j]) (add_nonneg (hR j) (hξ i))
  · rw [hz1, sub_self, mul_zero, add_zero, mul_one]

/-- Symmetry-breaking radius ordering constraints $R_j \le R_{j+1}$ for $j \in \{1, \dots, p-1\}$.
-/
def msvddSymmetryBreaking {p : ℕ} (R : Fin p → ℝ) : Prop :=
  ∀ j : Fin p, (hj : j.1 + 1 < p) → R j ≤ R ⟨j.1 + 1, hj⟩

lemma msvddSymmetryBreaking_def {p : ℕ} (R : Fin p → ℝ) :
    msvddSymmetryBreaking R =
      ∀ j : Fin p, (hj : j.1 + 1 < p) → R j ≤ R ⟨j.1 + 1, hj⟩ := rfl

/-- At an optimal solution of $\mathrm{(F_{MSVDD})}$ with $C > 0$, every observation $i$ assigned
to hypersphere $j$ ($z_{ij} = 1$) has exact hinge slack
$\xi_i = \max\{0, \|\mathbf{x}_i - \mathbf{c}_j\|^2 - R_j\}$ whenever $\Delta_i$ bounds
$\|\mathbf{x}_i - \mathbf{c}_{j'}\|^2$ for the remaining spheres $j' \neq j$. -/
theorem xi_eq_max_zero_sub_of_isMSVDDPrimalOptimal [Fintype ι] [Fintype κ]
    {x : ι → H} {Δ : ι → ℝ} {C : ℝ} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hC : 0 < C) (hopt : IsMSVDDPrimalOptimal x Δ C R c ξ z)
    {i₀ : ι} {j₀ : κ} (hz : z i₀ j₀ = 1) (hbigM : ∀ j : κ, ‖x i₀ - c j‖ ^ 2 ≤ Δ i₀) :
    ξ i₀ = max 0 (‖x i₀ - c j₀‖ ^ 2 - R j₀) := by
  classical
  rcases hopt with ⟨⟨hR, hξ, hzbin, hzsum, hball⟩, hmin⟩
  have hge : max 0 (‖x i₀ - c j₀‖ ^ 2 - R j₀) ≤ ξ i₀ := by
    refine max_le (hξ i₀) ?_
    have hb := hball i₀ j₀
    rw [hz, sub_self, mul_zero, add_zero] at hb
    linarith
  refine le_antisymm ?_ hge
  by_contra! hlt
  let ξ' : ι → ℝ := Function.update ξ i₀ (max 0 (‖x i₀ - c j₀‖ ^ 2 - R j₀))
  have hfeas' : IsMSVDDPrimalFeasible x Δ R c ξ' z := by
    refine ⟨hR, fun i ↦ ?_, hzbin, hzsum, fun i j ↦ ?_⟩
    · by_cases hi : i = i₀
      · subst hi; simp [ξ']
      · simp [ξ', hi, hξ i]
    · by_cases hi : i = i₀
      · subst hi
        by_cases hj : j = j₀
        · subst hj
          simp only [ξ', Function.update_self, hz, sub_self, mul_zero, add_zero]
          have h := le_max_right (0 : ℝ) (‖x i - c j‖ ^ 2 - R j)
          linarith
        · have hzj : z i j = 0 := by
            rcases hzbin i j with h0 | h1
            · exact h0
            · exfalso
              have hle : z i j₀ + z i j ≤ ∑ k : κ, z i k :=
                Finset.add_le_sum (fun k _ ↦ by
                  rcases hzbin i k with hk0 | hk1 <;> linarith)
                  (Finset.mem_univ j₀) (Finset.mem_univ j) (Ne.symm hj)
              linarith [hzsum i]
          simp only [ξ', Function.update_self, hzj, sub_zero, mul_one]
          have h0 : 0 ≤ R j := hR j
          have h1 : 0 ≤ max 0 (‖x i - c j₀‖ ^ 2 - R j₀) := le_max_left _ _
          linarith [hbigM j]
      · simp only [ξ', Function.update_of_ne hi]
        exact hball i j
  have hobj_lt : msvddPrimalObj C R ξ' < msvddPrimalObj C R ξ := by
    rw [msvddPrimalObj_def, msvddPrimalObj_def]
    refine add_lt_add_right ?_ _
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hi : i = i₀
      · subst hi
        simp only [ξ', Function.update_self]
        exact mul_le_mul_of_nonneg_left hlt.le hC.le
      · simp [ξ', hi]
    · simp only [ξ', Function.update_self]
      exact mul_lt_mul_of_pos_left hlt hC
  linarith [hmin R c ξ' z hfeas']

/-- **Rotated second-order cone reformulation of `(msvdd:2)`**: the quadratic constraint
$\|\mathbf{x}_i - \mathbf{c}_j\|^2 \le R_j + \xi_i + \Delta_i(1 - z_{ij})$ is equivalent to
membership of `((1 / 2, R j + ξ i + Δ i * (1 - z i j)), x i - c j)` in
`ProperCone.rotatedSecondOrderCone H`. -/
theorem msvdd_constraint_iff_mem_rotatedSecondOrderCone [NormedSpace ℝ H]
    (x : ι → H) (Δ : ι → ℝ) (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ)
    (i : ι) (j : κ) :
    ‖x i - c j‖ ^ 2 ≤ R j + ξ i + Δ i * (1 - z i j) ↔
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), R j + ξ i + Δ i * (1 - z i j)), x i - c j) ∈
        ProperCone.rotatedSecondOrderCone H := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have htwo : 2 * (1 / 2 : ℝ) * (R j + ξ i + Δ i * (1 - z i j)) =
      R j + ξ i + Δ i * (1 - z i j) := by ring
  rw [htwo]
  exact ⟨fun h ↦ ⟨hhalf, (sq_nonneg _).trans h, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- **Standard Lorentz second-order cone reformulation of `(msvdd:2)`**: under the isometric
equivalence `ProperCone.rotatedSecondOrderEquiv H`, constraint `(msvdd:2)` is equivalent to
membership in `ProperCone.secondOrderCone (WithLp 2 (ℝ × H))`. -/
theorem msvdd_constraint_iff_mem_secondOrderCone [NormedSpace ℝ H]
    (x : ι → H) (Δ : ι → ℝ) (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ)
    (i : ι) (j : κ) :
    ‖x i - c j‖ ^ 2 ≤ R j + ξ i + Δ i * (1 - z i j) ↔
      ProperCone.rotatedSecondOrderEquiv H
        (WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), R j + ξ i + Δ i * (1 - z i j)), x i - c j)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × H)) := by
  rw [ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff,
    msvdd_constraint_iff_mem_rotatedSecondOrderCone]

/-- **Full MISOCO primal feasibility equivalence for $\mathrm{(F_{MSVDD})}$**: primal feasibility
`IsMSVDDPrimalFeasible x Δ R c ξ z` is equivalent to nonnegativity of $R_j$ and $\xi_i$,
binarity and partition of $z_{ij}$, and Lorentz second-order cone membership of every rotated
pair `((1 / 2, R j + ξ i + Δ i * (1 - z i j)), x i - c j)`. -/
theorem isMSVDDPrimalFeasible_iff_secondOrderCone [Fintype κ] [NormedSpace ℝ H]
    (x : ι → H) (Δ : ι → ℝ) (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) :
    IsMSVDDPrimalFeasible x Δ R c ξ z ↔
      (∀ j : κ, 0 ≤ R j) ∧
      (∀ i : ι, 0 ≤ ξ i) ∧
      (∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1) ∧
      (∀ i : ι, ∑ j : κ, z i j = 1) ∧
      ∀ i : ι, ∀ j : κ,
        ProperCone.rotatedSecondOrderEquiv H
          (WithLp.toLp 2
            (WithLp.toLp 2 ((1 / 2 : ℝ), R j + ξ i + Δ i * (1 - z i j)), x i - c j)) ∈
          ProperCone.secondOrderCone (WithLp 2 (ℝ × H)) := by
  rw [isMSVDDPrimalFeasible_def]
  simp_rw [msvdd_constraint_iff_mem_secondOrderCone]

/-- Bilinear MSVDD feasibility predicate (`MSVDD_arxiv.tex` line 229) before big-$M$ McCormick
linearization: nonnegative squared radii $R_j \ge 0$, nonnegative outlier slacks $\xi_i \ge 0$,
binary assignments $z_{ij} \in \{0, 1\}$ with $\sum_{j \in P} z_{ij} = 1$, and bilinear ball
constraints $\|\mathbf{x}_i - \mathbf{c}_j\|^2 z_{ij} \le R_j + \xi_i$. -/
def IsMSVDDBilinearFeasible [Fintype κ] (x : ι → H)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) : Prop :=
  (∀ j : κ, 0 ≤ R j) ∧
  (∀ i : ι, 0 ≤ ξ i) ∧
  (∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1) ∧
  (∀ i : ι, ∑ j : κ, z i j = 1) ∧
  (∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 * z i j ≤ R j + ξ i)

lemma isMSVDDBilinearFeasible_def [Fintype κ] (x : ι → H)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) :
    IsMSVDDBilinearFeasible x R c ξ z =
      ((∀ j : κ, 0 ≤ R j) ∧ (∀ i : ι, 0 ≤ ξ i) ∧
        (∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1) ∧ (∀ i : ι, ∑ j : κ, z i j = 1) ∧
        (∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 * z i j ≤ R j + ξ i)) := rfl

/-- Global optimality predicate for the bilinear MSVDD formulation. -/
def IsMSVDDBilinearOptimal [Fintype ι] [Fintype κ] (x : ι → H) (C : ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) : Prop :=
  IsMSVDDBilinearFeasible x R c ξ z ∧
    ∀ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
      IsMSVDDBilinearFeasible x R' c' ξ' z' →
        msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ'

lemma isMSVDDBilinearOptimal_def [Fintype ι] [Fintype κ] (x : ι → H) (C : ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) :
    IsMSVDDBilinearOptimal x C R c ξ z =
      (IsMSVDDBilinearFeasible x R c ξ z ∧
        ∀ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
          IsMSVDDBilinearFeasible x R' c' ξ' z' →
            msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ') := rfl

/-- Any primal feasible tuple `(R, c, ξ, z)` of `IsMSVDDPrimalFeasible x Δ R c ξ z` (for an
arbitrary `Δ`) is feasible for the bilinear MSVDD formulation `IsMSVDDBilinearFeasible x R c ξ z`.
-/
theorem isMSVDDBilinearFeasible_of_isMSVDDPrimalFeasible [Fintype κ]
    {x : ι → H} {Δ : ι → ℝ} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hfeas : IsMSVDDPrimalFeasible x Δ R c ξ z) :
    IsMSVDDBilinearFeasible x R c ξ z := by
  rcases hfeas with ⟨hR, hξ, hzbin, hzsum, hball⟩
  refine ⟨hR, hξ, hzbin, hzsum, fun i j ↦ ?_⟩
  rcases hzbin i j with hz0 | hz1
  · rw [hz0, mul_zero]
    exact add_nonneg (hR j) (hξ i)
  · have hb := hball i j
    rw [hz1, sub_self, mul_zero, add_zero] at hb
    rw [hz1, mul_one]
    exact hb

/-- Under valid big-$M$ bounds $\|\mathbf{x}_i - \mathbf{c}_j\|^2 \le \Delta_i$, primal feasibility
`IsMSVDDPrimalFeasible x Δ R c ξ z` is equivalent to bilinear feasibility
`IsMSVDDBilinearFeasible x R c ξ z`. -/
theorem isMSVDDPrimalFeasible_iff_bilinear [Fintype κ]
    {x : ι → H} {Δ : ι → ℝ} {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hbigM : ∀ i : ι, ∀ j : κ, ‖x i - c j‖ ^ 2 ≤ Δ i) :
    IsMSVDDPrimalFeasible x Δ R c ξ z ↔ IsMSVDDBilinearFeasible x R c ξ z := by
  constructor
  · exact isMSVDDBilinearFeasible_of_isMSVDDPrimalFeasible
  · rintro ⟨hR, hξ, hzbin, hzsum, hbil⟩
    refine ⟨hR, hξ, hzbin, hzsum, fun i j ↦ ?_⟩
    exact (msvdd_bigM_constraint_iff_bilinear hR hξ hzbin hbigM i j).mpr (hbil i j)

end PrimalMSVDD

end Papers.arxiv_2507_11106
