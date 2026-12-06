module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Le Digabel, Antoine
   Lesage-Landry, Ludovic Salomon, Christophe Tribes, "Efficient search strategies for
   constrained multiobjective blackbox optimization", arXiv:2504.02986 (v1),
   https://arxiv.org/abs/2504.02986v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences

/-!
# Constrained Multiobjective Blackbox Optimization: Pareto Dominance and Nonsmooth Optimality

This module formalizes feasible sets, Pareto dominance, global and local Pareto optimality, ideal
and nadir vectors, Clarke tangent and hypertangent cones, Clarke-Jahn generalized directional
derivatives, and nonsmooth necessary optimality conditions from Sections 1, 2, and 3 of
`arXiv:2504.02986v1` under standard Lean axioms.

## Main declarations

- **Feasible sets**: `feasibleSet`, `realFeasibleSet`, `realFeasibleSet_eq_feasibleSet`.
- **Pareto dominance and optimality**: `ObjStrictlyDominates`, `ObjDominates`, `ObjIncomparable`,
  `Dominates`, `StrictlyDominates`, `Incomparable`, `IsParetoOptimal`, `paretoSet`, `paretoFront`,
  `IsLocallyParetoOptimal`, `IsExtremeParetoSolution`, `idealObj`, `nadirObj`.
- **Nonsmooth cones and Clarke-Jahn derivatives**: `clarkeTangentCone`, `hypertangentCone`,
  `literalPaperHypertangentCone`, `closure_hypertangentCone_eq_clarkeTangentCone`,
  `hypertangentCone_eq_interior_clarkeTangentCone`, `IsLipschitzNearOn`, `IsVecLipschitzNearOn`,
  `clarkeJahnFilter`, `clarkeJahnQuotient`, `clarkeJahnDirDeriv`, `clarkeJahnDirDeriv_func_add_le`.
- **Necessary optimality and witnesses**:
  `exists_nonneg_clarkeJahnQuotient_of_mem_hypertangentCone`,
  `exists_tendsto_clarkeJahn_and_nonneg_of_mem_closure_hypertangentCone`,
  `exists_nonneg_clarkeJahnDirDeriv_of_isLocallyParetoOptimal`,
  `exists_nonneg_clarkeDirDeriv_of_isLocallyParetoOptimal`,
  `not_literalPaperHypertangentCone_subset_clarkeTangentCone`,
  `cubicArc_hypertangent_empty_and_clarkeJahnFilter_bot`, `biobjectiveSimplex_pareto_witness`.

## Source correspondence

- Section 1 (Eq. (MOP), `main.tex:170–173`): `feasibleSet`, `realFeasibleSet`.
- Section 2 (`main.tex:202–242`): `ObjStrictlyDominates`, `ObjDominates`,
  `ObjIncomparable`, `Dominates`, `StrictlyDominates`, `Incomparable`, `IsParetoOptimal`,
  `paretoSet`, `paretoFront`, `IsLocallyParetoOptimal`, `IsExtremeParetoSolution`, `idealObj`,
  `nadirObj`.
- Section 3 (`main.tex:245–274`): `clarkeTangentCone`, `hypertangentCone`,
  `literalPaperHypertangentCone`, `IsLipschitzNearOn`, `IsVecLipschitzNearOn`, `clarkeJahnFilter`,
  `clarkeJahnQuotient`, `clarkeJahnDirDeriv`,
  `exists_nonneg_clarkeJahnQuotient_of_mem_hypertangentCone`,
  `exists_tendsto_clarkeJahn_and_nonneg_of_mem_closure_hypertangentCone`,
  `exists_nonneg_clarkeJahnDirDeriv_of_isLocallyParetoOptimal`,
  `exists_nonneg_clarkeDirDeriv_of_isLocallyParetoOptimal`.

## Formalization Notes

- In Section 3 (`arXiv:2504.02986v1`), the first bullet item defining the Clarke tangent cone writes
  $\mathbf{x}^k + t^k \mathbf{w}^k \in \Omega$ for $\{\mathbf{y}^k\} \subset \Omega$;
  `clarkeTangentCone` uses $\mathbf{y}^k + t^k \mathbf{w}^k \in \Omega$.
- In Section 3 (`arXiv:2504.02986v1`), the second bullet item defining the hypertangent cone writes
  $\mathbf{w} \in \mathcal{B}(\mathbf{x}; \epsilon)$ instead of $\mathcal{B}(\mathbf{d}; \epsilon)$;
  `hypertangentCone` uses $\mathcal{B}(\mathbf{d}; \epsilon)$
  (`not_literalPaperHypertangentCone_subset_clarkeTangentCone`).
- In Section 3 (`arXiv:2504.02986v1`), the display for $f_i^\circ(\mathbf{x}; \mathbf{d})$ writes
  $f_i(\mathbf{y} + t\mathbf{d}) - f(\mathbf{y})$ for scalar $f_i(\mathbf{y})$, and
  `cubicArc_hypertangent_empty_and_clarkeJahnFilter_bot` shows why the hypertangent limit extension
  requires $\mathbf{v} \in \overline{\mathcal{T}_\Omega^{\mathrm{H}}(\hat{\mathbf{x}})}$ whereas
  `exists_nonneg_clarkeDirDeriv_of_isLocallyParetoOptimal` holds on arbitrary $\Omega$.
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace NNReal

namespace Papers.arxiv_2504_02986

private noncomputable abbrev invSucc (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
private lemma tendsto_invSucc : Tendsto invSucc atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
private lemma tendsto_of_dist_lt_invSucc {X : Type*} [PseudoMetricSpace X] {u : ℕ → X} {x : X}
    (h : ∀ k, dist (u k) x < invSucc k) : Tendsto u atTop (𝓝 x) :=
  Metric.tendsto_atTop.2 fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_invSucc.eventually (gt_mem_nhds hδ))
    exact ⟨N, fun k hk ↦ (h k).trans (hN k hk)⟩
private lemma ereal_le_limsup_of_frequently_le {α : Type*} {l : Filter α} {u : α → EReal}
    {a : EReal} (h : ∃ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  rw [Filter.limsup_eq]; refine le_sInf fun b hb ↦ ?_
  obtain ⟨x, hax, hxb⟩ := (h.and_eventually hb).exists; exact hax.trans hxb
private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l :=
  ereal_le_limsup_of_frequently_le h.frequently
private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b); rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂
private lemma ereal_limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha
private lemma coord_sub_lt_of_mem_ball {n : ℕ} {w d : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (i : Fin n) (hw : w ∈ Metric.ball d r) : |w i - d i| < r :=
  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - d) i : |w i - d i| ≤ ‖w - d‖).trans_lt
    (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
private lemma add_smul_single_mem_ball {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    {s ε : ℝ} (hs : |s| < ε) : v + s • EuclideanSpace.single i (1 : ℝ) ∈ Metric.ball v ε := by
  have he : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 i
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he, mul_one]
  exact hs

/-! ### Section 1: Constrained Multiobjective Feasible Set -/
section FeasibleSet
variable {n : ℕ} {J : Type*} (X : Set (EuclideanSpace ℝ (Fin n)))
/-- Feasible set $\Omega = \{x \in X : \forall j,\, c_j(x) \le 0\}$ for $c_j : \mathbb{R}^n \to
\overline{\mathbb{R}}$. -/
@[expose, nolint defsWithUnderscore]
def feasibleSet (c : J → EuclideanSpace ℝ (Fin n) → EReal) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | ∀ j, c j x ≤ 0}
theorem feasibleSet_def (c : J → EuclideanSpace ℝ (Fin n) → EReal) :
    feasibleSet X c = {x ∈ X | ∀ j, c j x ≤ 0} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : J → EuclideanSpace ℝ (Fin n) → EReal} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet X c ↔ x ∈ X ∧ ∀ j, c j x ≤ 0 := Iff.rfl
/-- Every feasible point belongs to the ambient domain $X$. -/
theorem feasibleSet_subset (c : J → EuclideanSpace ℝ (Fin n) → EReal) : feasibleSet X c ⊆ X :=
  fun _ hx ↦ hx.1
/-- Real-valued constraint specialization $\{x \in X : \forall j,\, c_j(x) \le 0\}$. -/
@[expose, nolint defsWithUnderscore]
def realFeasibleSet (c : J → EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | ∀ j, c j x ≤ 0}
theorem realFeasibleSet_def (c : J → EuclideanSpace ℝ (Fin n) → ℝ) :
    realFeasibleSet X c = {x ∈ X | ∀ j, c j x ≤ 0} := rfl
@[simp, grind =] theorem mem_realFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : J → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ realFeasibleSet X c ↔ x ∈ X ∧ ∀ j, c j x ≤ 0 := Iff.rfl
/-- `realFeasibleSet` coincides with `feasibleSet` under coercion into `EReal`. -/
theorem realFeasibleSet_eq_feasibleSet (c : J → EuclideanSpace ℝ (Fin n) → ℝ) :
    realFeasibleSet X c = feasibleSet X (fun j x ↦ (c j x : EReal)) := by ext y; simp
/-- Every point of `realFeasibleSet X c` lies in $X$. -/
theorem realFeasibleSet_subset (c : J → EuclideanSpace ℝ (Fin n) → ℝ) : realFeasibleSet X c ⊆ X :=
  fun _ hx ↦ hx.1
end FeasibleSet

/-! ### Section 2: Pareto Dominance, Optimality, Ideal and Nadir Vectors -/
section ParetoDefs
variable {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
/-- Strict componentwise dominance $y_1 < y_2$ in $\mathbb{R}^m$ (vacuous when $m = 0$). -/
@[expose, nolint defsWithUnderscore]
def ObjStrictlyDominates (y₁ y₂ : Fin m → ℝ) : Prop := ∀ i, y₁ i < y₂ i
theorem objStrictlyDominates_def (y₁ y₂ : Fin m → ℝ) :
    ObjStrictlyDominates y₁ y₂ = (∀ i, y₁ i < y₂ i) := rfl
/-- Pareto dominance in $\mathbb{R}^m$: componentwise $\le$ with strict inequality in some $i$. -/
@[expose, nolint defsWithUnderscore]
def ObjDominates (y₁ y₂ : Fin m → ℝ) : Prop := (∀ i, y₁ i ≤ y₂ i) ∧ ∃ i, y₁ i < y₂ i
theorem objDominates_def (y₁ y₂ : Fin m → ℝ) :
    ObjDominates y₁ y₂ = ((∀ i, y₁ i ≤ y₂ i) ∧ ∃ i, y₁ i < y₂ i) := rfl
/-- Incomparability of two objective vectors in $\mathbb{R}^m$. -/
@[expose, nolint defsWithUnderscore]
def ObjIncomparable (y₁ y₂ : Fin m → ℝ) : Prop := ¬ ObjDominates y₁ y₂ ∧ ¬ ObjDominates y₂ y₁
theorem objIncomparable_def (y₁ y₂ : Fin m → ℝ) :
    ObjIncomparable y₁ y₂ = (¬ ObjDominates y₁ y₂ ∧ ¬ ObjDominates y₂ y₁) := rfl
/-- Decision-space Pareto dominance $x_1 \prec x_2$ on $\Omega$. -/
@[expose, nolint defsWithUnderscore]
def Dominates (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₁ ∈ Ω ∧ x₂ ∈ Ω ∧ ObjDominates (f x₁) (f x₂)
theorem dominates_def (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    Dominates Ω f x₁ x₂ = (x₁ ∈ Ω ∧ x₂ ∈ Ω ∧ ObjDominates (f x₁) (f x₂)) := rfl
/-- Decision-space strict Pareto dominance $x_1 \prec\prec x_2$ on $\Omega$. -/
@[expose, nolint defsWithUnderscore]
def StrictlyDominates (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₁ ∈ Ω ∧ x₂ ∈ Ω ∧ ObjStrictlyDominates (f x₁) (f x₂)
theorem strictlyDominates_def (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    StrictlyDominates Ω f x₁ x₂ = (x₁ ∈ Ω ∧ x₂ ∈ Ω ∧ ObjStrictlyDominates (f x₁) (f x₂)) := rfl
/-- Decision-space Pareto incomparability $x_1 \sim x_2$ on $\Omega$. -/
@[expose, nolint defsWithUnderscore]
def Incomparable (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₁ ∈ Ω ∧ x₂ ∈ Ω ∧ ObjIncomparable (f x₁) (f x₂)
theorem incomparable_def (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    Incomparable Ω f x₁ x₂ = (x₁ ∈ Ω ∧ x₂ ∈ Ω ∧ ObjIncomparable (f x₁) (f x₂)) := rfl
/-- Global Pareto optimality of $x^\star \in \Omega$: no $x \in \Omega$ dominates $x^\star$. -/
@[expose, nolint defsWithUnderscore]
def IsParetoOptimal (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ Ω ∧ ∀ x ∈ Ω, ¬ ObjDominates (f x) (f xStar)
theorem isParetoOptimal_def (xStar : EuclideanSpace ℝ (Fin n)) :
    IsParetoOptimal Ω f xStar = (xStar ∈ Ω ∧ ∀ x ∈ Ω, ¬ ObjDominates (f x) (f xStar)) := rfl
/-- The Pareto set $\mathcal{X}_{\mathrm{P}}$ of Pareto optimal decisions in $\Omega$. -/
@[expose, nolint defsWithUnderscore]
def paretoSet : Set (EuclideanSpace ℝ (Fin n)) := {xStar | IsParetoOptimal Ω f xStar}
theorem paretoSet_def : paretoSet Ω f = {xStar | IsParetoOptimal Ω f xStar} := rfl
/-- Every element of `paretoSet Ω f` belongs to $\Omega$. -/
theorem paretoSet_subset : paretoSet Ω f ⊆ Ω := fun _ hx ↦ hx.1
/-- The Pareto front $\mathcal{Y}_{\mathrm{P}} = f(\mathcal{X}_{\mathrm{P}})$. -/
@[expose, nolint defsWithUnderscore]
def paretoFront : Set (Fin m → ℝ) := f '' paretoSet Ω f
theorem paretoFront_def : paretoFront Ω f = f '' paretoSet Ω f := rfl
/-- Local Pareto optimality of $x^\star \in \Omega$. -/
@[expose, nolint defsWithUnderscore]
def IsLocallyParetoOptimal (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ Ω ∧ ∃ N ∈ 𝓝 xStar, ∀ x ∈ N ∩ Ω, ¬ ObjDominates (f x) (f xStar)
theorem isLocallyParetoOptimal_def (xStar : EuclideanSpace ℝ (Fin n)) :
    IsLocallyParetoOptimal Ω f xStar =
      (xStar ∈ Ω ∧ ∃ N ∈ 𝓝 xStar, ∀ x ∈ N ∩ Ω, ¬ ObjDominates (f x) (f xStar)) := rfl
/-- Extreme Pareto solution for objective $i$: $x^\star \in \mathcal{X}_{\mathrm{P}}$ minimizing
$f_i$ on $\Omega$. -/
@[expose, nolint defsWithUnderscore]
def IsExtremeParetoSolution (i : Fin m) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsParetoOptimal Ω f xStar ∧ IsMinOn (fun x ↦ f x i) Ω xStar
theorem isExtremeParetoSolution_def (i : Fin m) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsExtremeParetoSolution Ω f i xStar =
      (IsParetoOptimal Ω f xStar ∧ IsMinOn (fun x ↦ f x i) Ω xStar) := rfl
/-- Ideal objective vector $y^{\mathrm{I}}_i = \inf_{x \in \Omega} f_i(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def idealObj : Fin m → ℝ := fun i ↦ sInf ((fun x ↦ f x i) '' Ω)
theorem idealObj_def : idealObj Ω f = fun i ↦ sInf ((fun x ↦ f x i) '' Ω) := rfl
@[simp, grind =] theorem idealObj_apply (i : Fin m) :
    idealObj Ω f i = sInf ((fun x ↦ f x i) '' Ω) := rfl
/-- Nadir objective vector $y^{\mathrm{N}}_i = \sup_{x \in \mathcal{X}_{\mathrm{P}}} f_i(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nadirObj : Fin m → ℝ := fun i ↦ sSup ((fun x ↦ f x i) '' paretoSet Ω f)
theorem nadirObj_def : nadirObj Ω f = fun i ↦ sSup ((fun x ↦ f x i) '' paretoSet Ω f) := rfl
@[simp, grind =] theorem nadirObj_apply (i : Fin m) :
    nadirObj Ω f i = sSup ((fun x ↦ f x i) '' paretoSet Ω f) := rfl
end ParetoDefs
section ParetoLemmas
variable {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
  {x x₁ x₂ x₃ xStar : EuclideanSpace ℝ (Fin n)} {y y₁ y₂ y₃ : Fin m → ℝ} {i : Fin m}
@[simp, grind =] theorem objStrictlyDominates_iff : ObjStrictlyDominates y₁ y₂ ↔ ∀ i, y₁ i < y₂ i :=
  Iff.rfl
/-- Bridge identifying `ObjStrictlyDominates` with `Multiobjective.StronglyDominates`. -/
theorem objStrictlyDominates_iff_strongly :
    ObjStrictlyDominates y₁ y₂ ↔ Multiobjective.StronglyDominates y₁ y₂ := Iff.rfl
@[grind =] theorem objDominates_iff :
    ObjDominates y₁ y₂ ↔ (∀ i, y₁ i ≤ y₂ i) ∧ ∃ i, y₁ i < y₂ i := Iff.rfl
/-- Bridge identifying `ObjDominates y₁ y₂` with strict product inequality `y₁ < y₂`. -/
@[simp] theorem objDominates_iff_lt : ObjDominates y₁ y₂ ↔ y₁ < y₂ := by
  rw [objDominates_iff, Pi.lt_def, Pi.le_def]
@[simp, grind =] theorem objIncomparable_iff :
    ObjIncomparable y₁ y₂ ↔ ¬ ObjDominates y₁ y₂ ∧ ¬ ObjDominates y₂ y₁ := Iff.rfl
@[simp, grind =] theorem dominates_iff :
    Dominates Ω f x₁ x₂ ↔ x₁ ∈ Ω ∧ x₂ ∈ Ω ∧ ObjDominates (f x₁) (f x₂) := Iff.rfl
@[simp, grind =] theorem strictlyDominates_iff :
    StrictlyDominates Ω f x₁ x₂ ↔ x₁ ∈ Ω ∧ x₂ ∈ Ω ∧ ObjStrictlyDominates (f x₁) (f x₂) := Iff.rfl
@[simp, grind =] theorem incomparable_iff :
    Incomparable Ω f x₁ x₂ ↔ x₁ ∈ Ω ∧ x₂ ∈ Ω ∧ ObjIncomparable (f x₁) (f x₂) := Iff.rfl
/-- `ObjDominates` is irreflexive. -/
theorem ObjDominates.irrefl (y : Fin m → ℝ) : ¬ ObjDominates y y :=
  objDominates_iff_lt.not.2 (lt_irrefl y)
/-- `ObjDominates` is asymmetric. -/
theorem ObjDominates.asymm (h : ObjDominates y₁ y₂) : ¬ ObjDominates y₂ y₁ :=
  objDominates_iff_lt.not.2 (lt_asymm (objDominates_iff_lt.1 h))
/-- `ObjDominates` is transitive. -/
theorem ObjDominates.trans (h₁₂ : ObjDominates y₁ y₂) (h₂₃ : ObjDominates y₂ y₃) :
    ObjDominates y₁ y₃ := objDominates_iff_lt.2 ((objDominates_iff_lt.1 h₁₂).trans
      (objDominates_iff_lt.1 h₂₃))
/-- When $m \ge 1$ (`[NeZero m]`), strict objective dominance implies Pareto dominance. -/
theorem ObjStrictlyDominates.objDominates [NeZero m] (h : ObjStrictlyDominates y₁ y₂) :
    ObjDominates y₁ y₂ := ⟨fun j ↦ (h j).le, ⟨0, NeZero.pos m⟩, h ⟨0, NeZero.pos m⟩⟩
/-- When $m \ge 1$ (`[NeZero m]`), `¬ ObjDominates y₁ y₂` yields $j$ with $y_{2,j} \le y_{1,j}$. -/
theorem exists_le_of_not_objDominates [NeZero m] (h : ¬ ObjDominates y₁ y₂) :
    ∃ j : Fin m, y₂ j ≤ y₁ j := by
  by_contra hall; push Not at hall; exact h (ObjStrictlyDominates.objDominates hall)
/-- Symmetry of `ObjIncomparable`. -/
theorem ObjIncomparable.symm (h : ObjIncomparable y₁ y₂) : ObjIncomparable y₂ y₁ := ⟨h.2, h.1⟩
/-- Reflexivity of `ObjIncomparable`. -/
theorem ObjIncomparable.refl (y : Fin m → ℝ) : ObjIncomparable y y :=
  ⟨ObjDominates.irrefl y, ObjDominates.irrefl y⟩
/-- `Dominates` is irreflexive. -/
theorem Dominates.irrefl (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ¬ Dominates Ω f x x := fun h ↦ ObjDominates.irrefl (f x) h.2.2
/-- `Dominates` is asymmetric. -/
theorem Dominates.asymm (h : Dominates Ω f x₁ x₂) : ¬ Dominates Ω f x₂ x₁ :=
  fun h' ↦ h.2.2.asymm h'.2.2
/-- `Dominates` is transitive. -/
theorem Dominates.trans (h₁₂ : Dominates Ω f x₁ x₂) (h₂₃ : Dominates Ω f x₂ x₃) :
    Dominates Ω f x₁ x₃ := ⟨h₁₂.1, h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩
/-- When $m \ge 1$ (`[NeZero m]`), strict decision-space dominance implies Pareto dominance. -/
theorem StrictlyDominates.dominates [NeZero m] (h : StrictlyDominates Ω f x₁ x₂) :
    Dominates Ω f x₁ x₂ := ⟨h.1, h.2.1, h.2.2.objDominates⟩
/-- Sharpness of `[NeZero m]` in `StrictlyDominates.dominates` at $m = 0$. -/
theorem exists_strictlyDominates_not_dominates_zero (n : ℕ) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → Fin 0 → ℝ)
      (x : EuclideanSpace ℝ (Fin n)), StrictlyDominates Ω f x x ∧ ¬ Dominates Ω f x x :=
  ⟨Set.univ, fun _ ↦ Fin.elim0, 0, ⟨trivial, trivial, fun j ↦ j.elim0⟩,
    fun h ↦ h.2.2.2.elim fun j _ ↦ j.elim0⟩
/-- Symmetry of `Incomparable`. -/
theorem Incomparable.symm (h : Incomparable Ω f x₁ x₂) : Incomparable Ω f x₂ x₁ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩
/-- Equivalent characterization of `Incomparable` via negated decision-space `Dominates`. -/
theorem incomparable_iff_not_dominates : Incomparable Ω f x₁ x₂ ↔
    x₁ ∈ Ω ∧ x₂ ∈ Ω ∧ ¬ Dominates Ω f x₁ x₂ ∧ ¬ Dominates Ω f x₂ x₁ := by
  simp only [incomparable_iff, objIncomparable_iff, dominates_iff]; tauto
@[simp, grind =] theorem isParetoOptimal_iff :
    IsParetoOptimal Ω f xStar ↔ xStar ∈ Ω ∧ ∀ x ∈ Ω, ¬ ObjDominates (f x) (f xStar) := Iff.rfl
/-- Equivalent characterization of `IsParetoOptimal` via decision-space `Dominates`. -/
theorem isParetoOptimal_iff_not_dominates :
    IsParetoOptimal Ω f xStar ↔ xStar ∈ Ω ∧ ∀ x ∈ Ω, ¬ Dominates Ω f x xStar := by
  simp only [isParetoOptimal_iff, dominates_iff]
  exact and_congr_right fun hxS ↦ forall₂_congr fun z hz ↦ by simp [hz, hxS]
/-- Bridge identifying `IsParetoOptimal Ω f xStar` with `Multiobjective.IsEfficient Ω f xStar`. -/
theorem isParetoOptimal_iff_isEfficient :
    IsParetoOptimal Ω f xStar ↔ Multiobjective.IsEfficient Ω f xStar := by
  simp only [isParetoOptimal_iff, objDominates_iff_lt, Multiobjective.isEfficient_iff]
@[simp, grind =] theorem mem_paretoSet_iff : xStar ∈ paretoSet Ω f ↔ IsParetoOptimal Ω f xStar :=
  Iff.rfl
/-- Bridge identifying `paretoSet` with `Multiobjective.paretoSet`. -/
theorem paretoSet_eq_multiobjective (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) : paretoSet Ω f = Multiobjective.paretoSet Ω f := by
  ext z; rw [mem_paretoSet_iff, Multiobjective.mem_paretoSet_iff, isParetoOptimal_iff_isEfficient]
@[simp, grind =] theorem mem_paretoFront_iff :
    y ∈ paretoFront Ω f ↔ ∃ xStar, IsParetoOptimal Ω f xStar ∧ f xStar = y := by
  simp only [paretoFront_def, Set.mem_image, mem_paretoSet_iff]
/-- Bridge identifying `paretoFront` with `Multiobjective.paretoFront`. -/
theorem paretoFront_eq_multiobjective (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    paretoFront Ω f = Multiobjective.paretoFront Ω f := by
  rw [paretoFront_def, paretoSet_eq_multiobjective, Multiobjective.paretoFront_def]
@[simp, grind =] theorem isLocallyParetoOptimal_iff : IsLocallyParetoOptimal Ω f xStar ↔
    xStar ∈ Ω ∧ ∃ N ∈ 𝓝 xStar, ∀ x ∈ N ∩ Ω, ¬ ObjDominates (f x) (f xStar) := Iff.rfl
/-- Every globally Pareto optimal decision vector is locally Pareto optimal. -/
theorem IsParetoOptimal.isLocallyParetoOptimal (h : IsParetoOptimal Ω f xStar) :
    IsLocallyParetoOptimal Ω f xStar := ⟨h.1, Set.univ, Filter.univ_mem, fun z hz ↦ h.2 z hz.2⟩
/-- Bridge identifying `IsLocallyParetoOptimal` with `Multiobjective.IsLocallyEfficient`. -/
theorem isLocallyParetoOptimal_iff_isLocallyEfficient :
    IsLocallyParetoOptimal Ω f xStar ↔ Multiobjective.IsLocallyEfficient Ω f xStar := by
  refine and_congr_right fun hxS ↦ exists_congr fun N ↦ and_congr_right fun hN ↦ ?_
  rw [Multiobjective.isEfficient_iff]
  exact ⟨fun h ↦ ⟨⟨hxS, mem_of_mem_nhds hN⟩,
      fun z hz ↦ objDominates_iff_lt.not.1 (h z ⟨hz.2, hz.1⟩)⟩,
    fun h z hz ↦ objDominates_iff_lt.not.2 (h.2 z ⟨hz.2, hz.1⟩)⟩
@[simp, grind =] theorem isExtremeParetoSolution_iff : IsExtremeParetoSolution Ω f i xStar ↔
    IsParetoOptimal Ω f xStar ∧ IsMinOn (fun x ↦ f x i) Ω xStar := Iff.rfl
/-- When $f_i(\Omega)$ is bounded below, `idealObj Ω f i` bounds `paretoFront Ω f` from below. -/
theorem idealObj_le_of_mem_paretoFront (hbdd : BddBelow ((fun x ↦ f x i) '' Ω))
    (hy : y ∈ paretoFront Ω f) : idealObj Ω f i ≤ y i := by
  obtain ⟨z, hz, rfl⟩ := mem_paretoFront_iff.1 hy; exact csInf_le hbdd ⟨z, hz.1, rfl⟩
/-- At an extreme Pareto solution $x^\star$ for objective $i$, `idealObj Ω f i = f xStar i`. -/
theorem IsExtremeParetoSolution.idealObj_eq (h : IsExtremeParetoSolution Ω f i xStar) :
    idealObj Ω f i = f xStar i := by
  rw [idealObj_apply]; refine IsLeast.csInf_eq ⟨⟨xStar, h.1.1, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; exact h.2 hz
/-- When $f_i(\mathcal{X}_{\mathrm{P}})$ is bounded above, `nadirObj Ω f i` bounds
`paretoFront Ω f` from above. -/
theorem le_nadirObj_of_mem_paretoFront (hbdd : BddAbove ((fun x ↦ f x i) '' paretoSet Ω f))
    (hy : y ∈ paretoFront Ω f) : y i ≤ nadirObj Ω f i := by
  obtain ⟨z, hz, rfl⟩ := mem_paretoFront_iff.1 hy; exact le_csSup hbdd ⟨z, hz, rfl⟩
end ParetoLemmas

/-! ### Section 3: Clarke Tangent Cone and Hypertangent Cone -/
section TangentConeDefs
variable {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
/-- Sequential Clarke tangent cone $\mathcal{T}^{\mathrm{Cl}}_\Omega(x)$ at $x \in
\overline{\Omega}$ with feasible iterate $y_k + t_k w_k \in \Omega$. -/
@[expose, nolint defsWithUnderscore]
def clarkeTangentCone : Set (EuclideanSpace ℝ (Fin n)) := {d | x ∈ closure Ω ∧
  ∀ (y : ℕ → EuclideanSpace ℝ (Fin n)), (∀ k, y k ∈ Ω) → Tendsto y atTop (𝓝 x) →
    ∀ (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
      ∃ w : ℕ → EuclideanSpace ℝ (Fin n), Tendsto w atTop (𝓝 d) ∧ ∀ k, y k + t k • w k ∈ Ω}
theorem clarkeTangentCone_def : clarkeTangentCone Ω x = {d | x ∈ closure Ω ∧
    ∀ (y : ℕ → EuclideanSpace ℝ (Fin n)), (∀ k, y k ∈ Ω) → Tendsto y atTop (𝓝 x) →
      ∀ (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
        ∃ w : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto w atTop (𝓝 d) ∧ ∀ k, y k + t k • w k ∈ Ω} := rfl
/-- Hypertangent cone $\mathcal{T}^{\mathrm{H}}_\Omega(x)$ with $w \in \mathcal{B}(d; \varepsilon)$
following Audet and Dennis (2006). -/
@[expose, nolint defsWithUnderscore]
def hypertangentCone : Set (EuclideanSpace ℝ (Fin n)) := {d | x ∈ Ω ∧ ∃ ε > 0,
  ∀ y ∈ Ω ∩ Metric.ball x ε, ∀ w ∈ Metric.ball d ε, ∀ t, 0 < t → t < ε → y + t • w ∈ Ω}
theorem hypertangentCone_def : hypertangentCone Ω x = {d | x ∈ Ω ∧ ∃ ε > 0,
    ∀ y ∈ Ω ∩ Metric.ball x ε, ∀ w ∈ Metric.ball d ε, ∀ t, 0 < t → t < ε → y + t • w ∈ Ω} := rfl
/-- Literal printed hypertangent set using $w \in \mathcal{B}(x; \varepsilon)$. -/
@[expose, nolint defsWithUnderscore]
def literalPaperHypertangentCone : Set (EuclideanSpace ℝ (Fin n)) := {_d | x ∈ Ω ∧ ∃ ε > 0,
  ∀ y ∈ Ω ∩ Metric.ball x ε, ∀ w ∈ Metric.ball x ε, ∀ t, 0 < t → t < ε → y + t • w ∈ Ω}
theorem literalPaperHypertangentCone_def : literalPaperHypertangentCone Ω x = {_d | x ∈ Ω ∧ ∃ ε > 0,
    ∀ y ∈ Ω ∩ Metric.ball x ε, ∀ w ∈ Metric.ball x ε, ∀ t, 0 < t → t < ε → y + t • w ∈ Ω} := rfl
end TangentConeDefs
section TangentCones
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {x d d₁ d₂ v d₀ : EuclideanSpace ℝ (Fin n)}
@[simp, grind =] theorem mem_clarkeTangentCone_iff : d ∈ clarkeTangentCone Ω x ↔ x ∈ closure Ω ∧
    ∀ (y : ℕ → EuclideanSpace ℝ (Fin n)), (∀ k, y k ∈ Ω) → Tendsto y atTop (𝓝 x) →
      ∀ (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
        ∃ w : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto w atTop (𝓝 d) ∧ ∀ k, y k + t k • w k ∈ Ω := Iff.rfl
/-- Filter characterization of `clarkeTangentCone Ω x`. -/
theorem mem_clarkeTangentCone_iff_eventually :
    d ∈ clarkeTangentCone Ω x ↔ x ∈ closure Ω ∧ ∀ ε > (0 : ℝ),
      ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω] x ×ˢ 𝓝[>] (0 : ℝ),
        ∃ w : EuclideanSpace ℝ (Fin n), ‖w - d‖ < ε ∧ p.1 + p.2 • w ∈ Ω := by
  refine and_congr_right fun _ ↦ ⟨fun hseq ε hε ↦ ?_, fun hev y hyΩ hy_tend t ht0 ht_tend ↦ ?_⟩
  · by_contra hnot; rw [Filter.eventually_iff_exists_mem] at hnot; push Not at hnot
    have hbasis : ∀ k : ℕ, ∃ (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        y ∈ Ω ∧ dist y x < invSucc k ∧ 0 < t ∧ t < invSucc k ∧
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w - d‖ < ε → y + t • w ∉ Ω := fun k ↦ by
      have hr : 0 < invSucc k := by positivity
      obtain ⟨⟨y, t⟩, ⟨⟨hy_b, hyΩ⟩, ⟨ht0, ht1⟩⟩, hfail⟩ := hnot
        ((Metric.ball x (invSucc k) ∩ Ω) ×ˢ Set.Ioo 0 (invSucc k))
        (prod_mem_prod (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr))
          self_mem_nhdsWithin) (Ioo_mem_nhdsGT hr))
      exact ⟨y, t, hyΩ, Metric.mem_ball.1 hy_b, ht0, ht1, hfail⟩
    choose y t hyΩ hy_dist ht0 ht1 hfail using hbasis
    obtain ⟨w, hw_tend, hw_mem⟩ := hseq y hyΩ (tendsto_of_dist_lt_invSucc hy_dist) t ht0
      (squeeze_zero (fun k ↦ (ht0 k).le) (fun k ↦ (ht1 k).le) tendsto_invSucc)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hw_tend ε hε
    exact hfail N (w N) (by simpa [dist_eq_norm] using hN N le_rfl) (hw_mem N)
  · have hprod : Tendsto (fun k ↦ (y k, t k)) atTop (𝓝[Ω] x ×ˢ 𝓝[>] (0 : ℝ)) :=
      (tendsto_nhdsWithin_iff.2 ⟨hy_tend, Eventually.of_forall hyΩ⟩).prodMk
        (tendsto_nhdsWithin_iff.2 ⟨ht_tend, Eventually.of_forall ht0⟩)
    let W : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ {w | y k + t k • w ∈ Ω}
    have hdist_tend : Tendsto (fun k ↦ Metric.infDist d (W k)) atTop (𝓝 0) :=
      Metric.tendsto_nhds.2 fun ε hε ↦ by
        filter_upwards [hprod.eventually (hev (ε / 2) (half_pos hε))] with k ⟨w, hw_norm, hwW⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
        have hle : Metric.infDist d (W k) ≤ dist d w := Metric.infDist_le_dist_of_mem hwW
        rw [dist_comm, dist_eq_norm] at hle; exact hle.trans_lt (hw_norm.trans (half_lt_self hε))
    have hex : ∀ k : ℕ, ∃ w : EuclideanSpace ℝ (Fin n),
        w ∈ W k ∧ dist d w < Metric.infDist d (W k) + invSucc k := fun k ↦
      (Metric.infDist_lt_iff ⟨0, by simpa [W] using hyΩ k⟩).1
        (lt_add_of_pos_right _ (by positivity))
    choose w hwW hw_lt using hex
    refine ⟨w, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, hwW⟩
    have hsum : Tendsto (fun k ↦ Metric.infDist d (W k) + invSucc k) atTop (𝓝 0) := by
      simpa using hdist_tend.add tendsto_invSucc
    filter_upwards [hsum.eventually (gt_mem_nhds hε)] with k hk
    rw [dist_comm]; exact (hw_lt k).trans hk
/-- At $x \in \Omega$, `clarkeTangentCone Ω x = VariationalAnalysis.clarkeTangentCone Ω x`. -/
theorem clarkeTangentCone_eq_variational_of_mem (hx : x ∈ Ω) :
    clarkeTangentCone Ω x = VariationalAnalysis.clarkeTangentCone Ω x := by
  ext v; rw [mem_clarkeTangentCone_iff_eventually, VariationalAnalysis.mem_clarkeTangentCone_iff]
  simp [hx, subset_closure hx]
/-- The zero vector belongs to `clarkeTangentCone Ω x` if and only if $x \in \overline{\Omega}$. -/
@[grind =] theorem zero_mem_clarkeTangentCone_iff :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ clarkeTangentCone Ω x ↔ x ∈ closure Ω :=
  ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun _ hyΩ _ _ _ _ ↦
    ⟨fun _ ↦ 0, tendsto_const_nhds, fun k ↦ by simpa using hyΩ k⟩⟩⟩
/-- Nonnegative scalar homogeneity of `clarkeTangentCone Ω x`. -/
theorem smul_mem_clarkeTangentCone {c : ℝ} (hc : 0 ≤ c) (hd : d ∈ clarkeTangentCone Ω x) :
    c • d ∈ clarkeTangentCone Ω x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]; exact zero_mem_clarkeTangentCone_iff.2 hd.1
  · refine ⟨hd.1, fun y hyΩ hy_tend t ht0 ht_tend ↦ ?_⟩
    obtain ⟨w, hw_tend, hw_mem⟩ := hd.2 y hyΩ hy_tend (fun k ↦ c * t k)
      (fun k ↦ mul_pos hc_pos (ht0 k)) (by simpa using ht_tend.const_mul c)
    exact ⟨fun k ↦ c • w k, hw_tend.const_smul c,
      fun k ↦ by rw [smul_smul, mul_comm]; exact hw_mem k⟩
/-- Subadditive closure of `clarkeTangentCone Ω x` under vector addition. -/
theorem add_mem_clarkeTangentCone (hd₁ : d₁ ∈ clarkeTangentCone Ω x)
    (hd₂ : d₂ ∈ clarkeTangentCone Ω x) : d₁ + d₂ ∈ clarkeTangentCone Ω x := by
  refine ⟨hd₁.1, fun y hyΩ hy_tend t ht0 ht_tend ↦ ?_⟩
  obtain ⟨w₁, hw₁_tend, hw₁_mem⟩ := hd₁.2 y hyΩ hy_tend t ht0 ht_tend
  obtain ⟨w₂, hw₂_tend, hw₂_mem⟩ := hd₂.2 _ hw₁_mem
    (by simpa using hy_tend.add (ht_tend.smul hw₁_tend)) t ht0 ht_tend
  exact ⟨fun k ↦ w₁ k + w₂ k, hw₁_tend.add hw₂_tend,
    fun k ↦ by simpa [smul_add, add_assoc] using hw₂_mem k⟩
@[simp, grind =] theorem mem_hypertangentCone_iff :
    d ∈ hypertangentCone Ω x ↔ x ∈ Ω ∧ ∃ ε > 0, ∀ y ∈ Ω ∩ Metric.ball x ε,
      ∀ w ∈ Metric.ball d ε, ∀ t, 0 < t → t < ε → y + t • w ∈ Ω := Iff.rfl
/-- Positive scalar homogeneity of `hypertangentCone Ω x`. -/
theorem smul_mem_hypertangentCone_of_pos {c : ℝ} (hc : 0 < c) (hd : d ∈ hypertangentCone Ω x) :
    c • d ∈ hypertangentCone Ω x := by
  obtain ⟨hx, ε, hε, hball⟩ := hd
  refine ⟨hx, min ε (min (c * ε) (ε / c)),
    lt_min hε (lt_min (mul_pos hc hε) (div_pos hε hc)), fun y hy w hw t ht0 htδ ↦ ?_⟩
  have hw' : c⁻¹ • w ∈ Metric.ball d ε := by
    rw [Metric.mem_ball, dist_eq_norm, show c⁻¹ • w - d = c⁻¹ • (w - c • d) by
      rw [smul_sub, inv_smul_smul₀ hc.ne'], norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
    have hw_n : ‖w - c • d‖ < c * ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        (Metric.mem_ball.1 hw).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_lt_mul_of_pos_left hw_n (inv_pos.2 hc)).trans_eq (inv_mul_cancel_left₀ hc.ne' ε)
  have ht' : c * t < ε := (mul_lt_mul_of_pos_left
    (htδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hc).trans_eq
    (mul_div_cancel₀ ε hc.ne')
  have hmem := hball y ⟨hy.1, Metric.ball_subset_ball (min_le_left _ _) hy.2⟩ (c⁻¹ • w) hw'
    (c * t) (mul_pos hc ht0) ht'
  have hct : c * t * c⁻¹ = t := by field_simp
  rwa [smul_smul, hct] at hmem
end TangentCones
section ConeSetProps
variable {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
/-- Convexity of `clarkeTangentCone Ω x`. -/
theorem convex_clarkeTangentCone : Convex ℝ (clarkeTangentCone Ω x) := fun _ hd₁ _ hd₂ _ _ ha hb _ ↦
  add_mem_clarkeTangentCone (smul_mem_clarkeTangentCone ha hd₁) (smul_mem_clarkeTangentCone hb hd₂)
/-- Closedness of `clarkeTangentCone Ω x`. -/
theorem isClosed_clarkeTangentCone : IsClosed (clarkeTangentCone Ω x) := by
  rw [← isSeqClosed_iff_isClosed]; intro u d hu hlim; rw [mem_clarkeTangentCone_iff_eventually]
  refine ⟨(hu 0).1, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  have hdist : ‖u N - d‖ < ε / 2 := by simpa [dist_eq_norm] using hN N le_rfl
  filter_upwards [(mem_clarkeTangentCone_iff_eventually.1 (hu N)).2 (ε / 2) (half_pos hε)]
    with p ⟨w, hw, hpΩ⟩
  refine ⟨w, ?_, hpΩ⟩
  calc ‖w - d‖ = ‖(w - u N) + (u N - d)‖ := by abel_nf
    _ ≤ ‖w - u N‖ + ‖u N - d‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hw hdist
    _ = ε := add_halves ε
/-- Openness of `hypertangentCone Ω x`. -/
theorem isOpen_hypertangentCone : IsOpen (hypertangentCone Ω x) := by
  rw [Metric.isOpen_iff]; rintro d ⟨hx, ε, hε, hball⟩
  refine ⟨ε / 2, half_pos hε, fun d' hd' ↦ ⟨hx, ε / 2, half_pos hε, fun y hy w hw t ht0 htε ↦ ?_⟩⟩
  exact hball y ⟨hy.1, Metric.ball_subset_ball (half_le_self hε.le) hy.2⟩ w
    (Metric.mem_ball.2 ((dist_triangle w d' d).trans_lt ((add_lt_add hw hd').trans_eq
      (add_halves ε)))) t ht0 (htε.trans (half_lt_self hε))
/-- Every hypertangent vector belongs to `clarkeTangentCone Ω x`. -/
theorem hypertangentCone_subset_clarkeTangentCone :
    hypertangentCone Ω x ⊆ clarkeTangentCone Ω x := by
  rintro d ⟨hx, ε, hε, hball⟩; rw [mem_clarkeTangentCone_iff_eventually]
  refine ⟨subset_closure hx, fun _ hδ ↦ ?_⟩
  filter_upwards [prod_mem_prod
    (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hε)))
    (Ioo_mem_nhdsGT hε)] with p ⟨⟨hpΩ, hp_ball⟩, ht0, htε⟩
  exact ⟨d, by simpa using hδ, hball p.1 ⟨hpΩ, hp_ball⟩ d (Metric.mem_ball_self hε) p.2 ht0 htε⟩
/-- `hypertangentCone Ω x` is contained in `interior (clarkeTangentCone Ω x)`. -/
theorem hypertangentCone_subset_interior_clarkeTangentCone :
    hypertangentCone Ω x ⊆ interior (clarkeTangentCone Ω x) :=
  interior_maximal (hypertangentCone_subset_clarkeTangentCone Ω x) (isOpen_hypertangentCone Ω x)
end ConeSetProps
section RockafellarCones
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {x d d₁ d₂ v d₀ : EuclideanSpace ℝ (Fin n)}
/-- Rockafellar perturbation: $v \in \mathcal{T}^{\mathrm{Cl}}_\Omega(x)$,
$d_0 \in \mathcal{T}^{\mathrm{H}}_\Omega(x)$, $\alpha > 0 \implies v + \alpha d_0 \in
\mathcal{T}^{\mathrm{H}}_\Omega(x)$. -/
theorem add_smul_mem_hypertangentCone_of_mem_clarkeTangentCone {α : ℝ}
    (hv : v ∈ clarkeTangentCone Ω x) (hd₀ : d₀ ∈ hypertangentCone Ω x) (hα : 0 < α) :
    v + α • d₀ ∈ hypertangentCone Ω x := by
  obtain ⟨hx, ε, hε, hball⟩ := hd₀
  by_contra hnot; rw [mem_hypertangentCone_iff, not_and] at hnot
  have hno_δ := hnot hx; push Not at hno_δ
  have hseq : ∀ k : ℕ, ∃ (y w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      y ∈ Ω ∩ Metric.ball x (invSucc k) ∧ w ∈ Metric.ball (v + α • d₀) (invSucc k) ∧
        0 < t ∧ t < invSucc k ∧ y + t • w ∉ Ω := fun k ↦ by
    obtain ⟨y, hy, w, hw, t, ht0, ht1, hf⟩ := hno_δ (invSucc k) (by positivity)
    exact ⟨y, w, t, hy, hw, ht0, ht1, hf⟩
  choose y w t hy hw ht0 ht1 hfail using hseq
  have hy_tend := tendsto_of_dist_lt_invSucc fun k ↦ Metric.mem_ball.1 (hy k).2
  have hw_tend := tendsto_of_dist_lt_invSucc fun k ↦ Metric.mem_ball.1 (hw k)
  have ht_tend := squeeze_zero (fun k ↦ (ht0 k).le) (fun k ↦ (ht1 k).le) tendsto_invSucc
  obtain ⟨u, hu_tend, hu_mem⟩ := hv.2 y (fun k ↦ (hy k).1) hy_tend t ht0 ht_tend
  have hz_tend : Tendsto (fun k ↦ y k + t k • u k) atTop (𝓝 x) := by
    simpa using hy_tend.add (ht_tend.smul hu_tend)
  have hd_tend : Tendsto (fun k ↦ α⁻¹ • (w k - u k)) atTop (𝓝 d₀) := by
    have hsub : Tendsto (fun k ↦ w k - u k) atTop (𝓝 (α • d₀)) := by simpa using hw_tend.sub hu_tend
    simpa [inv_smul_smul₀ hα.ne'] using hsub.const_smul α⁻¹
  obtain ⟨k, ⟨hzk, hdk⟩, hsk⟩ :=
    (((hz_tend.eventually (Metric.ball_mem_nhds x hε)).and
      (hd_tend.eventually (Metric.ball_mem_nhds d₀ hε))).and
      ((by simpa using ht_tend.const_mul α : Tendsto (fun k ↦ α * t k) atTop (𝓝 0)).eventually
        (gt_mem_nhds hε))).exists
  have hmem := hball _ ⟨hu_mem k, hzk⟩ _ hdk (α * t k) (mul_pos hα (ht0 k)) hsk
  have heq : (y k + t k • u k) + (α * t k) • (α⁻¹ • (w k - u k)) = y k + t k • w k := by
    rw [smul_smul, mul_comm α (t k), mul_assoc, mul_inv_cancel₀ hα.ne', mul_one,
      add_assoc, ← smul_add, add_sub_cancel]
  exact hfail k (heq ▸ hmem)
/-- Subadditivity of `hypertangentCone Ω x` under vector addition. -/
theorem add_mem_hypertangentCone (hd₁ : d₁ ∈ hypertangentCone Ω x)
    (hd₂ : d₂ ∈ hypertangentCone Ω x) : d₁ + d₂ ∈ hypertangentCone Ω x := by
  simpa using add_smul_mem_hypertangentCone_of_mem_clarkeTangentCone
    (hypertangentCone_subset_clarkeTangentCone Ω x hd₁) hd₂ zero_lt_one
/-- Convexity of `hypertangentCone Ω x`. -/
theorem convex_hypertangentCone (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Convex ℝ (hypertangentCone Ω x) := by
  intro a ha b hb c₁ c₂ hc₁ hc₂ hsum
  rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
  · rw [zero_add] at hsum; subst hsum; simpa using hb
  rcases eq_or_lt_of_le hc₂ with rfl | hc₂_pos
  · rw [add_zero] at hsum; subst hsum; simpa using ha
  exact add_mem_hypertangentCone
    (smul_mem_hypertangentCone_of_pos hc₁_pos ha) (smul_mem_hypertangentCone_of_pos hc₂_pos hb)
/-- Whenever `hypertangentCone Ω x` is nonempty, its closure equals `clarkeTangentCone Ω x`. -/
theorem closure_hypertangentCone_eq_clarkeTangentCone (hH : (hypertangentCone Ω x).Nonempty) :
    closure (hypertangentCone Ω x) = clarkeTangentCone Ω x := by
  refine Subset.antisymm (closure_minimal (hypertangentCone_subset_clarkeTangentCone Ω x)
    (isClosed_clarkeTangentCone Ω x)) ?_
  obtain ⟨d₀, hd₀⟩ := hH; intro v hv
  refine mem_closure_iff_seq_limit.2 ⟨fun k ↦ v + invSucc k • d₀,
    fun k ↦ add_smul_mem_hypertangentCone_of_mem_clarkeTangentCone hv hd₀ (by positivity), ?_⟩
  simpa using (tendsto_const_nhds (x := v)).add (tendsto_invSucc.smul_const d₀)
/-- Whenever `hypertangentCone Ω x` is nonempty, it equals `interior (clarkeTangentCone Ω x)`. -/
theorem hypertangentCone_eq_interior_clarkeTangentCone (hH : (hypertangentCone Ω x).Nonempty) :
    hypertangentCone Ω x = interior (clarkeTangentCone Ω x) := by
  refine Subset.antisymm (hypertangentCone_subset_interior_clarkeTangentCone Ω x) ?_
  obtain ⟨d₀, hd₀⟩ := hH; intro u hu
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hu)
  let α : ℝ := r / (2 * (‖d₀‖ + 1)); have hα : 0 < α := div_pos hr (by positivity)
  have hv_mem : u - α • d₀ ∈ clarkeTangentCone Ω x := hball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hα.le]
    calc α * ‖d₀‖ ≤ α * (‖d₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hα.le
      _ = r / 2 := by dsimp [α]; field_simp
      _ < r := half_lt_self hr
  simpa [sub_add_cancel] using add_smul_mem_hypertangentCone_of_mem_clarkeTangentCone hv_mem hd₀ hα
@[simp, grind =] theorem mem_literalPaperHypertangentCone_iff :
    d ∈ literalPaperHypertangentCone Ω x ↔ x ∈ Ω ∧ ∃ ε > 0, ∀ y ∈ Ω ∩ Metric.ball x ε,
      ∀ w ∈ Metric.ball x ε, ∀ t, 0 < t → t < ε → y + t • w ∈ Ω := Iff.rfl
/-- Counterexample on $\Omega = [1, \infty) \subset \mathbb{R}$ at $x_0 = 1$ showing
`literalPaperHypertangentCone Ω x₀` is not contained in `clarkeTangentCone Ω x₀`. -/
theorem not_literalPaperHypertangentCone_subset_clarkeTangentCone :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {z | 1 ≤ z 0};
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ);
    (-x₀) ∈ literalPaperHypertangentCone Ω x₀ ∧ (-x₀) ∉ clarkeTangentCone Ω x₀ ∧
      ¬ (literalPaperHypertangentCone Ω x₀ ⊆ clarkeTangentCone Ω x₀) := by
  intro Ω x₀; have hx₀_val : x₀ 0 = 1 := by simp [x₀]
  have hx₀_mem : x₀ ∈ Ω := by simp [Ω, hx₀_val]
  have hlit : (-x₀) ∈ literalPaperHypertangentCone Ω x₀ := by
    refine ⟨hx₀_mem, 1 / 2, by norm_num, fun y hy w hw t ht0 _ ↦ ?_⟩
    have hw_pos : 0 < w 0 := by linarith [(abs_lt.1 (coord_sub_lt_of_mem_ball 0 hw)).1, hx₀_val]
    have hy1 : 1 ≤ y 0 := hy.1
    change 1 ≤ (y + t • w) 0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
  have hnot_cl : (-x₀) ∉ clarkeTangentCone Ω x₀ := fun hcl ↦ by
    obtain ⟨w, hw_tend, hw_mem⟩ := hcl.2 (fun _ ↦ x₀) (fun _ ↦ hx₀_mem) tendsto_const_nhds
      invSucc (fun k ↦ by positivity) tendsto_invSucc
    have hw_nonneg : ∀ k, 0 ≤ w k 0 := fun k ↦ by
      have hk : 1 ≤ (x₀ + invSucc k • w k) 0 := hw_mem k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx₀_val] at hk
      nlinarith [show 0 < invSucc k by positivity]
    have hcoord_tend : Tendsto (fun k ↦ w k 0) atTop (𝓝 ((-x₀) 0)) := by
      simpa [Function.comp_def] using
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto (-x₀)).comp hw_tend
    have hlim : 0 ≤ (-x₀) 0 := ge_of_tendsto' hcoord_tend hw_nonneg
    simp [hx₀_val] at hlim; linarith
  exact ⟨hlit, hnot_cl, fun hsub ↦ hnot_cl (hsub hlit)⟩
end RockafellarCones

/-! ### Section 3: Local Lipschitz Continuity and Clarke-Jahn Generalized Derivative -/
section ClarkeJahnDefs
variable {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ)
  (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x d v : EuclideanSpace ℝ (Fin n))
/-- Local Lipschitz continuity of $g : \mathbb{R}^n \to \mathbb{R}$ near $x$ on $\Omega$. -/
@[expose, nolint defsWithUnderscore]
def IsLipschitzNearOn : Prop :=
  ∃ K ≥ 0, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ Ω, ∀ z ∈ U ∩ Ω, |g y - g z| ≤ K * ‖y - z‖
theorem isLipschitzNearOn_def : IsLipschitzNearOn Ω g x =
    (∃ K ≥ 0, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ Ω, ∀ z ∈ U ∩ Ω, |g y - g z| ≤ K * ‖y - z‖) := rfl
/-- Componentwise local Lipschitz continuity of $f$ near $x$ on $\Omega$. -/
@[expose, nolint defsWithUnderscore]
def IsVecLipschitzNearOn : Prop := ∀ i, IsLipschitzNearOn Ω (fun y ↦ f y i) x
theorem isVecLipschitzNearOn_def :
    IsVecLipschitzNearOn Ω f x = (∀ i, IsLipschitzNearOn Ω (fun y ↦ f y i) x) := rfl
/-- Feasible difference-quotient filter on $\Omega \subseteq \mathbb{R}^n$ at $(x, d)$. -/
@[expose, nolint defsWithUnderscore]
def clarkeJahnFilter : Filter (EuclideanSpace ℝ (Fin n) × ℝ) :=
  Filter.principal {p | p.1 ∈ Ω ∧ 0 < p.2 ∧ p.1 + p.2 • d ∈ Ω} ⊓ (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))
theorem clarkeJahnFilter_def : clarkeJahnFilter Ω x d =
    Filter.principal {p | p.1 ∈ Ω ∧ 0 < p.2 ∧ p.1 + p.2 • d ∈ Ω} ⊓ (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := rfl
/-- Clarke-Jahn upper difference-quotient limit $g^\circ_\Omega(x; d) \in \overline{\mathbb{R}}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def clarkeJahnQuotient : EReal :=
  Filter.limsup (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
    (((g (p.1 + p.2 • d) - g p.1) / p.2 : ℝ) : EReal)) (clarkeJahnFilter Ω x d)
theorem clarkeJahnQuotient_def : clarkeJahnQuotient Ω g x d =
    Filter.limsup (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (((g (p.1 + p.2 • d) - g p.1) / p.2 : ℝ) : EReal)) (clarkeJahnFilter Ω x d) := rfl
/-- Real-valued Clarke-Jahn generalized directional derivative $g^\circ(x; v)$ extended by
continuity from `hypertangentCone Ω x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def clarkeJahnDirDeriv : ℝ :=
  limUnder (𝓝[hypertangentCone Ω x] v) (fun d ↦ (clarkeJahnQuotient Ω g x d).toReal)
theorem clarkeJahnDirDeriv_def : clarkeJahnDirDeriv Ω g x v =
    limUnder (𝓝[hypertangentCone Ω x] v) (fun d ↦ (clarkeJahnQuotient Ω g x d).toReal) := rfl
end ClarkeJahnDefs

section ClarkeJahn
variable {n m : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
  {g g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
  {x d d₁ d₂ v : EuclideanSpace ℝ (Fin n)} {K : ℝ}
@[simp, grind =] theorem isLipschitzNearOn_iff : IsLipschitzNearOn Ω g x ↔
    ∃ K ≥ 0, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ Ω, ∀ z ∈ U ∩ Ω, |g y - g z| ≤ K * ‖y - z‖ := Iff.rfl
/-- Closure of `IsLipschitzNearOn` under pointwise addition. -/
theorem IsLipschitzNearOn.add (hg₁ : IsLipschitzNearOn Ω g₁ x) (hg₂ : IsLipschitzNearOn Ω g₂ x) :
    IsLipschitzNearOn Ω (fun y ↦ g₁ y + g₂ y) x := by
  obtain ⟨K₁, hK₁, U₁, hU₁, hl₁⟩ := hg₁; obtain ⟨K₂, hK₂, U₂, hU₂, hl₂⟩ := hg₂
  refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun y hy z hz ↦ ?_⟩
  calc |(g₁ y + g₂ y) - (g₁ z + g₂ z)| = |(g₁ y - g₁ z) + (g₂ y - g₂ z)| := by ring_nf
    _ ≤ |g₁ y - g₁ z| + |g₂ y - g₂ z| := abs_add_le _ _
    _ ≤ K₁ * ‖y - z‖ + K₂ * ‖y - z‖ :=
      add_le_add (hl₁ y ⟨hy.1.1, hy.2⟩ z ⟨hz.1.1, hz.2⟩) (hl₂ y ⟨hy.1.2, hy.2⟩ z ⟨hz.1.2, hz.2⟩)
    _ = (K₁ + K₂) * ‖y - z‖ := (add_mul _ _ _).symm
@[simp, grind =] theorem isVecLipschitzNearOn_iff :
    IsVecLipschitzNearOn Ω f x ↔ ∀ i, IsLipschitzNearOn Ω (fun y ↦ f y i) x := Iff.rfl
/-- Ambient local Lipschitz continuity implies `IsLipschitzNearOn Ω g x`. -/
theorem isLipschitzNearOn_of_isLocallyLipschitzAt (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hg : VariationalAnalysis.IsLocallyLipschitzAt g x) : IsLipschitzNearOn Ω g x := by
  obtain ⟨L, hL, V, hV, hlip⟩ := hg; exact ⟨L, hL, V, hV, fun y hy z hz ↦ hlip y hy.1 z hz.1⟩
/-- On `Set.univ`, `IsLipschitzNearOn` coincides with `VariationalAnalysis.IsLocallyLipschitzAt`. -/
theorem isLipschitzNearOn_univ_iff :
    IsLipschitzNearOn Set.univ g x ↔ VariationalAnalysis.IsLocallyLipschitzAt g x := by
  simp [isLipschitzNearOn_iff, ge_iff_le]
/-- On `hypertangentCone Ω x`, `clarkeJahnFilter Ω x d = 𝓝[Ω] x ×ˢ 𝓝[>] 0`. -/
theorem clarkeJahnFilter_eq_of_mem_hypertangentCone (hd : d ∈ hypertangentCone Ω x) :
    clarkeJahnFilter Ω x d = 𝓝[Ω] x ×ˢ 𝓝[>] (0 : ℝ) := by
  obtain ⟨_, ε, hε, hball⟩ := hd; apply le_antisymm
  · rw [clarkeJahnFilter_def, Filter.le_prod]
    exact ⟨tendsto_nhdsWithin_iff.2 ⟨tendsto_fst.mono_left inf_le_right,
      Filter.mem_inf_of_left (Filter.mem_principal.2 fun p hp ↦ hp.1)⟩,
      tendsto_snd.mono_left inf_le_right⟩
  · rw [clarkeJahnFilter_def]
    refine le_inf (Filter.le_principal_iff.2 ?_) (prod_mono_left _ nhdsWithin_le_nhds)
    filter_upwards [prod_mem_prod
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hε)))
      (Ioo_mem_nhdsGT hε)] with p ⟨⟨hpΩ, hp_ball⟩, ht0, htε⟩
    exact ⟨hpΩ, ht0, hball p.1 ⟨hpΩ, hp_ball⟩ d (Metric.mem_ball_self hε) p.2 ht0 htε⟩
/-- For $d \in \mathcal{T}^{\mathrm{H}}_\Omega(x)$, `clarkeJahnFilter Ω x d` is nontrivial. -/
theorem clarkeJahnFilter_neBot_of_mem_hypertangentCone (hd : d ∈ hypertangentCone Ω x) :
    (clarkeJahnFilter Ω x d).NeBot := by
  rw [clarkeJahnFilter_eq_of_mem_hypertangentCone hd]
  exact Filter.prod_neBot.2 ⟨mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hd.1),
    inferInstance⟩
private lemma eventually_clarkeJahn_mem_inter (hU : U ∈ 𝓝 x) (hd : d ∈ hypertangentCone Ω x) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω] x ×ˢ 𝓝[>] (0 : ℝ),
      p.1 ∈ U ∩ Ω ∧ p.1 + p.2 • d ∈ U ∩ Ω ∧ 0 < p.2 := by
  obtain ⟨_, ε, hε, hball⟩ := hd; obtain ⟨r, hr, hU_ball⟩ := Metric.mem_nhds_iff.1 hU
  let τ : ℝ := min ε (r / (2 * (‖d‖ + 1)))
  filter_upwards [prod_mem_prod
    (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (lt_min hε (half_pos hr)))))
    (Ioo_mem_nhdsGT (lt_min hε (div_pos hr (by positivity)) : 0 < τ))]
    with p ⟨⟨hpΩ, hp_ball⟩, ht0, htτ⟩
  have hpdU : p.1 + p.2 • d ∈ U := hU_ball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, show p.1 + p.2 • d - x = (p.1 - x) + p.2 • d by abel]
    have hy_lt : ‖p.1 - x‖ < r / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        (Metric.mem_ball.1 hp_ball).trans_le (min_le_right _ _)
    have htd_lt : ‖p.2 • d‖ < r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      calc p.2 * ‖d‖ ≤ p.2 * (‖d‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ < (r / (2 * (‖d‖ + 1))) * (‖d‖ + 1) :=
          mul_lt_mul_of_pos_right (htτ.trans_le (min_le_right _ _)) (by positivity)
        _ = r / 2 := by field_simp
    exact (norm_add_le _ _).trans_lt ((add_lt_add hy_lt htd_lt).trans_eq (add_halves r))
  exact ⟨⟨hU_ball (Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hr.le)) hp_ball),
    hpΩ⟩, ⟨hpdU, hball p.1 ⟨hpΩ, Metric.ball_subset_ball (min_le_left _ _) hp_ball⟩ d
      (Metric.mem_ball_self hε) p.2 ht0 (htτ.trans_le (min_le_left _ _))⟩, ht0⟩
private lemma eventually_abs_clarkeJahn_le (hU : U ∈ 𝓝 x)
    (hlip : ∀ y ∈ U ∩ Ω, ∀ z ∈ U ∩ Ω, |g y - g z| ≤ K * ‖y - z‖)
    (hd : d ∈ hypertangentCone Ω x) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω] x ×ˢ 𝓝[>] (0 : ℝ),
      |(g (p.1 + p.2 • d) - g p.1) / p.2| ≤ K * ‖d‖ := by
  filter_upwards [eventually_clarkeJahn_mem_inter hU hd] with p ⟨hp₁, hp₂, ht0⟩
  rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
  calc |g (p.1 + p.2 • d) - g p.1| ≤ K * ‖p.1 + p.2 • d - p.1‖ := hlip _ hp₂ _ hp₁
    _ = K * ‖d‖ * p.2 := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]; ring
/-- Finiteness from below (`≠ ⊥`) of `clarkeJahnQuotient` on `hypertangentCone Ω x`. -/
theorem clarkeJahnQuotient_ne_bot (hg : IsLipschitzNearOn Ω g x) (hd : d ∈ hypertangentCone Ω x) :
    clarkeJahnQuotient Ω g x d ≠ ⊥ := by
  obtain ⟨K, _, U, hU, hlip⟩ := hg
  have hne := clarkeJahnFilter_eq_of_mem_hypertangentCone hd ▸
    clarkeJahnFilter_neBot_of_mem_hypertangentCone hd
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-(K * ‖d‖))) ?_
  rw [clarkeJahnQuotient_def, clarkeJahnFilter_eq_of_mem_hypertangentCone hd]
  exact @ereal_le_limsup_of_eventually_le _ _ hne _ _ <|
    (eventually_abs_clarkeJahn_le hU hlip hd).mono fun _ hp ↦ EReal.coe_le_coe_iff.2 (abs_le.1 hp).1
/-- Finiteness from above (`≠ ⊤`) of `clarkeJahnQuotient` on `hypertangentCone Ω x`. -/
theorem clarkeJahnQuotient_ne_top (hg : IsLipschitzNearOn Ω g x) (hd : d ∈ hypertangentCone Ω x) :
    clarkeJahnQuotient Ω g x d ≠ ⊤ := by
  obtain ⟨K, _, U, hU, hlip⟩ := hg
  have hne := clarkeJahnFilter_eq_of_mem_hypertangentCone hd ▸
    clarkeJahnFilter_neBot_of_mem_hypertangentCone hd
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (K * ‖d‖)) ?_
  rw [clarkeJahnQuotient_def, clarkeJahnFilter_eq_of_mem_hypertangentCone hd]
  exact @ereal_limsup_le_of_eventually_le _ _ hne _ _ <|
    (eventually_abs_clarkeJahn_le hU hlip hd).mono fun _ hp ↦ EReal.coe_le_coe_iff.2 (abs_le.1 hp).2
/-- Real coercion identity for `clarkeJahnQuotient` on `hypertangentCone Ω x`. -/
theorem coe_toReal_clarkeJahnQuotient (hg : IsLipschitzNearOn Ω g x)
    (hd : d ∈ hypertangentCone Ω x) :
    ((clarkeJahnQuotient Ω g x d).toReal : EReal) = clarkeJahnQuotient Ω g x d :=
  EReal.coe_toReal (clarkeJahnQuotient_ne_top hg hd) (clarkeJahnQuotient_ne_bot hg hd)
/-- Sum subadditivity of `clarkeJahnQuotient` in the objective on `hypertangentCone Ω x`. -/
theorem clarkeJahnQuotient_func_add_le (hg₁ : IsLipschitzNearOn Ω g₁ x)
    (hd : d ∈ hypertangentCone Ω x) :
    clarkeJahnQuotient Ω (fun y ↦ g₁ y + g₂ y) x d ≤
      clarkeJahnQuotient Ω g₁ x d + clarkeJahnQuotient Ω g₂ x d := by
  let u₁ : EuclideanSpace ℝ (Fin n) × ℝ → EReal :=
    fun p ↦ (((g₁ (p.1 + p.2 • d) - g₁ p.1) / p.2 : ℝ) : EReal)
  let u₂ : EuclideanSpace ℝ (Fin n) × ℝ → EReal :=
    fun p ↦ (((g₂ (p.1 + p.2 • d) - g₂ p.1) / p.2 : ℝ) : EReal)
  have hdecomp : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ((((g₁ (p.1 + p.2 • d) + g₂ (p.1 + p.2 • d)) - (g₁ p.1 + g₂ p.1)) / p.2 : ℝ) : EReal)) =
      u₁ + u₂ := by
    ext p; change _ = u₁ p + u₂ p; dsimp [u₁, u₂]; rw [← EReal.coe_add]; congr 1; ring
  rw [clarkeJahnQuotient_def, hdecomp]
  exact EReal.limsup_add_le (.inl (clarkeJahnQuotient_ne_bot hg₁ hd))
    (.inl (clarkeJahnQuotient_ne_top hg₁ hd))
/-- Directional $K$-Lipschitz continuity of $(g^\circ_\Omega(x; \cdot)).\mathrm{toReal}$ on
`hypertangentCone Ω x`. -/
theorem abs_toReal_clarkeJahnQuotient_sub_le (hK : 0 ≤ K) (hU : U ∈ 𝓝 x)
    (hlip : ∀ y ∈ U ∩ Ω, ∀ z ∈ U ∩ Ω, |g y - g z| ≤ K * ‖y - z‖)
    (hd₁ : d₁ ∈ hypertangentCone Ω x) (hd₂ : d₂ ∈ hypertangentCone Ω x) :
    |(clarkeJahnQuotient Ω g x d₁).toReal - (clarkeJahnQuotient Ω g x d₂).toReal| ≤
      K * ‖d₁ - d₂‖ := by
  have hg : IsLipschitzNearOn Ω g x := ⟨K, hK, U, hU, hlip⟩
  have hone : ∀ {a b : EuclideanSpace ℝ (Fin n)},
      a ∈ hypertangentCone Ω x → b ∈ hypertangentCone Ω x →
        (clarkeJahnQuotient Ω g x a).toReal - (clarkeJahnQuotient Ω g x b).toReal ≤
          K * ‖a - b‖ := fun {a b} ha hb ↦ le_of_forall_pos_le_add fun δ hδ ↦ by
    set rb : ℝ := (clarkeJahnQuotient Ω g x b).toReal
    have hlt_b : clarkeJahnQuotient Ω g x b < ((rb + δ : ℝ) : EReal) := by
      rw [← coe_toReal_clarkeJahnQuotient hg hb, EReal.coe_lt_coe_iff]; linarith
    rw [clarkeJahnQuotient_def, clarkeJahnFilter_eq_of_mem_hypertangentCone hb] at hlt_b
    have hne := clarkeJahnFilter_eq_of_mem_hypertangentCone ha ▸
      clarkeJahnFilter_neBot_of_mem_hypertangentCone ha
    have ha_le : clarkeJahnQuotient Ω g x a ≤ ((rb + K * ‖a - b‖ + δ : ℝ) : EReal) := by
      rw [clarkeJahnQuotient_def, clarkeJahnFilter_eq_of_mem_hypertangentCone ha]
      refine @ereal_limsup_le_of_eventually_le _ _ hne _ _ ?_
      filter_upwards [eventually_lt_of_limsup_lt hlt_b, eventually_clarkeJahn_mem_inter hU ha,
        eventually_clarkeJahn_mem_inter hU hb] with p hpb ⟨_, hpa₂, ht0⟩ ⟨_, hpb₂, _⟩
      rw [EReal.coe_lt_coe_iff] at hpb; rw [EReal.coe_le_coe_iff]
      have hdiff_le : (g (p.1 + p.2 • a) - g (p.1 + p.2 • b)) / p.2 ≤ K * ‖a - b‖ := by
        rw [div_le_iff₀ ht0]
        calc g (p.1 + p.2 • a) - g (p.1 + p.2 • b)
            ≤ |g (p.1 + p.2 • a) - g (p.1 + p.2 • b)| := le_abs_self _
          _ ≤ K * ‖(p.1 + p.2 • a) - (p.1 + p.2 • b)‖ := hlip _ hpa₂ _ hpb₂
          _ = K * ‖a - b‖ * p.2 := by
            rw [show (p.1 + p.2 • a) - (p.1 + p.2 • b) = p.2 • (a - b) by
              rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht0.le]; ring
      have hsplit : (g (p.1 + p.2 • a) - g p.1) / p.2 =
          (g (p.1 + p.2 • a) - g (p.1 + p.2 • b)) / p.2 +
            (g (p.1 + p.2 • b) - g p.1) / p.2 := by ring
      linarith
    rw [← coe_toReal_clarkeJahnQuotient hg ha, EReal.coe_le_coe_iff] at ha_le; linarith
  exact abs_sub_le_iff.2 ⟨hone hd₁ hd₂, norm_sub_rev d₁ d₂ ▸ hone hd₂ hd₁⟩
private lemma lipschitzOnWith_toReal_clarkeJahnQuotient (hK : 0 ≤ K) (hU : U ∈ 𝓝 x)
    (hlip : ∀ y ∈ U ∩ Ω, ∀ z ∈ U ∩ Ω, |g y - g z| ≤ K * ‖y - z‖) :
    LipschitzOnWith (Real.toNNReal K)
      (fun d ↦ (clarkeJahnQuotient Ω g x d).toReal) (hypertangentCone Ω x) :=
  LipschitzOnWith.of_dist_le_mul fun d₁ hd₁ d₂ hd₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K hK]
    exact abs_toReal_clarkeJahnQuotient_sub_le hK hU hlip hd₁ hd₂
/-- Convergence of $\lim_{d \in \mathcal{T}^{\mathrm{H}}_\Omega(x),\, d \to v} g^\circ_\Omega(x; d)$
at every $v \in \overline{\mathcal{T}^{\mathrm{H}}_\Omega(x)}$ under `IsLipschitzNearOn Ω g x`. -/
theorem exists_tendsto_clarkeJahnQuotient_of_mem_closure (hg : IsLipschitzNearOn Ω g x)
    (hv : v ∈ closure (hypertangentCone Ω x)) :
    Tendsto (fun d ↦ (clarkeJahnQuotient Ω g x d).toReal)
      (𝓝[hypertangentCone Ω x] v) (𝓝 (clarkeJahnDirDeriv Ω g x v)) := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hg
  have : (𝓝[hypertangentCone Ω x] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  obtain ⟨G, hG_lip, hG_eq⟩ := (lipschitzOnWith_toReal_clarkeJahnQuotient hK hU hlip).extend_real
  have htend : Tendsto (fun d ↦ (clarkeJahnQuotient Ω g x d).toReal)
      (𝓝[hypertangentCone Ω x] v) (𝓝 (G v)) :=
    hG_lip.continuous.continuousWithinAt.tendsto.congr'
      (eventually_nhdsWithin_of_forall fun d hd ↦ (hG_eq hd).symm)
  rwa [clarkeJahnDirDeriv_def, htend.limUnder_eq]
/-- Agreement of `clarkeJahnDirDeriv` with `(clarkeJahnQuotient Ω g x d).toReal` on
`hypertangentCone Ω x`. -/
theorem clarkeJahnDirDeriv_eq_toReal_of_mem_hypertangentCone (hg : IsLipschitzNearOn Ω g x)
    (hd : d ∈ hypertangentCone Ω x) :
    clarkeJahnDirDeriv Ω g x d = (clarkeJahnQuotient Ω g x d).toReal := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hg
  have : (𝓝[hypertangentCone Ω x] d).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hd)
  exact ((lipschitzOnWith_toReal_clarkeJahnQuotient hK hU hlip).continuousOn.continuousWithinAt
    hd).tendsto.limUnder_eq
/-- Subadditivity of `clarkeJahnDirDeriv` in the objective at
$v \in \overline{\mathcal{T}^{\mathrm{H}}_\Omega(x)}$. -/
theorem clarkeJahnDirDeriv_func_add_le (hg₁ : IsLipschitzNearOn Ω g₁ x)
    (hg₂ : IsLipschitzNearOn Ω g₂ x) (hv : v ∈ closure (hypertangentCone Ω x)) :
    clarkeJahnDirDeriv Ω (fun y ↦ g₁ y + g₂ y) x v ≤
      clarkeJahnDirDeriv Ω g₁ x v + clarkeJahnDirDeriv Ω g₂ x v := by
  have : (𝓝[hypertangentCone Ω x] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  refine le_of_tendsto_of_tendsto
    (exists_tendsto_clarkeJahnQuotient_of_mem_closure (hg₁.add hg₂) hv)
    ((exists_tendsto_clarkeJahnQuotient_of_mem_closure hg₁ hv).add
      (exists_tendsto_clarkeJahnQuotient_of_mem_closure hg₂ hv)) ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, coe_toReal_clarkeJahnQuotient (hg₁.add hg₂) hd,
    coe_toReal_clarkeJahnQuotient hg₁ hd, coe_toReal_clarkeJahnQuotient hg₂ hd]
  exact clarkeJahnQuotient_func_add_le hg₁ hd
end ClarkeJahn
/-! ### Section 3: Necessary Optimality Conditions and Separating Witnesses -/
section NecessaryOptimality
variable {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xHat d v : EuclideanSpace ℝ (Fin n)}
/-- Necessary optimality on `hypertangentCone Ω xHat` when $m \ge 1$ (`[NeZero m]`): some $i$
satisfies $0 \le f^\circ_i(\hat{x}; d)$. -/
theorem exists_nonneg_clarkeJahnQuotient_of_mem_hypertangentCone [NeZero m]
    (hOpt : IsLocallyParetoOptimal Ω f xHat) (hd : d ∈ hypertangentCone Ω xHat) :
    ∃ i : Fin m, (0 : EReal) ≤ clarkeJahnQuotient Ω (fun x ↦ f x i) xHat d := by
  obtain ⟨hxHat, N, hN, hndom⟩ := hOpt; obtain ⟨_, ε, hε, hball⟩ := id hd
  have ht_pos : ∀ k, 0 < invSucc k := fun k ↦ by positivity
  have hline : Tendsto (fun k ↦ xHat + invSucc k • d) atTop (𝓝 xHat) := by
    simpa using (tendsto_const_nhds (x := xHat)).add (tendsto_invSucc.smul_const d)
  have hev : ∀ᶠ k in atTop, ∃ i : Fin m,
      ((0 : ℝ) : EReal) ≤ (((f (xHat + invSucc k • d) i - f xHat i) / invSucc k : ℝ) : EReal) := by
    filter_upwards [hline.eventually hN, tendsto_invSucc.eventually (gt_mem_nhds hε)]
      with k hkN hkε
    obtain ⟨i, hi⟩ := exists_le_of_not_objDominates (hndom _ ⟨hkN,
      hball xHat ⟨hxHat, Metric.mem_ball_self hε⟩ d (Metric.mem_ball_self hε) _ (ht_pos k) hkε⟩)
    exact ⟨i, EReal.coe_le_coe_iff.2 (div_nonneg (sub_nonneg.2 hi) (ht_pos k).le)⟩
  obtain ⟨i, hfreq_i⟩ := Filter.frequently_exists.1 hev.frequently
  have htend_prod : Tendsto (fun k ↦ (xHat, invSucc k)) atTop (𝓝[Ω] xHat ×ˢ 𝓝[>] (0 : ℝ)) :=
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Eventually.of_forall fun _ ↦ hxHat⟩).prodMk
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_invSucc, Eventually.of_forall ht_pos⟩)
  refine ⟨i, ?_⟩; rw [clarkeJahnQuotient_def, clarkeJahnFilter_eq_of_mem_hypertangentCone hd]
  exact (ereal_le_limsup_of_frequently_le hfreq_i).trans
    (ereal_limsup_comp_le_of_tendsto htend_prod
      (fun p ↦ (((f (p.1 + p.2 • d) i - f p.1 i) / p.2 : ℝ) : EReal)))
/-- Real-valued hypertangent necessary optimality condition under `IsVecLipschitzNearOn`. -/
theorem exists_nonneg_toReal_clarkeJahnQuotient_of_mem_hypertangentCone [NeZero m]
    (hLip : IsVecLipschitzNearOn Ω f xHat) (hOpt : IsLocallyParetoOptimal Ω f xHat)
    (hd : d ∈ hypertangentCone Ω xHat) :
    ∃ i : Fin m, 0 ≤ (clarkeJahnQuotient Ω (fun x ↦ f x i) xHat d).toReal := by
  obtain ⟨i, hi⟩ := exists_nonneg_clarkeJahnQuotient_of_mem_hypertangentCone hOpt hd
  exact ⟨i, EReal.coe_nonneg.1 ((coe_toReal_clarkeJahnQuotient (hLip i) hd).symm ▸ hi)⟩
/-- Limit-extension optimality on $\overline{\mathcal{T}^{\mathrm{H}}_\Omega(\hat{x})}$. -/
theorem exists_tendsto_clarkeJahn_and_nonneg_of_mem_closure_hypertangentCone [NeZero m]
    (hLip : IsVecLipschitzNearOn Ω f xHat) (hOpt : IsLocallyParetoOptimal Ω f xHat)
    (hv : v ∈ closure (hypertangentCone Ω xHat)) :
    (∀ i : Fin m, Tendsto (fun d ↦ (clarkeJahnQuotient Ω (fun x ↦ f x i) xHat d).toReal)
      (𝓝[hypertangentCone Ω xHat] v) (𝓝 (clarkeJahnDirDeriv Ω (fun x ↦ f x i) xHat v))) ∧
    ∃ i : Fin m, 0 ≤ clarkeJahnDirDeriv Ω (fun x ↦ f x i) xHat v := by
  have htend := fun i ↦ exists_tendsto_clarkeJahnQuotient_of_mem_closure (hLip i) hv
  have : (𝓝[hypertangentCone Ω xHat] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  have hev := eventually_nhdsWithin_of_forall (a := v) fun _ hd ↦
    exists_nonneg_toReal_clarkeJahnQuotient_of_mem_hypertangentCone hLip hOpt hd
  obtain ⟨i, hfreq_i⟩ := Filter.frequently_exists.1 hev.frequently
  exact ⟨htend, i, isClosed_Ici.mem_of_frequently_of_tendsto hfreq_i (htend i)⟩
/-- Nonsmooth necessary optimality on `clarkeTangentCone Ω xHat` when
`(hypertangentCone Ω xHat).Nonempty`. -/
theorem exists_nonneg_clarkeJahnDirDeriv_of_isLocallyParetoOptimal [NeZero m]
    (hLip : IsVecLipschitzNearOn Ω f xHat) (hOpt : IsLocallyParetoOptimal Ω f xHat)
    (hH : (hypertangentCone Ω xHat).Nonempty) (hd : d ∈ clarkeTangentCone Ω xHat) :
    ∃ i : Fin m, 0 ≤ clarkeJahnDirDeriv Ω (fun x ↦ f x i) xHat d := by
  rw [← closure_hypertangentCone_eq_clarkeTangentCone hH] at hd
  exact (exists_tendsto_clarkeJahn_and_nonneg_of_mem_closure_hypertangentCone hLip hOpt hd).2
/-- Ambient Clarke directional derivative necessary optimality on arbitrary feasible $\Omega$. -/
theorem exists_nonneg_clarkeDirDeriv_of_isLocallyParetoOptimal [NeZero m]
    (hLip : ∀ i : Fin m, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xHat)
    (hOpt : IsLocallyParetoOptimal Ω f xHat) (hd : d ∈ clarkeTangentCone Ω xHat) :
    ∃ i : Fin m, (0 : EReal) ≤ VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xHat d := by
  obtain ⟨hxHat, N, hN, hndom⟩ := hOpt
  have ht_pos : ∀ k, 0 < invSucc k := fun k ↦ by positivity
  obtain ⟨w, hw_tend, hw_mem⟩ := hd.2 (fun _ ↦ xHat) (fun _ ↦ hxHat) tendsto_const_nhds
    invSucc ht_pos tendsto_invSucc
  have hxw_tend : Tendsto (fun k ↦ xHat + invSucc k • w k) atTop (𝓝 xHat) := by
    simpa using (tendsto_const_nhds (x := xHat)).add (tendsto_invSucc.smul hw_tend)
  have hev_ex := (hxw_tend.eventually hN).mono fun k hkN ↦
    exists_le_of_not_objDominates (hndom _ ⟨hkN, hw_mem k⟩)
  obtain ⟨i, hfreq_i⟩ := Filter.frequently_exists.1 hev_ex.frequently
  obtain ⟨K, hKi⟩ := hLip i; have hcoe := hKi.coe_toReal_clarkeDirDeriv d
  rcases hKi with ⟨_, U, hU, hlip_i⟩
  refine ⟨i, ?_⟩; rw [← hcoe, EReal.coe_nonneg]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hxd_tend : Tendsto (fun k ↦ xHat + invSucc k • d) atTop (𝓝 xHat) := by
    simpa using (tendsto_const_nhds (x := xHat)).add (tendsto_invSucc.smul_const d)
  have hsub : Tendsto (fun k ↦ ‖d - w k‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := d)).sub hw_tend).norm
  have hnorm_tend : Tendsto (fun k ↦ K * ‖d - w k‖) atTop (𝓝 0) := by simpa using hsub.const_mul K
  have hev_lip : ∀ᶠ k in atTop,
      -ε ≤ (f (xHat + invSucc k • d) i - f (xHat + invSucc k • w k) i) / invSucc k := by
    filter_upwards [hxd_tend.eventually hU, hxw_tend.eventually hU,
      hnorm_tend.eventually (gt_mem_nhds hε)] with k hkdU hkwU hkK
    have habs : |f (xHat + invSucc k • d) i - f (xHat + invSucc k • w k) i| ≤
        invSucc k * (K * ‖d - w k‖) := by
      calc |f (xHat + invSucc k • d) i - f (xHat + invSucc k • w k) i|
          ≤ K * ‖(xHat + invSucc k • d) - (xHat + invSucc k • w k)‖ := hlip_i _ hkdU _ hkwU
        _ = invSucc k * (K * ‖d - w k‖) := by
          rw [show (xHat + invSucc k • d) - (xHat + invSucc k • w k) = invSucc k • (d - w k) by
            rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg (ht_pos k).le]; ring
    rw [le_div_iff₀ (ht_pos k)]; nlinarith [(abs_le.1 habs).1, ht_pos k]
  have hfreq_quot : ∃ᶠ k in atTop,
      ((-ε : ℝ) : EReal) ≤ (((f (xHat + invSucc k • d) i - f xHat i) / invSucc k : ℝ) : EReal) := by
    refine (hfreq_i.and_eventually hev_lip).mono fun k ⟨hle_w, hlip_k⟩ ↦ ?_
    rw [EReal.coe_le_coe_iff]; have hnn := div_nonneg (sub_nonneg.2 hle_w) (ht_pos k).le
    have hsp : (f (xHat + invSucc k • d) i - f xHat i) / invSucc k =
        (f (xHat + invSucc k • d) i - f (xHat + invSucc k • w k) i) / invSucc k +
          (f (xHat + invSucc k • w k) i - f xHat i) / invSucc k := by ring
    linarith
  have htend_prod : Tendsto (fun k ↦ (xHat, invSucc k)) atTop (𝓝 xHat ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_const_nhds.prodMk
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_invSucc, Eventually.of_forall ht_pos⟩)
  have hle_dir :
      ((-ε : ℝ) : EReal) ≤ VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xHat d := by
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    exact (ereal_le_limsup_of_frequently_le hfreq_quot).trans
      (ereal_limsup_comp_le_of_tendsto htend_prod
        (fun p ↦ (((f (p.1 + p.2 • d) i - f p.1 i) / p.2 : ℝ) : EReal)))
  linarith [EReal.coe_le_coe_iff.1 (hcoe.symm ▸ hle_dir)]
end NecessaryOptimality
/-! ### Section 1–3 Separating and Intended-Domain Benchmark Witnesses -/
/-- Smooth cubic-arc feasible set $\Omega = \{(s, s^3) : s \ge 0\} \subset \mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
def cubicArcSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 1 = (x 0) ^ 3}
theorem cubicArcSet_def :
    cubicArcSet = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = (x 0) ^ 3} := rfl
@[simp, grind =] theorem mem_cubicArcSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cubicArcSet ↔ 0 ≤ x 0 ∧ x 1 = (x 0) ^ 3 := Iff.rfl
/-- On `cubicArcSet`, $0$ is Pareto optimal for $f(x) = (x_0)$ and $e_0 = (1, 0) \in
\mathcal{T}^{\mathrm{Cl}}_\Omega(0)$, yet $\mathcal{T}^{\mathrm{H}}_\Omega(0) = \emptyset$ and
`clarkeJahnFilter cubicArcSet 0 e_0 = ⊥`. -/
theorem cubicArc_hypertangent_empty_and_clarkeJahnFilter_bot :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ);
    IsParetoOptimal cubicArcSet (fun x ↦ ![x 0]) 0 ∧ hypertangentCone cubicArcSet 0 = ∅ ∧
      e₀ ∈ clarkeTangentCone cubicArcSet 0 ∧
      {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        p.1 ∈ cubicArcSet ∧ 0 < p.2 ∧ p.1 + p.2 • e₀ ∈ cubicArcSet} = ∅ ∧
      clarkeJahnFilter cubicArcSet 0 e₀ = ⊥ := by
  intro e₀; have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ cubicArcSet := by simp [cubicArcSet]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have hemp : {p : EuclideanSpace ℝ (Fin 2) × ℝ |
      p.1 ∈ cubicArcSet ∧ 0 < p.2 ∧ p.1 + p.2 • e₀ ∈ cubicArcSet} = ∅ := by
    refine eq_empty_of_forall_notMem ?_; rintro ⟨y, t⟩ ⟨hy, ht0, hyt⟩
    rw [mem_cubicArcSet_iff] at hy hyt
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀_0, he₀_1, mul_one,
      mul_zero, add_zero] at hyt
    nlinarith [hy.2, hyt.2, sq_nonneg (y 0), mul_nonneg hy.1 ht0.le, sq_pos_of_pos ht0]
  refine ⟨⟨h0_mem, fun x hx ⟨_, i, hi⟩ ↦ ?_⟩,
    eq_empty_of_forall_notMem fun d ⟨_, ε, hε, hball⟩ ↦ ?_,
    ⟨subset_closure h0_mem, fun y hyΩ hy_tend t ht0 ht_tend ↦ ?_⟩, hemp, ?_⟩
  · fin_cases i; change x 0 < (0 : EuclideanSpace ℝ (Fin 2)) 0 at hi
    rw [PiLp.zero_apply] at hi; linarith [hx.1]
  · let w' : EuclideanSpace ℝ (Fin 2) := d + (ε / 2) • EuclideanSpace.single 1 (1 : ℝ)
    have hw' := add_smul_single_mem_ball d 1
      (by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε)
    have hm₁ := hball 0 ⟨h0_mem, Metric.mem_ball_self hε⟩ d (Metric.mem_ball_self hε)
      (ε / 2) (half_pos hε) (half_lt_self hε)
    have hm₂ := hball 0 ⟨h0_mem, Metric.mem_ball_self hε⟩ w' hw'
      (ε / 2) (half_pos hε) (half_lt_self hε)
    simp only [zero_add, mem_cubicArcSet_iff, PiLp.smul_apply, smul_eq_mul] at hm₁ hm₂
    rw [show w' 0 = d 0 by simp [w'], show w' 1 = d 1 + ε / 2 by simp [w']] at hm₂
    nlinarith [hm₁.2, hm₂.2, half_pos hε]
  · let φ := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      φ ![1, 3 * (y k 0) ^ 2 + 3 * y k 0 * t k + (t k) ^ 2]
    have hy0 : Tendsto (fun k ↦ y k 0) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto
        (0 : EuclideanSpace ℝ (Fin 2))).comp hy_tend
    have hw1 : Tendsto (fun k ↦ 3 * (y k 0) ^ 2 + 3 * y k 0 * t k + (t k) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ 3 * (y k 0) ^ 2) atTop (𝓝 0) := by
        simpa using (hy0.pow 2).const_mul 3
      have h2 : Tendsto (fun k ↦ 3 * y k 0 * t k) atTop (𝓝 0) := by
        simpa using (hy0.const_mul 3).mul ht_tend
      simpa using (h1.add h2).add (by simpa using ht_tend.pow 2)
    have hw_tend : Tendsto w atTop (𝓝 e₀) := by
      rw [show e₀ = φ ![1, 0] by ext i; fin_cases i <;> simp [e₀, φ]]
      have hpi : Tendsto (fun k : ℕ ↦ (![1, 3 * (y k 0) ^ 2 + 3 * y k 0 * t k + (t k) ^ 2] :
          Fin 2 → ℝ)) atTop (𝓝 ![1, 0]) := tendsto_pi_nhds.2 fun i ↦ by
        fin_cases i; exacts [tendsto_const_nhds, hw1]
      simpa [w, Function.comp_def] using (φ.continuous.tendsto ![1, 0]).comp hpi
    refine ⟨w, hw_tend, fun k ↦ ?_⟩; rw [mem_cubicArcSet_iff]; have hyk := hyΩ k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show w k 0 = 1 from rfl,
      show w k 1 = 3 * (y k 0) ^ 2 + 3 * y k 0 * t k + (t k) ^ 2 from rfl, mul_one]
    exact ⟨by linarith [hyk.1, ht0 k], by rw [hyk.2]; ring⟩
  · rw [clarkeJahnFilter_def, hemp, Filter.principal_empty, bot_inf_eq]
/-- Constraints $c_0(x) = -x_0$, $c_1(x) = -x_1$, $c_2(x) = 1 - x_0 - x_1$ on $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
def biobjSimplexConstraints (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ![((-x 0 : ℝ) : EReal), ((-x 1 : ℝ) : EReal), ((1 - x 0 - x 1 : ℝ) : EReal)] j
/-- Biobjective linear map $f(x) = (x_0, x_1)$ on $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
def biobjIdentityObj (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ := ![x 0, x 1]
/-- Joint non-vacuity witness on $\mathbb{R}^2$ at $x^\star = (1/2, 1/2)$. -/
theorem biobjectiveSimplex_pareto_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := feasibleSet Set.univ biobjSimplexConstraints;
    let xStar : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 1 / 2];
    let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, -1];
    IsParetoOptimal Ω biobjIdentityObj xStar ∧ IsLocallyParetoOptimal Ω biobjIdentityObj xStar ∧
      (hypertangentCone Ω xStar).Nonempty ∧ IsVecLipschitzNearOn Ω biobjIdentityObj xStar ∧
      v ∈ clarkeTangentCone Ω xStar ∧ v ∉ hypertangentCone Ω xStar ∧
      ∃ i : Fin 2, 0 ≤ clarkeJahnDirDeriv Ω (fun x ↦ biobjIdentityObj x i) xStar v := by
  intro Ω xStar v
  have hmem_Ω : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ Ω ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1 := fun x ↦ by
    simp only [Ω, mem_feasibleSet_iff, mem_univ, true_and, Fin.forall_fin_succ,
      IsEmpty.forall_iff, and_true, biobjSimplexConstraints, Matrix.cons_val_succ,
      Matrix.cons_val_zero, EReal.coe_nonpos]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hx0 : xStar 0 = 1 / 2 := rfl; have hx1 : xStar 1 = 1 / 2 := rfl
  have hv0 : v 0 = 1 := rfl; have hv1 : v 1 = -1 := rfl
  have hxStar_Ω : xStar ∈ Ω := (hmem_Ω xStar).2 ⟨by norm_num [hx0], by norm_num [hx1],
    by norm_num [hx0, hx1]⟩
  have hPareto : IsParetoOptimal Ω biobjIdentityObj xStar := by
    refine ⟨hxStar_Ω, fun x hx ⟨hle, i, hi⟩ ↦ ?_⟩
    obtain ⟨_, _, hsum⟩ := (hmem_Ω x).1 hx
    have hle0 : x 0 ≤ 1 / 2 := by simpa [biobjIdentityObj, hx0] using hle 0
    have hle1 : x 1 ≤ 1 / 2 := by simpa [biobjIdentityObj, hx1] using hle 1
    fin_cases i <;> [change x 0 < xStar 0 at hi; change x 1 < xStar 1 at hi] <;> linarith
  have hH_ne : (hypertangentCone Ω xStar).Nonempty := by
    let d₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    have hd0_0 : d₀ 0 = 1 := rfl; have hd0_1 : d₀ 1 = 1 := rfl
    refine ⟨d₀, hxStar_Ω, 1 / 4, by norm_num, fun y hy w hw t ht0 _ ↦ ?_⟩
    obtain ⟨hy0_pos, hy1_pos, hy_sum⟩ := (hmem_Ω y).1 hy.1
    have hw0 : 0 < w 0 := by linarith [(abs_lt.1 (coord_sub_lt_of_mem_ball 0 hw)).1, hd0_0]
    have hw1 : 0 < w 1 := by linarith [(abs_lt.1 (coord_sub_lt_of_mem_ball 1 hw)).1, hd0_1]
    rw [hmem_Ω]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hLip : IsVecLipschitzNearOn Ω biobjIdentityObj xStar := fun i ↦
    ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
      fin_cases i <;> simpa [biobjIdentityObj, one_mul, Real.norm_eq_abs] using
        PiLp.norm_apply_le (y - z) _⟩
  have hv_cl : v ∈ clarkeTangentCone Ω xStar := by
    have hΩ_conv : Convex ℝ Ω := fun a ha b hb c₁ c₂ hc₁ hc₂ hsum ↦ by
      obtain ⟨ha0, ha1, has⟩ := (hmem_Ω a).1 ha; obtain ⟨hb0, hb1, hbs⟩ := (hmem_Ω b).1 hb
      rw [hmem_Ω]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    let p₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    have hp₁_Ω : p₁ ∈ Ω := (hmem_Ω p₁).2 ⟨by norm_num [p₁], by norm_num [p₁], by norm_num [p₁]⟩
    have hsub_cl : p₁ - xStar ∈ clarkeTangentCone Ω xStar := by
      rw [clarkeTangentCone_eq_variational_of_mem hxStar_Ω]
      exact VariationalAnalysis.sub_mem_clarkeTangentCone_of_convex hΩ_conv hxStar_Ω hp₁_Ω
    have hv_eq : v = (2 : ℝ) • (p₁ - xStar) := by ext i; fin_cases i <;> norm_num [v, p₁, xStar]
    exact hv_eq ▸ smul_mem_clarkeTangentCone (by norm_num) hsub_cl
  have hv_not_H : v ∉ hypertangentCone Ω xStar := fun ⟨_, ε, hε, hball⟩ ↦ by
    let w : EuclideanSpace ℝ (Fin 2) := v + (-(ε / 2)) • EuclideanSpace.single 0 (1 : ℝ)
    have hw_ball := add_smul_single_mem_ball v 0
      (by rw [abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
    have hsum := ((hmem_Ω _).1 (hball xStar ⟨hxStar_Ω, Metric.mem_ball_self hε⟩ w hw_ball (ε / 2)
      (half_pos hε) (half_lt_self hε))).2.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, hx1] at hsum
    have hw0 : w 0 = 1 - ε / 2 := by simp [w, hv0]; ring
    have hw1 : w 1 = -1 := by simp [w, hv1]
    rw [hw0, hw1] at hsum; nlinarith [half_pos hε, hsum]
  exact ⟨hPareto, hPareto.isLocallyParetoOptimal, hH_ne, hLip, hv_cl, hv_not_H,
    exists_nonneg_clarkeJahnDirDeriv_of_isLocallyParetoOptimal hLip
      hPareto.isLocallyParetoOptimal hH_ne hv_cl⟩
end Papers.arxiv_2504_02986
