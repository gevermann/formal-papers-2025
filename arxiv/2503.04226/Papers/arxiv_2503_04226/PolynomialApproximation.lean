module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Dinh, Miguel A. Goberna, Michel
   Volle, "Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness
   Criteria", arXiv:2503.04226 (v1), https://arxiv.org/abs/2503.04226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2503_04226.ConcaveFarkas
public import Papers.arxiv_2503_04226.StrongDuality
public import Papers.arxiv_2503_04226.LinearInfiniteSystems

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.Compact

/-!
# Functional Approximation by Polynomials and Intended-Domain Non-Vacuity

This module formalizes Section 6.2 of Nguyen Dinh, Miguel A. Goberna, and Michel Volle, *Primal and
Dual Characterizations for Farkas type Lemmas in Terms of Closedness Criteria*
(`arXiv:2503.04226v1`), together with intended-domain joint non-vacuity witnesses across the
infinite-dimensional locally convex setting and concrete quadratic polynomial approximation, stated
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

Given a continuous target function $g \in \mathcal{C}([0, 1], \mathbb{R})$ and degree bound $n$, we
study upper polynomial approximations $p(x, t) = \sum_{i=1}^n x_i t^{i-1} \ge g(t)$ on $[0, 1]$
under the uniform error $\max_{t \in [0, 1]} (p(x, t) - g(t))$ and $L_1$ proxy objective
$\sum_{i=1}^n x_i / i$, scalarize $(\mathrm{P})$ via $\varepsilon$-constraints into the linear
semi-infinite program $(\mathrm{P}_\varepsilon)$, identify $\mathrm{WeakDual}\,\mathbb{R}\,
(\mathrm{Fin}\,n \to \mathbb{R}) \cong \mathbb{R}^n$, express the dual constraint image $\Lambda$
and second moment cone $N$ explicitly in $\mathbb{R}^n \times \mathbb{R}$, prove the consistency
equivalences for $(\mathrm{P}_\varepsilon)$, and establish both the primal and dual
closedness-regarding Farkas characterizations for $(\mathrm{P}_\varepsilon)$.

## Main declarations

- `Papers.arxiv_2503_04226.polyEval`, `Papers.arxiv_2503_04226.polyL1Obj`,
  `Papers.arxiv_2503_04226.polyUniformObj`, `Papers.arxiv_2503_04226.exists_polyUniformObj_eq`,
  `Papers.arxiv_2503_04226.polyUpperApproxSet`, `Papers.arxiv_2503_04226.polyBiobjective`,
  `Papers.arxiv_2503_04226.polyEpsFeasibleSet`,
  `Papers.arxiv_2503_04226.mem_polyEpsFeasibleSet_iff_upperApprox_and_uniformObj_le`,
  `Papers.arxiv_2503_04226.polyEpsOptVal`: polynomial evaluation, $L_1$ and attained uniform
  objectives, biobjective upper-approximation problem $(\mathrm{P})$, and $\varepsilon$-constraint
  scalarization $(\mathrm{P}_\varepsilon)$.
- `Papers.arxiv_2503_04226.finWeakDualEquiv`, `Papers.arxiv_2503_04226.polyMomentFunctional`,
  `Papers.arxiv_2503_04226.polyDualSetLambda`,
  `Papers.arxiv_2503_04226.image_polyDualSetLambda_eq_dualSetLambda`,
  `Papers.arxiv_2503_04226.polySecondMomentCone`,
  `Papers.arxiv_2503_04226.polyDualSetLambda_add_ray_eq_polySecondMomentCone_add_ray`,
  `Papers.arxiv_2503_04226.polyApprox_consistent_tfae`: topological linear identification
  $(\mathbb{R}^n)' \cong \mathbb{R}^n$, moment functionals $a'_t = (1, t, \dots, t^{n-1})$,
  explicit $\Lambda$ and second moment cone $N$, vertical-ray identity, and consistency TFAE for
  $(\mathrm{P}_\varepsilon)$.
- `Papers.arxiv_2503_04226.PolyFarkasPrimal`, `Papers.arxiv_2503_04226.PolyFarkasDual`,
  `Papers.arxiv_2503_04226.polyFarkasDual_iff_forall_le`,
  `Papers.arxiv_2503_04226.polyFarkasDual_imp_polyFarkasPrimal`,
  `Papers.arxiv_2503_04226.polyFarkas_imp_iff_primalClosedness`,
  `Papers.arxiv_2503_04226.polyFarkas_iff_primalClosedness`,
  `Papers.arxiv_2503_04226.polyFarkas_imp_iff_dualClosedness`,
  `Papers.arxiv_2503_04226.polyFarkas_iff_dualClosedness`: primal and dual Farkas statements for
  $(\mathrm{P}_\varepsilon)$ and their primal and dual closedness characterizations.
- `Papers.arxiv_2503_04226.exists_infiniteDim_joint_farkas_witness`,
  `Papers.arxiv_2503_04226.exists_polyApprox_quadratic_witness`: intended-domain joint
  non-vacuity witnesses on $\mathbb{N} \to \mathbb{R}$ and on quadratic approximation ($n = 3$,
  $g(t) = t^2$, $\varepsilon = 1/2$, $\alpha = 1/3$ via Simpson's quadrature rule).

## Source correspondence

Anchored to `DGV_25_3_3.tex` (`arXiv:2503.04226v1`, Section 6.2,
lines 2712–2815):

- Biobjective problem $(\mathrm{P})$ and scalarized problem $(\mathrm{P}_\varepsilon)$
  (lines 2714–2746): `polyEval`, `polyL1Obj`, `polyUniformObj`, `exists_polyUniformObj_eq`,
  `polyUpperApproxSet`, `polyBiobjective`, `polyEpsFeasibleSet`,
  `mem_polyEpsFeasibleSet_iff_upperApprox_and_uniformObj_le`, `polyEpsOptVal`, `finWeakDualEquiv`,
  `polyMomentFunctional`.
- Explicit dual set $\Lambda$, second moment cone $N$, and consistency of $(\mathrm{P}_\varepsilon)$
  (lines 2746–2765): `polyDualSetLambda`, `polyDualSetLambda_eq_iUnion`,
  `image_polyDualSetLambda_eq_dualSetLambda`, `polySecondMomentCone`,
  `image_polySecondMomentCone_eq_secondMomentCone`,
  `polyDualSetLambda_add_ray_eq_polySecondMomentCone_add_ray`,
  `polyApprox_consistent_iff_notMem_closure_lambda_add_ray`,
  `polyApprox_consistent_iff_notMem_closure_secondMomentCone`, `polyApprox_consistent_tfae`.
- Farkas characterizations for $(\mathrm{P}_\varepsilon)$ (`\label{eq62nww}`,
  lines 2766–2814): `PolyFarkasPrimal`, `PolyFarkasDual`, `polyFarkasDual_iff_forall_le`,
  `polyFarkasDual_imp_polyFarkasPrimal`, `polyFarkas_imp_iff_primalClosedness`,
  `polyFarkas_iff_primalClosedness`, `polyFarkas_imp_iff_primalClosedness_of_pos`,
  `polyFarkas_imp_iff_dualClosedness`, `polyFarkas_iff_dualClosedness`,
  `polyFarkas_imp_iff_dualClosedness_iUnion`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Polynomial evaluation, biobjective problem $(\mathrm{P})$, and $(\mathrm{P}_\varepsilon)$ -/

section PolynomialSetup

/-- Evaluation $p(x, t) := \sum_{i=0}^{n-1} x_i t^i = \sum_{i=1}^n x_i t^{i-1}$ of the polynomial of
degree less than $n$ with coefficient vector $x \in \mathrm{Fin}\,n \to \mathbb{R}$ at
$t \in \mathbb{R}$. -/
def polyEval {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, x i * t ^ (i : ℕ)

/-- Definitional unfolding of `polyEval`. -/
theorem polyEval_def {n : ℕ} :
    polyEval (n := n) = fun x t ↦ ∑ i : Fin n, x i * t ^ (i : ℕ) := by rfl

@[simp, grind =]
theorem polyEval_apply {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    polyEval x t = ∑ i : Fin n, x i * t ^ (i : ℕ) := by rfl

/-- Continuity of `t ↦ polyEval x t` on $\mathbb{R}$. -/
theorem continuous_polyEval {n : ℕ} (x : Fin n → ℝ) : Continuous (polyEval x) := by
  rw [polyEval_def]
  fun_prop

/-- The $L_1$-norm proxy linear objective $f(x) := \sum_{i=0}^{n-1} \frac{x_i}{i + 1} =
\sum_{i=1}^n \frac{x_i}{i}$ on $\mathrm{Fin}\,n \to \mathbb{R}$ (equal to
$\int_0^1 p(x, t)\,dt$). -/
noncomputable def polyL1Obj {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i / ((i : ℝ) + 1)

/-- Definitional unfolding of `polyL1Obj`. -/
theorem polyL1Obj_def {n : ℕ} :
    polyL1Obj (n := n) = fun x ↦ ∑ i : Fin n, x i / ((i : ℝ) + 1) := by rfl

@[simp, grind =]
theorem polyL1Obj_apply {n : ℕ} (x : Fin n → ℝ) :
    polyL1Obj x = ∑ i : Fin n, x i / ((i : ℝ) + 1) := by rfl

private lemma unitInterval_zero_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

private lemma polyError_bddAbove {n : ℕ} (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Fin n → ℝ) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ) - g t) := by
  have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ) - g t) :=
    ((continuous_polyEval x).comp continuous_subtype_val).sub g.continuous
  rw [← Set.image_univ]
  exact isCompact_univ.bddAbove_image hcont.continuousOn

private lemma polyError_range_nonempty {n : ℕ} (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Fin n → ℝ) :
    (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ) - g t).Nonempty :=
  ⟨polyEval x 0 - g ⟨0, unitInterval_zero_mem⟩, ⟨⟨0, unitInterval_zero_mem⟩, rfl⟩⟩

/-- The uniform approximation error objective $\max_{t \in [0, 1]} (p(x, t) - g(t))$ for
$g \in \mathcal{C}([0, 1], \mathbb{R})$ and $x \in \mathrm{Fin}\,n \to \mathbb{R}$. -/
noncomputable def polyUniformObj {n : ℕ} (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ) - g t)

/-- Definitional unfolding of `polyUniformObj`. -/
theorem polyUniformObj_def {n : ℕ} (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Fin n → ℝ) :
    polyUniformObj g x =
      sSup (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ) - g t) := by rfl

/-- Pointwise bound $p(x, t) - g(t) \le \mathrm{polyUniformObj}\,g\,x$ for every $t \in [0, 1]$. -/
theorem le_polyUniformObj {n : ℕ} (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Fin n → ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    polyEval x (t : ℝ) - g t ≤ polyUniformObj g x := by
  rw [polyUniformObj_def]
  exact le_csSup (polyError_bddAbove g x) ⟨t, rfl⟩

/-- Upper-bound characterization of `polyUniformObj` on the compact interval $[0, 1]$. -/
@[simp, grind =]
theorem polyUniformObj_le_iff {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {x : Fin n → ℝ} {c : ℝ} :
    polyUniformObj g x ≤ c ↔ ∀ t : Set.Icc (0 : ℝ) 1, polyEval x (t : ℝ) - g t ≤ c := by
  rw [polyUniformObj_def, csSup_le_iff (polyError_bddAbove g x) (polyError_range_nonempty g x)]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Attainment of the uniform objective `polyUniformObj g x` at a maximizer $t_0 \in [0, 1]$,
confirming that `sSup` coincides with $\max_{t \in [0, 1]} (p(x, t) - g(t))$. -/
theorem exists_polyUniformObj_eq {n : ℕ} (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Fin n → ℝ) :
    ∃ t₀ : Set.Icc (0 : ℝ) 1,
      polyEval x (t₀ : ℝ) - g t₀ = polyUniformObj g x ∧
      ∀ t : Set.Icc (0 : ℝ) 1, polyEval x (t : ℝ) - g t ≤ polyEval x (t₀ : ℝ) - g t₀ := by
  have hcont : ContinuousOn (fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ) - g t) Set.univ :=
    (((continuous_polyEval x).comp continuous_subtype_val).sub g.continuous).continuousOn
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn ⟨⟨0, unitInterval_zero_mem⟩, trivial⟩ hcont
  have hall : ∀ t : Set.Icc (0 : ℝ) 1, polyEval x (t : ℝ) - g t ≤ polyEval x (t₀ : ℝ) - g t₀ :=
    fun t ↦ ht₀ trivial
  exact ⟨t₀, le_antisymm (le_polyUniformObj g x t₀) (polyUniformObj_le_iff.mpr hall), hall⟩

/-- Feasible set $\{x \in \mathbb{R}^n \mid \forall t \in [0, 1],\; g(t) \le p(x, t)\}$ of
polynomials of degree less than $n$ approximating $g$ from above on $[0, 1]$. -/
def polyUpperApproxSet (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ)}

/-- Definitional unfolding of `polyUpperApproxSet`. -/
theorem polyUpperApproxSet_def (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    polyUpperApproxSet n g =
      {x : Fin n → ℝ | ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ)} := by rfl

@[simp, grind =]
theorem mem_polyUpperApproxSet_iff {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {x : Fin n → ℝ} :
    x ∈ polyUpperApproxSet n g ↔ ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) := by rfl

/-- Biobjective vector $(\max_{t \in [0, 1]} (p(x, t) - g(t)),\, \sum_{i=1}^n x_i / i)$ of the
upper polynomial approximation problem $(\mathrm{P})$. -/
noncomputable def polyBiobjective {n : ℕ} (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Fin n → ℝ) :
    ℝ × ℝ :=
  (polyUniformObj g x, polyL1Obj x)

/-- Definitional unfolding of `polyBiobjective`. -/
theorem polyBiobjective_def {n : ℕ} (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    polyBiobjective (n := n) g = fun x ↦ (polyUniformObj g x, polyL1Obj x) := by rfl

@[simp, grind =]
theorem polyBiobjective_apply {n : ℕ} (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Fin n → ℝ) :
    polyBiobjective g x = (polyUniformObj g x, polyL1Obj x) := by rfl

/-- Feasible set $\{x \in \mathbb{R}^n \mid \forall t \in [0, 1],\; g(t) \le p(x, t) \le
g(t) + \varepsilon\}$ of the $\varepsilon$-constraint linear semi-infinite scalarization
$(\mathrm{P}_\varepsilon)$. -/
def polyEpsFeasibleSet (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + ε}

/-- Definitional unfolding of `polyEpsFeasibleSet`. -/
theorem polyEpsFeasibleSet_def (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ) :
    polyEpsFeasibleSet n g ε =
      {x : Fin n → ℝ |
        ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + ε} := by
  rfl

@[simp, grind =]
theorem mem_polyEpsFeasibleSet_iff {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε : ℝ}
    {x : Fin n → ℝ} :
    x ∈ polyEpsFeasibleSet n g ε ↔
      ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + ε := by rfl

/-- Exact $\varepsilon$-constraint scalarization link between $(\mathrm{P}_\varepsilon)$ and
$(\mathrm{P})$: a coefficient vector $x \in \mathbb{R}^n$ is feasible for $(\mathrm{P}_\varepsilon)$
if and only if $x$ is feasible for $(\mathrm{P})$ and its uniform approximation error satisfies
$\mathrm{polyUniformObj}\,g\,x \le \varepsilon$. -/
theorem mem_polyEpsFeasibleSet_iff_upperApprox_and_uniformObj_le
    {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε : ℝ} {x : Fin n → ℝ} :
    x ∈ polyEpsFeasibleSet n g ε ↔
      x ∈ polyUpperApproxSet n g ∧ polyUniformObj g x ≤ ε := by
  rw [mem_polyEpsFeasibleSet_iff, mem_polyUpperApproxSet_iff, polyUniformObj_le_iff]
  exact ⟨fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ by linarith [(h t).2]⟩,
    fun ⟨h₁, h₂⟩ t ↦ ⟨h₁ t, by linarith [h₂ t]⟩⟩

/-- Optimal value $\inf (\mathrm{P}_\varepsilon) = \inf \{ \sum_{i=1}^n x_i / i \mid x \in
\mathrm{polyEpsFeasibleSet}\,n\,g\,\varepsilon \}$ of the scalarized semi-infinite problem
$(\mathrm{P}_\varepsilon)$. -/
noncomputable def polyEpsOptVal (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ) : EReal :=
  ⨅ x ∈ polyEpsFeasibleSet n g ε, ((polyL1Obj x : ℝ) : EReal)

/-- Definitional unfolding of `polyEpsOptVal`. -/
theorem polyEpsOptVal_def (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ) :
    polyEpsOptVal n g ε = ⨅ x ∈ polyEpsFeasibleSet n g ε, ((polyL1Obj x : ℝ) : EReal) := by rfl

/-- Any unique optimal solution of $(\mathrm{P}_\varepsilon)$ is Pareto-efficient for the
biobjective problem $(\mathrm{P})$: no $y \in \mathrm{polyUpperApproxSet}\,n\,g$ can improve one
component of `polyBiobjective g` over `xBar` without worsening the other. -/
theorem paretoEfficient_of_unique_polyEpsOptimal
    {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε : ℝ} {xBar : Fin n → ℝ}
    (hxBar : xBar ∈ polyEpsFeasibleSet n g ε)
    (huniq : ∀ y ∈ polyEpsFeasibleSet n g ε, polyL1Obj y ≤ polyL1Obj xBar → y = xBar) :
    xBar ∈ polyUpperApproxSet n g ∧
      ∀ y ∈ polyUpperApproxSet n g,
        polyUniformObj g y ≤ polyUniformObj g xBar →
        polyL1Obj y ≤ polyL1Obj xBar →
        polyBiobjective g y = polyBiobjective g xBar := by
  obtain ⟨hxU, hxEps⟩ := mem_polyEpsFeasibleSet_iff_upperApprox_and_uniformObj_le.mp hxBar
  refine ⟨hxU, fun y hyU hyUnif hyL1 ↦ ?_⟩
  have hyFeas : y ∈ polyEpsFeasibleSet n g ε :=
    mem_polyEpsFeasibleSet_iff_upperApprox_and_uniformObj_le.mpr ⟨hyU, hyUnif.trans hxEps⟩
  rw [huniq y hyFeas hyL1]

end PolynomialSetup

/-! ### Identification $(\mathbb{R}^n)' \cong \mathbb{R}^n$ and moment functionals -/

section DualIdentification

private lemma fin_sum_pi_single {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n, x i • (Pi.single i (1 : ℝ) : Fin n → ℝ) = x := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij.symm, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Canonical topological linear isomorphism $(\mathrm{Fin}\,n \to \mathbb{R}) \simeq_L
\mathrm{WeakDual}\,\mathbb{R}\,(\mathrm{Fin}\,n \to \mathbb{R})$ identifying $\mathbb{R}^n$ with
its weak$^\star$ dual via the standard coordinate pairing $\langle u, x\rangle =
\sum_{i=0}^{n-1} u_i x_i$. -/
noncomputable def finWeakDualEquiv (n : ℕ) :
    (Fin n → ℝ) ≃L[ℝ] WeakDual ℝ (Fin n → ℝ) :=
  ContinuousLinearEquiv.mk
    (LinearEquiv.mk
      (LinearMap.mk
        (AddHom.mk
          (fun u ↦ StrongDual.toWeakDual
            (∑ i : Fin n, u i •
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i :
                StrongDual ℝ (Fin n → ℝ))))
          (fun u v ↦ by
            apply WeakDual.toStrongDual.injective
            ext x
            simp [Finset.sum_add_distrib, add_smul]))
        (fun c u ↦ by
          apply WeakDual.toStrongDual.injective
          ext x
          simp [Finset.smul_sum, mul_smul]))
      (fun w' i ↦ w' (Pi.single i 1))
      (fun u ↦ by
        ext j
        change (∑ i : Fin n, u i •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i :
            StrongDual ℝ (Fin n → ℝ))) (Pi.single j 1) = u j
        rw [FunLike.coe_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          change u i * (Pi.single j (1 : ℝ) : Fin n → ℝ) i = 0
          rw [Pi.single_eq_of_ne hij, mul_zero]
        · intro hj
          exact absurd (Finset.mem_univ j) hj)
      (fun w' ↦ by
        apply WeakDual.toStrongDual.injective
        ext x
        change (∑ i : Fin n, w' (Pi.single i 1) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i :
            StrongDual ℝ (Fin n → ℝ))) x = w' x
        rw [FunLike.coe_sum, Finset.sum_apply]
        conv_rhs => rw [← fin_sum_pi_single x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change w' (Pi.single i 1) * x i = w' (x i • Pi.single i 1)
        rw [map_smul, smul_eq_mul, mul_comm]))
    (WeakDual.continuous_of_continuous_eval fun x ↦ by
      have heq : (fun u : Fin n → ℝ ↦
          (∑ i : Fin n, u i •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i :
              StrongDual ℝ (Fin n → ℝ))) x) =
          fun u : Fin n → ℝ ↦ ∑ i : Fin n, u i * x i := by
        ext u
        rw [FunLike.coe_sum, Finset.sum_apply]
        rfl
      change Continuous (fun u : Fin n → ℝ ↦
        (∑ i : Fin n, u i •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i :
            StrongDual ℝ (Fin n → ℝ))) x)
      rw [heq]
      fun_prop)
    (continuous_pi fun i ↦ WeakDual.eval_continuous (Pi.single i 1))

/-- Definitional representation of `finWeakDualEquiv`. -/
theorem finWeakDualEquiv_def (n : ℕ) (u : Fin n → ℝ) :
    finWeakDualEquiv n u =
      StrongDual.toWeakDual
        (∑ i : Fin n, u i •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i :
            StrongDual ℝ (Fin n → ℝ))) := by rfl

@[simp, grind =]
theorem finWeakDualEquiv_apply (n : ℕ) (u x : Fin n → ℝ) :
    finWeakDualEquiv n u x = ∑ i : Fin n, u i * x i := by
  change (∑ i : Fin n, u i •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i :
      StrongDual ℝ (Fin n → ℝ))) x = _
  rw [FunLike.coe_sum, Finset.sum_apply]
  rfl

@[simp, grind =]
theorem finWeakDualEquiv_symm_apply (n : ℕ) (w' : WeakDual ℝ (Fin n → ℝ)) (i : Fin n) :
    (finWeakDualEquiv n).symm w' i = w' (Pi.single i 1) := by rfl

/-- The moment functional $a'_t = (1, t, \dots, t^{n-1}) \in \mathrm{WeakDual}\,\mathbb{R}\,
(\mathrm{Fin}\,n \to \mathbb{R})$ associated with $t \in [0, 1]$. -/
noncomputable def polyMomentFunctional (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    WeakDual ℝ (Fin n → ℝ) :=
  finWeakDualEquiv n (fun i : Fin n ↦ (t : ℝ) ^ (i : ℕ))

/-- Definitional unfolding of `polyMomentFunctional`. -/
theorem polyMomentFunctional_def (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    polyMomentFunctional n t = finWeakDualEquiv n (fun i : Fin n ↦ (t : ℝ) ^ (i : ℕ)) := by rfl

@[simp, grind =]
theorem polyMomentFunctional_apply (n : ℕ) (t : Set.Icc (0 : ℝ) 1) (x : Fin n → ℝ) :
    polyMomentFunctional n t x = polyEval x (t : ℝ) := by
  rw [polyMomentFunctional_def, finWeakDualEquiv_apply, polyEval_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

@[simp]
theorem finWeakDualEquiv_symm_polyMomentFunctional (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    (finWeakDualEquiv n).symm (polyMomentFunctional n t) = fun i : Fin n ↦ (t : ℝ) ^ (i : ℕ) :=
  (finWeakDualEquiv n).symm_apply_apply _

/-- Identification of `polyEpsOptVal` with the general `primalOptVal` for
`LocallyConvex.evalFamilyCLM (polyMomentFunctional n)`, $C = \mathbb{R}^n$, and
$D = \prod_{t \in [0, 1]} [g(t), g(t) + \varepsilon]$. -/
theorem polyEpsOptVal_eq_primalOptVal (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ) :
    polyEpsOptVal n g ε =
      primalOptVal (LocallyConvex.evalFamilyCLM (polyMomentFunctional n)) Set.univ
        (Set.pi Set.univ fun t : Set.Icc (0 : ℝ) 1 ↦ Set.Icc (g t) (g t + ε))
        (fun x ↦ ((polyL1Obj x : ℝ) : EReal)) := by
  rw [polyEpsOptVal_def, primalOptVal_def, Set.univ_inter, preimage_evalFamilyCLM_pi_Icc]
  have hset : {x : Fin n → ℝ | ∀ t : Set.Icc (0 : ℝ) 1,
      g t ≤ polyMomentFunctional n t x ∧ polyMomentFunctional n t x ≤ g t + ε} =
      polyEpsFeasibleSet n g ε := by
    ext x
    simp [polyEpsFeasibleSet_def]
  rw [hset]

end DualIdentification

/-! ### Explicit sets $\Lambda$ and $N$ and consistency of $(\mathrm{P}_\varepsilon)$ -/

section LambdaMomentConeAndConsistency

/-- Explicit dual constraint set
$\Lambda = \{(\sum_{t \in [0, 1]} \lambda_t (1, t, \dots, t^{n-1}),\,
\sum_{t \in [0, 1]} (\lambda_t g(t) + \varepsilon \lambda_t^+)) \mid
\lambda \in \mathbb{R}^{([0, 1])}\} \subseteq \mathbb{R}^n \times \mathbb{R}$ for
$(\mathrm{P}_\varepsilon)$. -/
def polyDualSetLambda (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | ∃ lam : Set.Icc (0 : ℝ) 1 →₀ ℝ,
    p = (fun i : Fin n ↦ ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ),
      ∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0))}

/-- Definitional unfolding of `polyDualSetLambda`. -/
theorem polyDualSetLambda_def (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ) :
    polyDualSetLambda n g ε =
      {p | ∃ lam : Set.Icc (0 : ℝ) 1 →₀ ℝ,
        p = (fun i : Fin n ↦ ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ),
          ∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0))} := by rfl

@[simp, grind =]
theorem mem_polyDualSetLambda_iff {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε : ℝ}
    {p : (Fin n → ℝ) × ℝ} :
    p ∈ polyDualSetLambda n g ε ↔
      ∃ lam : Set.Icc (0 : ℝ) 1 →₀ ℝ,
        p = (fun i : Fin n ↦ ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ),
          ∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0)) := by rfl

/-- Indexed-union representation of `polyDualSetLambda` over finitely supported multipliers
$\lambda \in \mathbb{R}^{([0, 1])}$. -/
theorem polyDualSetLambda_eq_iUnion (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ) :
    polyDualSetLambda n g ε =
      ⋃ lam : Set.Icc (0 : ℝ) 1 →₀ ℝ,
        {((fun i : Fin n ↦ ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ)),
          ∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0))} := by
  ext p
  simp [polyDualSetLambda_def, eq_comm]

private lemma finWeakDualEquiv_sum_moment (n : ℕ) (lam : Set.Icc (0 : ℝ) 1 →₀ ℝ) :
    finWeakDualEquiv n (fun i : Fin n ↦ ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ)) =
      ∑ t ∈ lam.support, lam t • polyMomentFunctional n t := by
  have hvec : (fun i : Fin n ↦ ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ)) =
      ∑ t ∈ lam.support, lam t • (fun i : Fin n ↦ (t : ℝ) ^ (i : ℕ)) := by
    ext i
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hvec, map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, polyMomentFunctional_def]

private lemma polySupport_term_eq (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ)
    (t : Set.Icc (0 : ℝ) 1) (c : ℝ) :
    max c 0 * (g t + ε) - max (-c) 0 * g t = c * g t + ε * max c 0 := by
  rw [LocallyConvex.posPart_mul_sub_negPart_mul]
  ring

/-- Under `(finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)`, for $0 \le \varepsilon$
the explicit set `polyDualSetLambda n g ε` corresponds bijectively to `dualSetLambda` for the
moment-functional operator and product interval box $\prod_{t \in [0, 1]} [g(t), g(t) +
\varepsilon]$. -/
theorem image_polyDualSetLambda_eq_dualSetLambda
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    ((finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) ''
        polyDualSetLambda n g ε =
      dualSetLambda (LocallyConvex.evalFamilyCLM (polyMomentFunctional n))
        (Set.pi Set.univ fun t : Set.Icc (0 : ℝ) 1 ↦ Set.Icc (g t) (g t + ε)) := by
  have hαβ : ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ g t + ε := fun _ ↦ by linarith
  rw [dualSetLambda_evalFamilyCLM_pi_Icc (polyMomentFunctional n) hαβ]
  ext q
  simp only [Set.mem_image, mem_polyDualSetLambda_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨lam, rfl⟩, rfl⟩
    refine ⟨lam, ?_⟩
    simp only [ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply]
    exact Prod.ext (finWeakDualEquiv_sum_moment n lam)
      (Finset.sum_congr rfl fun t _ ↦ (polySupport_term_eq g ε t (lam t)).symm)
  · rintro ⟨lam, rfl⟩
    refine ⟨(fun i : Fin n ↦ ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ),
      ∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0)), ⟨lam, rfl⟩, ?_⟩
    simp only [ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply]
    exact Prod.ext (finWeakDualEquiv_sum_moment n lam)
      (Finset.sum_congr rfl fun t _ ↦ (polySupport_term_eq g ε t (lam t)).symm)

/-- Explicit second moment cone
$N = \mathrm{cone}(\{((1, t, \dots, t^{n-1}), g(t) + \varepsilon) : t \in [0, 1]\} \cup
\{(-(1, t, \dots, t^{n-1}), -g(t)) : t \in [0, 1]\}) \subseteq \mathbb{R}^n \times \mathbb{R}$ of
the linear semi-infinite constraint system of $(\mathrm{P}_\varepsilon)$. -/
noncomputable def polySecondMomentCone (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  (PointedCone.hull ℝ
    ((Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ (fun i : Fin n ↦ (t : ℝ) ^ (i : ℕ), g t + ε)) ∪
      (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
        (fun i : Fin n ↦ -((t : ℝ) ^ (i : ℕ)), -g t))) :
    Set ((Fin n → ℝ) × ℝ))

/-- Definitional unfolding of `polySecondMomentCone`. -/
theorem polySecondMomentCone_def (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ) :
    polySecondMomentCone n g ε =
      (PointedCone.hull ℝ
        ((Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ (fun i : Fin n ↦ (t : ℝ) ^ (i : ℕ), g t + ε)) ∪
          (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
            (fun i : Fin n ↦ -((t : ℝ) ^ (i : ℕ)), -g t))) :
        Set ((Fin n → ℝ) × ℝ)) := by rfl

/-- Closure of `polySecondMomentCone n g ε` under nonnegative real scalar multiplication. -/
theorem smul_mem_polySecondMomentCone {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε c : ℝ}
    {p : (Fin n → ℝ) × ℝ} (hc : 0 ≤ c) (hp : p ∈ polySecondMomentCone n g ε) :
    c • p ∈ polySecondMomentCone n g ε := by
  rw [polySecondMomentCone_def] at hp ⊢
  exact Submodule.smul_mem _ (⟨c, hc⟩ : NNReal) hp

private lemma pointedCone_hull_subset_of_linear
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂] [Module ℝ M₂]
    (L : M₁ →ₗ[ℝ] M₂) {G₁ : Set M₁} {K₂ : PointedCone ℝ M₂}
    (hG : ∀ x ∈ G₁, L x ∈ K₂) :
    ∀ x ∈ PointedCone.hull ℝ G₁, L x ∈ K₂ := by
  let P : PointedCone ℝ M₁ :=
    PointedCone.ofConeComb {x : M₁ | L x ∈ K₂}
      ⟨0, by change L 0 ∈ K₂; rw [map_zero]; exact zero_mem K₂⟩
      (fun x hx y hy a ha b hb ↦ by
        change L (a • x + b • y) ∈ K₂
        rw [map_add, map_smul, map_smul]
        exact add_mem (Submodule.smul_mem K₂ ⟨a, ha⟩ hx) (Submodule.smul_mem K₂ ⟨b, hb⟩ hy))
  exact fun x hx ↦ (Submodule.span_le.mpr hG : PointedCone.hull ℝ G₁ ≤ P) hx

/-- Under `(finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)`, `polySecondMomentCone`
corresponds bijectively to `secondMomentCone (polyMomentFunctional n) g (fun t ↦ g t + ε)`. -/
theorem image_polySecondMomentCone_eq_secondMomentCone
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε : ℝ) :
    ((finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) ''
        polySecondMomentCone n g ε =
      secondMomentCone (polyMomentFunctional n) g (fun t ↦ g t + ε) := by
  let e := (finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  rw [polySecondMomentCone_def, secondMomentCone_def]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    change e.toLinearMap p ∈ PointedCone.hull ℝ _
    refine pointedCone_hull_subset_of_linear e.toLinearMap ?_ p hp
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine PointedCone.subset_hull (Or.inl ⟨t, ?_⟩)
      change (polyMomentFunctional n t, g t + ε) = e ((fun i : Fin n ↦ (t : ℝ) ^ (i : ℕ)), g t + ε)
      simp [e, polyMomentFunctional_def]
    · refine PointedCone.subset_hull (Or.inr ⟨t, ?_⟩)
      have hneg : -polyMomentFunctional n t =
          finWeakDualEquiv n (fun i : Fin n ↦ -((t : ℝ) ^ (i : ℕ))) := by
        change -polyMomentFunctional n t =
          finWeakDualEquiv n (-(fun i : Fin n ↦ (t : ℝ) ^ (i : ℕ)))
        rw [map_neg, polyMomentFunctional_def]
      change (-polyMomentFunctional n t, -g t) =
        e ((fun i : Fin n ↦ -((t : ℝ) ^ (i : ℕ))), -g t)
      simp [e, ← hneg]
  · intro q hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    change e.symm.toLinearMap q ∈ PointedCone.hull ℝ _
    refine pointedCone_hull_subset_of_linear e.symm.toLinearMap ?_ q hq
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine PointedCone.subset_hull (Or.inl ⟨t, ?_⟩)
      change (fun i : Fin n ↦ (t : ℝ) ^ (i : ℕ), g t + ε) =
        e.symm (polyMomentFunctional n t, g t + ε)
      simp [e]
    · refine PointedCone.subset_hull (Or.inr ⟨t, ?_⟩)
      have hneg : (fun i : Fin n ↦ -((t : ℝ) ^ (i : ℕ))) =
          (finWeakDualEquiv n).symm (-polyMomentFunctional n t) := by
        rw [map_neg, finWeakDualEquiv_symm_polyMomentFunctional]
        rfl
      change (fun i : Fin n ↦ -((t : ℝ) ^ (i : ℕ)), -g t) =
        e.symm (-polyMomentFunctional n t, -g t)
      simp [e, ← hneg]

private lemma image_prodCongr_add {n : ℕ} (U V : Set ((Fin n → ℝ) × ℝ)) :
    ((finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) '' (U + V) =
      (((finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) '' U) +
        (((finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) '' V) := by
  let e := (finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  ext q
  simp only [Set.mem_image, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, (map_add e u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, map_add e u v⟩

private lemma image_prodCongr_zero_prod_Ici (n : ℕ) :
    ((finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) ''
        (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ)) =
      ({(0 : WeakDual ℝ (Fin n → ℝ))} : Set (WeakDual ℝ (Fin n → ℝ))) ×ˢ Set.Ici (0 : ℝ) := by
  ext ⟨w', r⟩
  simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ici]
  constructor
  · rintro ⟨⟨u, s⟩, ⟨rfl, hs⟩, heq⟩
    have hw' : w' = 0 := by simpa using (congr_arg Prod.fst heq).symm
    have hsr : r = s := (congr_arg Prod.snd heq).symm
    exact ⟨hw', hsr ▸ hs⟩
  · rintro ⟨rfl, hr⟩
    exact ⟨(0, r), ⟨rfl, hr⟩, by ext <;> simp⟩

/-- Minkowski vertical-ray identity $\Lambda + \{0_n\} \times \mathbb{R}_+ = N + \{0_n\} \times
\mathbb{R}_+$ in $\mathbb{R}^n \times \mathbb{R}$ for $0 \le \varepsilon$. -/
theorem polyDualSetLambda_add_ray_eq_polySecondMomentCone_add_ray
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    polyDualSetLambda n g ε + (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ)) =
      polySecondMomentCone n g ε + (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ)) := by
  let e := (finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hαβ : ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ g t + ε := fun _ ↦ by linarith
  apply Set.image_injective.mpr e.injective
  rw [image_prodCongr_add, image_prodCongr_add,
    image_polyDualSetLambda_eq_dualSetLambda n g hε,
    image_polySecondMomentCone_eq_secondMomentCone n g ε,
    image_prodCongr_zero_prod_Ici]
  exact dualSetLambda_add_ray_eq_secondMomentCone_add_ray (polyMomentFunctional n) hαβ

private lemma zero_neg_one_mem_closure_cone_add_ray_iff {n : ℕ}
    {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε : ℝ} :
    ((0 : Fin n → ℝ), (-1 : ℝ)) ∈
        closure (polySecondMomentCone n g ε +
          (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ))) ↔
      ((0 : Fin n → ℝ), (-1 : ℝ)) ∈ closure (polySecondMomentCone n g ε) := by
  refine ⟨fun hcl ↦ ?_, fun hcl ↦ ?_⟩
  · rw [Metric.mem_closure_iff] at hcl ⊢
    intro δ hδ
    let δ' : ℝ := min (δ / 2) (1 / 2)
    obtain ⟨p, hp, hp_dist⟩ := hcl δ' (lt_min (half_pos hδ) (by norm_num))
    rcases hp with ⟨⟨u, r⟩, hur, ⟨v, η⟩, ⟨rfl : v = 0, hη : 0 ≤ η⟩, rfl⟩
    change dist ((0 : Fin n → ℝ), (-1 : ℝ)) (u + 0, r + η) < δ' at hp_dist
    rw [add_zero, Prod.dist_eq] at hp_dist
    have hu_lt : ‖u‖ < δ / 2 := by
      have h1 : dist (0 : Fin n → ℝ) u < δ' := lt_of_le_of_lt (le_max_left _ _) hp_dist
      rw [dist_zero_left] at h1
      exact h1.trans_le (min_le_left _ _)
    have hr_dist : |-1 - (r + η)| < 1 / 2 := by
      have h2 : dist (-1 : ℝ) (r + η) < δ' := lt_of_le_of_lt (le_max_right _ _) hp_dist
      rw [Real.dist_eq] at h2
      exact h2.trans_le (min_le_right _ _)
    have hnegr_gt : 1 / 2 < -r := by linarith [(abs_lt.mp hr_dist).1]
    have hnegr_pos : 0 < -r := by linarith
    let c : ℝ := (-r)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hnegr_pos
    have hc_lt_two : c < 2 := by
      dsimp only [c]
      rw [inv_lt_comm₀ hnegr_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hcr : c * r = -1 := by
      dsimp only [c]
      calc
        (-r)⁻¹ * r = -((-r)⁻¹ * (-r)) := by ring
        _ = -1 := by rw [inv_mul_cancel₀ hnegr_pos.ne']
    refine ⟨c • (u, r), smul_mem_polySecondMomentCone hc_pos.le hur, ?_⟩
    change dist ((0 : Fin n → ℝ), (-1 : ℝ)) (c • u, c * r) < δ
    rw [hcr, Prod.dist_eq, dist_self, dist_zero_left, norm_smul, Real.norm_of_nonneg hc_pos.le,
      max_eq_left (mul_nonneg hc_pos.le (norm_nonneg u))]
    nlinarith [norm_nonneg u]
  · refine closure_mono ?_ hcl
    intro p hp
    have h0 : ((0 : Fin n → ℝ), (0 : ℝ)) ∈
        (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ)) := ⟨rfl, le_rfl⟩
    have hadd : p + ((0 : Fin n → ℝ), (0 : ℝ)) = p := add_zero p
    rw [← hadd]
    exact Set.add_mem_add hp h0

/-- Consistency of $(\mathrm{P}_\varepsilon)$ characterized via
$\overline{\Lambda + \{0_n\} \times \mathbb{R}_+}$ for $0 \le \varepsilon$. -/
theorem polyApprox_consistent_iff_notMem_closure_lambda_add_ray
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ x : Fin n → ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + ε) ↔
      ((0 : Fin n → ℝ), (-1 : ℝ)) ∉
        closure (polyDualSetLambda n g ε +
          (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ))) := by
  let A := LocallyConvex.evalFamilyCLM (polyMomentFunctional n)
  let D : Set (Set.Icc (0 : ℝ) 1 → ℝ) :=
    Set.pi Set.univ fun t : Set.Icc (0 : ℝ) 1 ↦ Set.Icc (g t) (g t + ε)
  let e := ((finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toHomeomorph
  have hαβ : ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ g t + ε := fun _ ↦ by linarith
  have hpre : (A ⁻¹' D).Nonempty ↔
      ∃ x : Fin n → ℝ,
        ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + ε := by
    rw [preimage_evalFamilyCLM_pi_Icc]
    simp only [Set.Nonempty, Set.mem_ofPred_eq, polyMomentFunctional_apply]
  rw [← hpre, nonempty_preimage_iff_notMem_closure_dualSetLambda_add_ray
    (LocallyConvex.nonempty_pi_Icc hαβ) (LocallyConvex.convex_pi_Icc _ _)
    (LocallyConvex.isClosed_pi_Icc _ _)]
  refine not_congr ?_
  have himg : e '' (polyDualSetLambda n g ε +
      (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ))) =
      dualSetLambda A D +
        (({(0 : WeakDual ℝ (Fin n → ℝ))} : Set (WeakDual ℝ (Fin n → ℝ))) ×ˢ Set.Ici (0 : ℝ)) := by
    change ((finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) '' _ = _
    rw [image_prodCongr_add, image_polyDualSetLambda_eq_dualSetLambda n g hε,
      image_prodCongr_zero_prod_Ici]
  have he0 : e ((0 : Fin n → ℝ), (-1 : ℝ)) = ((0 : WeakDual ℝ (Fin n → ℝ)), (-1 : ℝ)) := by
    ext <;> simp [e]
  rw [← himg, ← e.image_closure, ← he0, e.injective.mem_set_image]

/-- Consistency of $(\mathrm{P}_\varepsilon)$ characterized via the closure $\overline{N}$ of the
second moment cone for $0 \le \varepsilon$. -/
theorem polyApprox_consistent_iff_notMem_closure_secondMomentCone
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ x : Fin n → ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + ε) ↔
      ((0 : Fin n → ℝ), (-1 : ℝ)) ∉ closure (polySecondMomentCone n g ε) := by
  rw [polyApprox_consistent_iff_notMem_closure_lambda_add_ray n g hε,
    polyDualSetLambda_add_ray_eq_polySecondMomentCone_add_ray n g hε]
  exact not_congr zero_neg_one_mem_closure_cone_add_ray_iff

/-- **Consistency equivalences for $(\mathrm{P}_\varepsilon)$.** For $0 \le \varepsilon$, the
following are equivalent:
1. $(\mathrm{P}_\varepsilon)$ is consistent ($\exists x \in \mathbb{R}^n,\; \forall t \in [0, 1],\;
   g(t) \le p(x, t) \le g(t) + \varepsilon$);
2. $(0_n, -1) \notin \overline{\Lambda + \{0_n\} \times \mathbb{R}_+}$;
3. $(0_n, -1) \notin \overline{N}$. -/
theorem polyApprox_consistent_tfae
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    List.TFAE
      [∃ x : Fin n → ℝ,
         ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + ε,
       ((0 : Fin n → ℝ), (-1 : ℝ)) ∉
         closure (polyDualSetLambda n g ε +
           (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ))),
       ((0 : Fin n → ℝ), (-1 : ℝ)) ∉ closure (polySecondMomentCone n g ε)] := by
  tfae_have 1 ↔ 2 := polyApprox_consistent_iff_notMem_closure_lambda_add_ray n g hε
  tfae_have 1 ↔ 3 := polyApprox_consistent_iff_notMem_closure_secondMomentCone n g hε
  tfae_finish

/-- Specialization of `polyApprox_consistent_tfae` to strictly positive parameters
$0 < \varepsilon$. -/
theorem polyApprox_consistent_tfae_of_pos
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    List.TFAE
      [∃ x : Fin n → ℝ,
         ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + ε,
       ((0 : Fin n → ℝ), (-1 : ℝ)) ∉
         closure (polyDualSetLambda n g ε +
           (({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ))),
       ((0 : Fin n → ℝ), (-1 : ℝ)) ∉ closure (polySecondMomentCone n g ε)] :=
  polyApprox_consistent_tfae n g hε.le

end LambdaMomentConeAndConsistency

/-! ### Primal and dual Farkas characterizations for $(\mathrm{P}_\varepsilon)$ -/

section PolyFarkasCharacterizations

/-- Primal Farkas consequence relation for $(\mathrm{P}_\varepsilon)$: every feasible polynomial
coefficient vector $x \in \mathbb{R}^n$ satisfying $g(t) \le p(x, t) \le g(t) + \varepsilon$ on
$[0, 1]$ satisfies $\alpha \le \sum_{i=1}^n x_i / i$. -/
def PolyFarkasPrimal (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε α : ℝ) : Prop :=
  ∀ x : Fin n → ℝ,
    (∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + ε) →
      α ≤ polyL1Obj x

/-- Definitional unfolding of `PolyFarkasPrimal`. -/
theorem polyFarkasPrimal_def (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε α : ℝ) :
    PolyFarkasPrimal n g ε α =
      (∀ x : Fin n → ℝ,
        (∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + ε) →
          α ≤ polyL1Obj x) := by rfl

@[simp, grind =]
theorem polyFarkasPrimal_iff {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε α : ℝ} :
    PolyFarkasPrimal n g ε α ↔
      ∀ x : Fin n → ℝ,
        (∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + ε) →
          α ≤ polyL1Obj x := by rfl

/-- Dual Farkas moment certificate for $(\mathrm{P}_\varepsilon)$: there exists a finitely
supported multiplier $\lambda \in \mathbb{R}^{([0, 1])}$ satisfying the moment equations
$\sum_{t \in [0, 1]} \lambda_t t^{i-1} = -1 / i$ for $i = 1, \dots, n$ and
$-\sum_{t \in [0, 1]} (\lambda_t g(t) + \varepsilon \lambda_t^+) \ge \alpha$. -/
def PolyFarkasDual (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε α : ℝ) : Prop :=
  ∃ lam : Set.Icc (0 : ℝ) 1 →₀ ℝ,
    (∀ i : Fin n, ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ) = -1 / ((i : ℝ) + 1)) ∧
    α ≤ -∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0)

/-- Definitional unfolding of `PolyFarkasDual`. -/
theorem polyFarkasDual_def (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε α : ℝ) :
    PolyFarkasDual n g ε α =
      (∃ lam : Set.Icc (0 : ℝ) 1 →₀ ℝ,
        (∀ i : Fin n, ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ) = -1 / ((i : ℝ) + 1)) ∧
        α ≤ -∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0)) := by rfl

@[simp, grind =]
theorem polyFarkasDual_iff {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε α : ℝ} :
    PolyFarkasDual n g ε α ↔
      ∃ lam : Set.Icc (0 : ℝ) 1 →₀ ℝ,
        (∀ i : Fin n, ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ) = -1 / ((i : ℝ) + 1)) ∧
        α ≤ -∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0) := by rfl

/-- Equivalence between `PolyFarkasDual` and the unconstrained linear-form inequality across all
$x \in \mathbb{R}^n$. -/
theorem polyFarkasDual_iff_forall_le (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε α : ℝ) :
    PolyFarkasDual n g ε α ↔
      ∃ lam : Set.Icc (0 : ℝ) 1 →₀ ℝ,
        ∀ x : Fin n → ℝ,
          α ≤ ∑ i : Fin n,
                x i * (1 / ((i : ℝ) + 1) + ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ)) -
              ∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0) := by
  rw [polyFarkasDual_iff]
  refine exists_congr fun lam ↦ ?_
  let S : ℝ := ∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0)
  let c : Fin n → ℝ := fun i ↦ 1 / ((i : ℝ) + 1) + ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ)
  change ((∀ i : Fin n, ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ) = -1 / ((i : ℝ) + 1)) ∧
      α ≤ -S) ↔
    ∀ x : Fin n → ℝ, α ≤ (∑ i : Fin n, x i * c i) - S
  constructor
  · rintro ⟨hmom, hS⟩ x
    have hzero : ∑ i : Fin n, x i * c i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : c i = 0 := by dsimp only [c]; rw [hmom i]; ring
      rw [hi, mul_zero]
    rw [hzero, zero_sub]
    exact hS
  · intro hall
    refine ⟨fun i₀ ↦ ?_, by simpa using hall 0⟩
    by_contra hne
    have hci₀ : c i₀ ≠ 0 := by
      intro hc0
      apply hne
      dsimp only [c] at hc0
      rw [neg_div]
      linarith
    let x : Fin n → ℝ := ((α + S - 1) / c i₀) • Pi.single i₀ 1
    have hx := hall x
    have hsum : ∑ i : Fin n, x i * c i = α + S - 1 := by
      rw [Finset.sum_eq_single i₀]
      · dsimp only [x]
        simp [div_mul_cancel₀ _ hci₀]
      · intro j _ hji₀
        dsimp only [x]
        simp [Pi.single_eq_of_ne hji₀]
      · intro hi₀
        exact absurd (Finset.mem_univ i₀) hi₀
    rw [hsum] at hx
    linarith

private lemma polyFarkasPrimal_iff_linearInfinitePrimal
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε α : ℝ) :
    PolyFarkasPrimal n g ε α ↔
      LinearInfinitePrimal (polyMomentFunctional n) g (fun t ↦ g t + ε) Set.univ
        (fun x ↦ ((polyL1Obj x - α : ℝ) : EReal)) := by
  rw [polyFarkasPrimal_iff, linearInfinitePrimal_iff]
  constructor
  · intro h x _ hbox
    refine EReal.coe_nonneg.mpr (sub_nonneg.mpr (h x fun t ↦ ?_))
    simpa [polyMomentFunctional_apply] using hbox t
  · intro h x hbox
    refine sub_nonneg.mp (EReal.coe_nonneg.mp (h x trivial fun t ↦ ?_))
    simpa [polyMomentFunctional_apply] using hbox t

private lemma polyFarkasDual_iff_linearInfiniteSimpleDual
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε α : ℝ) :
    PolyFarkasDual n g ε α ↔
      LinearInfiniteSimpleDual (polyMomentFunctional n) g (fun t ↦ g t + ε) Set.univ
        (fun x ↦ ((polyL1Obj x - α : ℝ) : EReal)) := by
  rw [polyFarkasDual_iff_forall_le, linearInfiniteSimpleDual_iff]
  refine exists_congr fun lam ↦ ?_
  have hlhs : ∑ t ∈ lam.support, (max (lam t) 0 * (g t + ε) - max (-lam t) 0 * g t) =
      ∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0) :=
    Finset.sum_congr rfl fun t _ ↦ polySupport_term_eq g ε t (lam t)
  have hbilin : ∀ x : Fin n → ℝ,
      polyL1Obj x + ∑ t ∈ lam.support, lam t * polyMomentFunctional n t x =
        ∑ i : Fin n,
          x i * (1 / ((i : ℝ) + 1) + ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ)) := by
    intro x
    have hswap : ∑ t ∈ lam.support, lam t * polyMomentFunctional n t x =
        ∑ i : Fin n, x i * ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ) := by
      calc
        ∑ t ∈ lam.support, lam t * polyMomentFunctional n t x
            = ∑ t ∈ lam.support, ∑ i : Fin n, lam t * (x i * (t : ℝ) ^ (i : ℕ)) :=
              Finset.sum_congr rfl fun t _ ↦ by
                rw [polyMomentFunctional_apply, polyEval_apply, Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ t ∈ lam.support, x i * (lam t * (t : ℝ) ^ (i : ℕ)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
        _ = ∑ i : Fin n, x i * ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ) :=
              Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [polyL1Obj_apply, hswap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  constructor
  · intro hall x _
    rw [hlhs, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hall x, hbilin x]
  · intro hall x
    have hx := hall x trivial
    rw [hlhs, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
    linarith [hbilin x]

/-- Unconditional weak Farkas implication for $(\mathrm{P}_\varepsilon)$: `PolyFarkasDual` implies
`PolyFarkasPrimal`. -/
theorem polyFarkasDual_imp_polyFarkasPrimal
    {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε α : ℝ}
    (hDual : PolyFarkasDual n g ε α) :
    PolyFarkasPrimal n g ε α :=
  (polyFarkasPrimal_iff_linearInfinitePrimal n g ε α).mpr
    (linearInfiniteSimpleDual_imp_linearInfinitePrimal
      ((polyFarkasDual_iff_linearInfiniteSimpleDual n g ε α).mp hDual))

private lemma inGamma_polyShiftedObj (n : ℕ) (α : ℝ) :
    InGamma (fun x : Fin n → ℝ ↦ ((polyL1Obj x - α : ℝ) : EReal)) := by
  let c' : WeakDual ℝ (Fin n → ℝ) := finWeakDualEquiv n (fun i : Fin n ↦ 1 / ((i : ℝ) + 1))
  have heq : (fun x : Fin n → ℝ ↦ ((polyL1Obj x - α : ℝ) : EReal)) =
      fun x : Fin n → ℝ ↦ ((c' x + (-α) : ℝ) : EReal) := by
    ext x
    congr 1
    rw [polyL1Obj_apply, show c' x = finWeakDualEquiv n (fun i : Fin n ↦ 1 / ((i : ℝ) + 1)) x
      from rfl, finWeakDualEquiv_apply]
    have hsum : ∑ i : Fin n, x i / ((i : ℝ) + 1) =
        ∑ i : Fin n, (1 / ((i : ℝ) + 1)) * x i :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, sub_eq_add_neg]
  rw [heq]
  exact inGamma_affine c' (-α)

private lemma polyShiftedObj_eq_sub_linear (n : ℕ) (α : ℝ) :
    (fun x : Fin n → ℝ ↦ ((polyL1Obj x - α : ℝ) : EReal)) =
      fun x : Fin n → ℝ ↦
        (((-α) - (-(finWeakDualEquiv n (fun i : Fin n ↦ 1 / ((i : ℝ) + 1)))) x : ℝ) : EReal) := by
  ext x
  congr 1
  have hneg : (-(finWeakDualEquiv n (fun i : Fin n ↦ 1 / ((i : ℝ) + 1)))) x =
      -(finWeakDualEquiv n (fun i : Fin n ↦ 1 / ((i : ℝ) + 1)) x) := rfl
  rw [hneg, finWeakDualEquiv_apply, polyL1Obj_apply]
  have hsum : ∑ i : Fin n, x i / ((i : ℝ) + 1) =
      ∑ i : Fin n, (1 / ((i : ℝ) + 1)) * x i :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

private lemma polyFarkasDual_iff_linearInfiniteDual
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (ε α : ℝ) :
    PolyFarkasDual n g ε α ↔
      LinearInfiniteDual (polyMomentFunctional n) g (fun t ↦ g t + ε) Set.univ
        (fun x ↦ ((polyL1Obj x - α : ℝ) : EReal)) := by
  let c' : WeakDual ℝ (Fin n → ℝ) := finWeakDualEquiv n (fun i : Fin n ↦ 1 / ((i : ℝ) + 1))
  rw [polyFarkasDual_iff, linearInfiniteDual_def, polyShiftedObj_eq_sub_linear n α,
    effectiveDomain_fenchelConjugate_sub_linear (-c') (-α),
    barrierCone_univ_eq_singleton_zero]
  have hneg_sum : ∀ lam : Set.Icc (0 : ℝ) 1 →₀ ℝ,
      ∑ t ∈ lam.support, (max (-lam t) 0 * g t - max (lam t) 0 * (g t + ε)) =
        -∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0) := by
    intro lam
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by linarith [polySupport_term_eq g ε t (lam t)]
  constructor
  · rintro ⟨lam, hmom, hbd⟩
    refine ⟨c', by simp, 0, rfl, lam, ?_, ?_⟩
    · rw [add_zero, ← finWeakDualEquiv_sum_moment]
      have hvec : (fun i : Fin n ↦ ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ)) =
          -(fun i : Fin n ↦ 1 / ((i : ℝ) + 1)) := by
        ext i
        rw [Pi.neg_apply, hmom i, neg_div]
      rw [hvec, map_neg, neg_neg]
    · have hfstar : fenchelConjugate ((TauCeti.weakDualPairing ℝ (Fin n → ℝ)).flip)
          (fun x : Fin n → ℝ ↦ (((-α) - (-c') x : ℝ) : EReal)) c' = (α : EReal) := by
        simpa [c'] using fenchelConjugate_sub_linear_eq_neg_coe (-c') (-α)
      rw [hfstar, supportFun_univ_eq_charIndicator_zero, charIndicator_of_mem rfl, add_zero,
        hneg_sum]
      exact EReal.coe_le_coe_iff.mpr hbd
  · rintro ⟨u', hu', v', hv', lam, huv, hle⟩
    rw [Set.mem_singleton_iff, neg_neg] at hu'
    rw [Set.mem_singleton_iff] at hv'
    subst hu' hv'
    rw [add_zero, ← finWeakDualEquiv_sum_moment, ← map_neg] at huv
    have hvec := (finWeakDualEquiv n).injective huv.symm
    have hfstar : fenchelConjugate ((TauCeti.weakDualPairing ℝ (Fin n → ℝ)).flip)
        (fun x : Fin n → ℝ ↦ (((-α) - (-c') x : ℝ) : EReal)) c' = (α : EReal) := by
      simpa [c'] using fenchelConjugate_sub_linear_eq_neg_coe (-c') (-α)
    rw [hfstar, supportFun_univ_eq_charIndicator_zero, charIndicator_of_mem rfl, add_zero,
      hneg_sum, EReal.coe_le_coe_iff] at hle
    refine ⟨lam, fun i ↦ ?_, hle⟩
    have hi := congr_fun hvec i
    dsimp only [Pi.neg_apply] at hi
    rw [neg_div]
    linarith

/-- **Primal closedness characterization of Farkas' lemma for $(\mathrm{P}_\varepsilon)$
(implication form).** For $0 \le \varepsilon$, the primal-to-dual Farkas implication holds if and
only if
$\mathbb{R}_+\bigl[\bigcup_{x \in \mathbb{R}^n} \{((p(x, t))_{t \in [0, 1]},\,
\sum_{i=1}^n x_i / i - \alpha)\} - (\prod_{t \in [0, 1]} [g(t), g(t) + \varepsilon] \times
\mathbb{R}_-)\bigr]$ is closed regarding $\{(0_{[0, 1]}, -1)\}$. -/
theorem polyFarkas_imp_iff_primalClosedness
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) :
    (PolyFarkasPrimal n g ε α → PolyFarkasDual n g ε α) ↔
      (Set.Ici (0 : ℝ) •
        ((⋃ x : Fin n → ℝ,
            {((fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ)), polyL1Obj x - α)}) -
          ((Set.pi Set.univ fun t : Set.Icc (0 : ℝ) 1 ↦ Set.Icc (g t) (g t + ε)) ×ˢ
            Set.Iic (0 : ℝ)))).IsClosedRegarding
        {((0 : Set.Icc (0 : ℝ) 1 → ℝ), (-1 : ℝ))} := by
  let f : (Fin n → ℝ) → EReal := fun x ↦ ((polyL1Obj x - α : ℝ) : EReal)
  have hαβ : ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ g t + ε := fun _ ↦ by linarith
  have hf : IsProperConvex f := (inGamma_polyShiftedObj n α).isProperConvex
  have hCdom : (Set.univ ∩ effectiveDomain f).Nonempty :=
    ⟨0, trivial, mem_effectiveDomain_iff.mpr (EReal.coe_ne_top _)⟩
  have hcor8 := linearInfinite_simpleFarkas_iff_primalClosedness0
    (a' := polyMomentFunctional n) hαβ convex_univ hf hCdom
  rw [← polyFarkasPrimal_iff_linearInfinitePrimal,
    ← polyFarkasDual_iff_linearInfiniteSimpleDual] at hcor8
  have himp_iff : (PolyFarkasPrimal n g ε α → PolyFarkasDual n g ε α) ↔
      (PolyFarkasPrimal n g ε α ↔ PolyFarkasDual n g ε α) :=
    ⟨fun h ↦ ⟨h, polyFarkasDual_imp_polyFarkasPrimal⟩, fun h ↦ h.mp⟩
  have hiUnion :
      (⋃ x ∈ Set.univ ∩ effectiveDomain f,
        {(LocallyConvex.evalFamilyCLM (polyMomentFunctional n) x, (f x).toReal)}) =
      ⋃ x : Fin n → ℝ,
        {((fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ)), polyL1Obj x - α)} := by
    ext q
    simp only [Set.univ_inter, mem_effectiveDomain_iff, f, ne_eq, EReal.coe_ne_top,
      not_false_eq_true, Set.mem_iUnion, Set.mem_singleton_iff, exists_true_left,
      EReal.toReal_coe]
    refine exists_congr fun x ↦ ?_
    have heval : LocallyConvex.evalFamilyCLM (polyMomentFunctional n) x =
        fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ) := by ext t; simp
    rw [heval]
  rw [himp_iff, hcor8, hiUnion]

/-- **Primal closedness characterization of Farkas' lemma for $(\mathrm{P}_\varepsilon)$
(equivalence form).** -/
theorem polyFarkas_iff_primalClosedness
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) :
    (PolyFarkasPrimal n g ε α ↔ PolyFarkasDual n g ε α) ↔
      (Set.Ici (0 : ℝ) •
        ((⋃ x : Fin n → ℝ,
            {((fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ)), polyL1Obj x - α)}) -
          ((Set.pi Set.univ fun t : Set.Icc (0 : ℝ) 1 ↦ Set.Icc (g t) (g t + ε)) ×ˢ
            Set.Iic (0 : ℝ)))).IsClosedRegarding
        {((0 : Set.Icc (0 : ℝ) 1 → ℝ), (-1 : ℝ))} := by
  have himp_iff : (PolyFarkasPrimal n g ε α ↔ PolyFarkasDual n g ε α) ↔
      (PolyFarkasPrimal n g ε α → PolyFarkasDual n g ε α) :=
    ⟨fun h ↦ h.mp, fun h ↦ ⟨h, polyFarkasDual_imp_polyFarkasPrimal⟩⟩
  rw [himp_iff]
  exact polyFarkas_imp_iff_primalClosedness n g hε α

/-- Specialization of `polyFarkas_imp_iff_primalClosedness` to strictly positive parameters
$0 < \varepsilon$. -/
theorem polyFarkas_imp_iff_primalClosedness_of_pos
    (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 < ε) (α : ℝ) :
    (PolyFarkasPrimal n g ε α → PolyFarkasDual n g ε α) ↔
      (Set.Ici (0 : ℝ) •
        ((⋃ x : Fin n → ℝ,
            {((fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ)), polyL1Obj x - α)}) -
          ((Set.pi Set.univ fun t : Set.Icc (0 : ℝ) 1 ↦ Set.Icc (g t) (g t + ε)) ×ˢ
            Set.Iic (0 : ℝ)))).IsClosedRegarding
        {((0 : Set.Icc (0 : ℝ) 1 → ℝ), (-1 : ℝ))} :=
  polyFarkas_imp_iff_primalClosedness n g hε.le α

/-- **Dual closedness characterization of Farkas' lemma for a feasible problem
$(\mathrm{P}_\varepsilon)$ (implication form).** Assuming $(\mathrm{P}_\varepsilon)$ is feasible,
the primal-to-dual Farkas implication holds if and only if
$(\{0_n\} \times \mathbb{R}_+) + \Lambda$ is closed regarding
$\{(-(1, 1/2, \dots, 1/n), -\alpha)\}$. -/
theorem polyFarkas_imp_iff_dualClosedness
    {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε : ℝ} (α : ℝ)
    (hfeas : ∃ x₀ : Fin n → ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x₀ (t : ℝ) ∧ polyEval x₀ (t : ℝ) ≤ g t + ε) :
    (PolyFarkasPrimal n g ε α → PolyFarkasDual n g ε α) ↔
      ((({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ)) +
        polyDualSetLambda n g ε).IsClosedRegarding
        {(-(fun i : Fin n ↦ 1 / ((i : ℝ) + 1)), -α)} := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hε : 0 ≤ ε := by
    have ht₀ := hx₀ ⟨0, unitInterval_zero_mem⟩
    linarith [ht₀.1, ht₀.2]
  have hαβ : ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ g t + ε := fun _ ↦ by linarith
  let A := LocallyConvex.evalFamilyCLM (polyMomentFunctional n)
  let D : Set (Set.Icc (0 : ℝ) 1 → ℝ) :=
    Set.pi Set.univ fun t : Set.Icc (0 : ℝ) 1 ↦ Set.Icc (g t) (g t + ε)
  let c' : WeakDual ℝ (Fin n → ℝ) := finWeakDualEquiv n (fun i : Fin n ↦ 1 / ((i : ℝ) + 1))
  let e := ((finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toHomeomorph
  have hfeas_li : ∃ xBar ∈ (Set.univ : Set (Fin n → ℝ)) ∩
      effectiveDomain (fun x : Fin n → ℝ ↦ ((polyL1Obj x - α : ℝ) : EReal)),
      ∀ t : Set.Icc (0 : ℝ) 1,
        g t ≤ polyMomentFunctional n t xBar ∧ polyMomentFunctional n t xBar ≤ g t + ε := by
    refine ⟨x₀, ⟨trivial, mem_effectiveDomain_iff.mpr (EReal.coe_ne_top _)⟩, fun t ↦ ?_⟩
    simpa [polyMomentFunctional_apply] using hx₀ t
  have hcor9 := linearInfinite_farkas_iff_dualClosedness
    (inGamma_polyShiftedObj n α) convex_univ isClosed_univ hfeas_li
  rw [← polyFarkasPrimal_iff_linearInfinitePrimal,
    ← polyFarkasDual_iff_linearInfiniteDual,
    linearInfiniteConeK_eq_dualConeK (polyMomentFunctional n) hαβ,
    polyShiftedObj_eq_sub_linear n α,
    epigraph_fenchelConjugate_sub_linear_add_dualConeK A Set.univ D (-c') (-α)] at hcor9
  have hcor9' := hcor9.trans
    (Set.isClosedRegarding_neg_singleton_add_zero_iff (a := (-c', -α))
      (U := dualConeK A Set.univ D))
  rw [dualConeK_eq_epigraph_add_dualSetLambda, epigraph_supportFun_univ] at hcor9'
  have himg_U :
      e '' ((({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ)) +
        polyDualSetLambda n g ε) =
      (({(0 : WeakDual ℝ (Fin n → ℝ))} : Set (WeakDual ℝ (Fin n → ℝ))) ×ˢ Set.Ici (0 : ℝ)) +
        dualSetLambda A D := by
    change ((finWeakDualEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) '' _ = _
    rw [image_prodCongr_add, image_prodCongr_zero_prod_Ici,
      image_polyDualSetLambda_eq_dualSetLambda n g hε]
  have himg_V :
      e '' {(-(fun i : Fin n ↦ 1 / ((i : ℝ) + 1)), -α)} = {(-c', -α)} := by
    rw [Set.image_singleton]
    exact congr_arg Set.singleton (Prod.ext (map_neg (finWeakDualEquiv n) _) rfl)
  have himp_iff : (PolyFarkasPrimal n g ε α → PolyFarkasDual n g ε α) ↔
      (PolyFarkasPrimal n g ε α ↔ PolyFarkasDual n g ε α) :=
    ⟨fun h ↦ ⟨h, polyFarkasDual_imp_polyFarkasPrimal⟩, fun h ↦ h.mp⟩
  rw [himp_iff, hcor9', ← himg_U, ← himg_V]
  exact Homeomorph.isClosedRegarding_image_iff e

/-- **Dual closedness characterization of Farkas' lemma for a feasible problem
$(\mathrm{P}_\varepsilon)$ (equivalence form).** -/
theorem polyFarkas_iff_dualClosedness
    {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε : ℝ} (α : ℝ)
    (hfeas : ∃ x₀ : Fin n → ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x₀ (t : ℝ) ∧ polyEval x₀ (t : ℝ) ≤ g t + ε) :
    (PolyFarkasPrimal n g ε α ↔ PolyFarkasDual n g ε α) ↔
      ((({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ)) +
        polyDualSetLambda n g ε).IsClosedRegarding
        {(-(fun i : Fin n ↦ 1 / ((i : ℝ) + 1)), -α)} := by
  have himp_iff : (PolyFarkasPrimal n g ε α ↔ PolyFarkasDual n g ε α) ↔
      (PolyFarkasPrimal n g ε α → PolyFarkasDual n g ε α) :=
    ⟨fun h ↦ h.mp, fun h ↦ ⟨h, polyFarkasDual_imp_polyFarkasPrimal⟩⟩
  rw [himp_iff]
  exact polyFarkas_imp_iff_dualClosedness α hfeas

/-- Indexed-union form of `polyFarkas_imp_iff_dualClosedness` written directly over finitely
supported multipliers $\lambda \in \mathbb{R}^{([0, 1])}$. -/
theorem polyFarkas_imp_iff_dualClosedness_iUnion
    {n : ℕ} {g : C(Set.Icc (0 : ℝ) 1, ℝ)} {ε : ℝ} (α : ℝ)
    (hfeas : ∃ x₀ : Fin n → ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x₀ (t : ℝ) ∧ polyEval x₀ (t : ℝ) ≤ g t + ε) :
    (PolyFarkasPrimal n g ε α → PolyFarkasDual n g ε α) ↔
      ((({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ)) +
        ⋃ lam : Set.Icc (0 : ℝ) 1 →₀ ℝ,
          {((fun i : Fin n ↦ ∑ t ∈ lam.support, lam t * (t : ℝ) ^ (i : ℕ)),
            ∑ t ∈ lam.support, (lam t * g t + ε * max (lam t) 0))}).IsClosedRegarding
        {(-(fun i : Fin n ↦ 1 / ((i : ℝ) + 1)), -α)} := by
  rw [← polyDualSetLambda_eq_iUnion]
  exact polyFarkas_imp_iff_dualClosedness α hfeas

end PolyFarkasCharacterizations

/-! ### Concrete intended-domain joint non-vacuity checks -/

section IntendedDomainNonVacuity

private lemma not_finiteDimensional_nat_pi : ¬ FiniteDimensional ℝ (ℕ → ℝ) := by
  intro hfin
  let incl : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun μ n ↦ μ n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective incl := fun μ₁ μ₂ h ↦ Finsupp.ext (congr_fun h)
  have hfin₀ : FiniteDimensional ℝ (ℕ →₀ ℝ) := FiniteDimensional.of_injective incl hinj
  let b : Module.Basis ℕ ℝ (ℕ →₀ ℝ) := Module.Basis.ofRepr (LinearEquiv.refl ℝ (ℕ →₀ ℝ))
  let ft : Fintype ℕ := @FiniteDimensional.fintypeBasisIndex ℝ (ℕ →₀ ℝ) _ _ _ ℕ hfin₀ b
  exact not_finite ℕ

/-- **Infinite-dimensional intended-domain joint non-vacuity witness.** On the infinite-dimensional
locally convex space $X = \mathbb{N} \to \mathbb{R}$ with infinite index set $T = \mathbb{N}$,
proper closed convex half-space $C \neq \mathrm{univ}$, non-cone compact Tychonoff product box
$D = \prod_{n \in \mathbb{N}} [0, 1]$, and nonzero function $f \in \Gamma(\mathbb{N} \to
\mathbb{R})$, all hypotheses of the primal, reduced-primal, dual, linear-infinite, optimality, and
strong-duality theorems hold simultaneously together with `FarkasPrimal`, `FarkasDual`,
`FarkasSimpleDual`, `LinearInfinitePrimal`, `LinearInfiniteDual`, `LinearInfiniteSimpleDual`,
`IsPrimalOptimal`, `StrongDuality`, and all associated closedness-regarding criteria. -/
theorem exists_infiniteDim_joint_farkas_witness :
    ∃ (a' : ℕ → WeakDual ℝ (ℕ → ℝ)) (α β : ℕ → ℝ) (C : Set (ℕ → ℝ))
      (f : (ℕ → ℝ) → EReal) (xBar : ℕ → ℝ),
      let A := LocallyConvex.evalFamilyCLM a'
      let D := Set.pi Set.univ fun n : ℕ ↦ Set.Icc (α n) (β n)
      ¬ FiniteDimensional ℝ (ℕ → ℝ) ∧
      Infinite ℕ ∧
      C ≠ Set.univ ∧ C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
      (∀ n : ℕ, α n ≤ β n) ∧ D ≠ Set.univ ∧ ¬ (∀ (c : ℝ), 0 < c → ∀ y ∈ D, c • y ∈ D) ∧
      D.Nonempty ∧ Convex ℝ D ∧ IsCompact D ∧ IsClosed D ∧
      f ≠ 0 ∧ InGamma f ∧ IsProperConvex f ∧
      xBar ∈ C ∩ A ⁻¹' D ∩ effectiveDomain f ∧
      primalOptVal A C D f ≠ ⊤ ∧
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℕ → ℝ)).flip) f) +
        dualConeK A C D).IsClosedRegarding {((0 : WeakDual ℝ (ℕ → ℝ)), -(f xBar).toReal)} ∧
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℕ → ℝ)).flip) f) +
        dualConeK A C D).IsClosedRegarding
        (({(0 : WeakDual ℝ (ℕ → ℝ))} : Set (WeakDual ℝ (ℕ → ℝ))) ×ˢ Set.univ) ∧
      (Set.Ici (0 : ℝ) • primalSetF A C D f).IsClosedRegarding
        {((0 : ℕ → ℝ), (0 : ℕ → ℝ), (-1 : ℝ))} ∧
      (Set.Ici (0 : ℝ) • primalSetF0 A C D f).IsClosedRegarding
        {((0 : ℕ → ℝ), (-1 : ℝ))} ∧
      FarkasPrimal A C D f ∧ FarkasDual A C D f ∧ FarkasSimpleDual A C D f ∧
      LinearInfinitePrimal a' α β C f ∧ LinearInfiniteDual a' α β C f ∧
      LinearInfiniteSimpleDual a' α β C f ∧
      IsPrimalOptimal A C D f xBar ∧ StrongDuality A C D f := by
  let a' : ℕ → WeakDual ℝ (ℕ → ℝ) := fun n ↦
    StrongDual.toWeakDual
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) n : StrongDual ℝ (ℕ → ℝ))
  let α : ℕ → ℝ := fun _ ↦ 0
  let β : ℕ → ℝ := fun _ ↦ 1
  let e₀' : WeakDual ℝ (ℕ → ℝ) := a' 0
  let C : Set (ℕ → ℝ) := {x : ℕ → ℝ | 0 ≤ x 0}
  let f : (ℕ → ℝ) → EReal := fun x ↦ ((x 0 : ℝ) : EReal)
  let xBar : ℕ → ℝ := 0
  let A := LocallyConvex.evalFamilyCLM a'
  let D : Set (ℕ → ℝ) := Set.pi Set.univ fun n : ℕ ↦ Set.Icc (α n) (β n)
  have hαβ : ∀ n : ℕ, α n ≤ β n := fun _ ↦ zero_le_one
  have hC_ne_univ : C ≠ Set.univ := by
    intro h
    have hmem : (fun _ : ℕ ↦ (-1 : ℝ)) ∈ C := h ▸ trivial
    change (0 : ℝ) ≤ -1 at hmem
    linarith
  have hCne : C.Nonempty := ⟨0, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  have hCconv : Convex ℝ C := fun x hx y hy a b ha hb _ ↦
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hCcl : IsClosed C := isClosed_Ici.preimage (continuous_apply 0)
  have hD_ne_univ : D ≠ Set.univ := by
    intro h
    have h0 := ((h ▸ trivial : (fun _ : ℕ ↦ (2 : ℝ)) ∈ D) 0 trivial).2
    change (2 : ℝ) ≤ 1 at h0
    linarith
  have hD_not_cone : ¬ (∀ (c : ℝ), 0 < c → ∀ y ∈ D, c • y ∈ D) := by
    intro hcone
    have hy : (fun _ : ℕ ↦ (1 : ℝ)) ∈ D := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
    have h2 := (hcone 2 (by norm_num) _ hy 0 trivial).2
    change (2 : ℝ) * 1 ≤ 1 at h2
    linarith
  have hDne : D.Nonempty := LocallyConvex.nonempty_pi_Icc hαβ
  have hDconv : Convex ℝ D := LocallyConvex.convex_pi_Icc α β
  have hDcpt : IsCompact D := LocallyConvex.isCompact_pi_Icc α β
  have hDcl : IsClosed D := LocallyConvex.isClosed_pi_Icc α β
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 (fun _ ↦ 1)
    change ((1 : ℝ) : EReal) = 0 at h1
    exact one_ne_zero (EReal.coe_eq_zero.mp h1)
  have hf_aff : f = fun x : ℕ → ℝ ↦ ((e₀' x + 0 : ℝ) : EReal) := by
    ext x; have he₀ : e₀' x = x 0 := rfl; simp [f, he₀]
  have hf_sub : f = fun x : ℕ → ℝ ↦ ((0 - (-e₀') x : ℝ) : EReal) := by
    ext x; have hneg : (-e₀') x = -(x 0) := rfl; simp [f, hneg]
  have hf : InGamma f := hf_aff ▸ inGamma_affine e₀' 0
  have hxBar_feas : xBar ∈ C ∩ A ⁻¹' D := by
    refine ⟨by change (0 : ℝ) ≤ 0; exact le_rfl, fun n _ ↦ ?_⟩
    simp [A, xBar, α, β]
  have hxBar : xBar ∈ C ∩ A ⁻¹' D ∩ effectiveDomain f :=
    ⟨hxBar_feas, mem_effectiveDomain_iff.mpr (EReal.coe_ne_top 0)⟩
  have hopt : IsPrimalOptimal A C D f xBar :=
    isPrimalOptimal_iff.mpr ⟨hxBar_feas, fun _ hx ↦ EReal.coe_nonneg.mpr hx.1⟩
  have hopt_val : primalOptVal A C D f = 0 := hopt.primalOptVal_eq
  have hopt_ne_top : primalOptVal A C D f ≠ ⊤ := hopt_val ▸ EReal.coe_ne_top 0
  have hLIPrimal : LinearInfinitePrimal a' α β C f :=
    linearInfinitePrimal_iff.mpr fun _ hxC _ ↦ EReal.coe_nonneg.mpr hxC
  have hFPrimal : FarkasPrimal A C D f :=
    (linearInfinitePrimal_iff_farkasPrimal a' α β C f).mp hLIPrimal
  have hLISimple : LinearInfiniteSimpleDual a' α β C f := by
    rw [linearInfiniteSimpleDual_iff]
    refine ⟨Finsupp.single 0 (-1), fun x _ ↦ ?_⟩
    have hlhs : ∑ t ∈ (Finsupp.single (0 : ℕ) (-1 : ℝ)).support,
        (max (Finsupp.single 0 (-1 : ℝ) t) 0 * β t -
          max (-Finsupp.single 0 (-1 : ℝ) t) 0 * α t) = 0 := by simp [α]
    have hrhs : ∑ t ∈ (Finsupp.single (0 : ℕ) (-1 : ℝ)).support,
        Finsupp.single 0 (-1 : ℝ) t * a' t x = -(x 0) := by
      change (Finsupp.single (0 : ℕ) (-1 : ℝ)).sum (fun t c ↦ c * a' t x) = -(x 0)
      rw [Finsupp.sum_single_index]
      · change (-1 : ℝ) * x 0 = -(x 0); ring
      · ring
    rw [hlhs, hrhs, ← EReal.coe_add]
    change ((0 : ℝ) : EReal) ≤ ((x 0 + -(x 0) : ℝ) : EReal)
    simp
  have hFSimple : FarkasSimpleDual A C D f :=
    (linearInfiniteSimpleDual_iff_farkasSimpleDual a' hαβ C f).mp hLISimple
  have hu'_dom : e₀' ∈ effectiveDomain
      (fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℕ → ℝ)).flip) f) := by
    rw [hf_sub, effectiveDomain_fenchelConjugate_sub_linear]; simp
  have hfstar : fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℕ → ℝ)).flip) f e₀' = 0 := by
    rw [hf_sub]; simpa using fenchelConjugate_sub_linear_eq_neg_coe (-e₀') 0
  have hLIDual : LinearInfiniteDual a' α β C f := by
    rw [linearInfiniteDual_def]
    refine ⟨e₀', hu'_dom, 0,
      zero_mem_barrierCone ((TauCeti.weakDualPairing ℝ (ℕ → ℝ)).flip) C,
      Finsupp.single 0 (-1), ?_, ?_⟩
    · rw [add_zero]
      change e₀' = -(Finsupp.single (0 : ℕ) (-1 : ℝ)).sum (fun t c ↦ c • a' t)
      rw [Finsupp.sum_single_index] <;> simp [e₀']
    · rw [hfstar, supportFun_zero_right ((TauCeti.weakDualPairing ℝ (ℕ → ℝ)).flip) hCne, add_zero]
      simp [α]
  have hFDual : FarkasDual A C D f :=
    (linearInfiniteDual_iff_farkasDual a' hαβ C f).mp hLIDual
  have hSD : StrongDuality A C D f := by
    rw [strongDuality_def]
    let y' : WeakDual ℝ (ℕ → ℝ) := LocallyConvex.finsuppWeakDualEquiv ℕ (Finsupp.single 0 (-1))
    refine ⟨e₀', 0, y', ?_, ?_⟩
    · rw [add_zero]
      change e₀' = -((LocallyConvex.evalFamilyCLM a').weakDualMap
        (LocallyConvex.finsuppWeakDualEquiv ℕ (Finsupp.single 0 (-1))))
      rw [LocallyConvex.weakDualMap_evalFamilyCLM_finsupp]
      change e₀' = -(Finsupp.single (0 : ℕ) (-1 : ℝ)).sum (fun t c ↦ c • a' t)
      rw [Finsupp.sum_single_index] <;> simp [e₀']
    · rw [hopt_val, hfstar,
        supportFun_zero_right ((TauCeti.weakDualPairing ℝ (ℕ → ℝ)).flip) hCne,
        supportFun_linearInfiniteBox hαβ (Finsupp.single 0 (-1))]
      simp [α]
  have hcl_vert := strongDuality_imp_isClosedRegarding_vertical hf hCne hDne hSD
  have hcl_pt := hcl_vert.mono_right
    (Set.singleton_subset_iff.mpr ⟨rfl, trivial⟩ :
      {((0 : WeakDual ℝ (ℕ → ℝ)), -(f xBar).toReal)} ⊆
        (({(0 : WeakDual ℝ (ℕ → ℝ))} : Set (WeakDual ℝ (ℕ → ℝ))) ×ˢ Set.univ))
  have hcl_F := (farkasPrimal_iff_farkasDual_iff_primalSetF
    hf.isProperConvex hCne hCconv hDne hDconv).mp ⟨fun _ ↦ hFDual, fun _ ↦ hFPrimal⟩
  have hcl_F0 := (farkasPrimal_iff_farkasSimpleDual_iff_primalSetF0
    hCconv hDne hDconv hf.isProperConvex ⟨xBar, hxBar.1.1, hxBar.2⟩).mp
    ⟨fun _ ↦ hFSimple, fun _ ↦ hFPrimal⟩
  exact ⟨a', α, β, C, f, xBar, not_finiteDimensional_nat_pi, inferInstance,
    hC_ne_univ, hCne, hCconv, hCcl, hαβ, hD_ne_univ, hD_not_cone, hDne, hDconv, hDcpt, hDcl,
    hf_ne, hf, hf.isProperConvex, hxBar, hopt_ne_top, hcl_pt, hcl_vert, hcl_F, hcl_F0,
    hFPrimal, hFDual, hFSimple, hLIPrimal, hLIDual, hLISimple, hopt, hSD⟩

/-- **Concrete quadratic polynomial approximation witness via Simpson's quadrature rule.** For
$n = 3$, continuous target $g(t) = t^2$ on $[0, 1]$, tolerance $\varepsilon = 1 / 2 > 0$, and
sharp threshold $\alpha = 1 / 3$:
- $(\mathrm{P}_{1/2})$ is consistent and attained at $x_0 = (0, 0, 1)$ ($p(x_0, t) = t^2$,
  $\mathrm{polyL1Obj}\,x_0 = 1 / 3$);
- both `PolyFarkasPrimal 3 g (1/2) (1/3)` and `PolyFarkasDual 3 g (1/2) (1/3)` hold (certified by
  Simpson's three-node measure $\lambda = -\frac{1}{6}\delta_0 - \frac{2}{3}\delta_{1/2} -
  \frac{1}{6}\delta_1$);
- $(0_3, -1)$ lies outside both $\overline{\Lambda + \{0_3\} \times \mathbb{R}_+}$ and
  $\overline{N}$, and both the primal and dual closedness-regarding criteria hold. -/
theorem exists_polyApprox_quadratic_witness :
    ∃ (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (x₀ : Fin 3 → ℝ),
      (∀ t : Set.Icc (0 : ℝ) 1, g t = (t : ℝ) ^ 2) ∧
      x₀ ∈ polyEpsFeasibleSet 3 g (1 / 2) ∧
      polyL1Obj x₀ = 1 / 3 ∧
      PolyFarkasPrimal 3 g (1 / 2) (1 / 3) ∧
      PolyFarkasDual 3 g (1 / 2) (1 / 3) ∧
      ((0 : Fin 3 → ℝ), (-1 : ℝ)) ∉
        closure (polyDualSetLambda 3 g (1 / 2) +
          (({(0 : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) ×ˢ Set.Ici (0 : ℝ))) ∧
      ((0 : Fin 3 → ℝ), (-1 : ℝ)) ∉ closure (polySecondMomentCone 3 g (1 / 2)) ∧
      (Set.Ici (0 : ℝ) •
        ((⋃ x : Fin 3 → ℝ,
            {((fun t : Set.Icc (0 : ℝ) 1 ↦ polyEval x (t : ℝ)), polyL1Obj x - 1 / 3)}) -
          ((Set.pi Set.univ fun t : Set.Icc (0 : ℝ) 1 ↦ Set.Icc (g t) (g t + 1 / 2)) ×ˢ
            Set.Iic (0 : ℝ)))).IsClosedRegarding
        {((0 : Set.Icc (0 : ℝ) 1 → ℝ), (-1 : ℝ))} ∧
      ((({(0 : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) ×ˢ Set.Ici (0 : ℝ)) +
        polyDualSetLambda 3 g (1 / 2)).IsClosedRegarding
        {(-(fun i : Fin 3 ↦ 1 / ((i : ℝ) + 1)), -(1 / 3 : ℝ))} := by
  classical
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ (t : ℝ) ^ 2, continuous_subtype_val.pow 2⟩
  let x₀ : Fin 3 → ℝ := ![0, 0, 1]
  have hx₀_eval : ∀ s : ℝ, polyEval x₀ s = s ^ 2 := fun s ↦ by
    rw [polyEval_apply, Fin.sum_univ_three]; dsimp [x₀]; ring
  have hx₀_feas : x₀ ∈ polyEpsFeasibleSet 3 g (1 / 2) := by
    rw [mem_polyEpsFeasibleSet_iff]
    intro t
    rw [hx₀_eval]
    change (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 ∧ (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 + 1 / 2
    exact ⟨le_rfl, by linarith⟩
  have hx₀_obj : polyL1Obj x₀ = 1 / 3 := by
    rw [polyL1Obj_apply, Fin.sum_univ_three]; dsimp [x₀]; norm_num
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let t₂ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have ht01 : t₀ ≠ t₁ := fun h ↦ by have hv := congr_arg Subtype.val h; norm_num [t₀, t₁] at hv
  have ht02 : t₀ ≠ t₂ := fun h ↦ by have hv := congr_arg Subtype.val h; norm_num [t₀, t₂] at hv
  have ht12 : t₁ ≠ t₂ := fun h ↦ by have hv := congr_arg Subtype.val h; norm_num [t₁, t₂] at hv
  let lam : Set.Icc (0 : ℝ) 1 →₀ ℝ :=
    Finsupp.single t₀ (-1 / 6) + Finsupp.single t₁ (-2 / 3) + Finsupp.single t₂ (-1 / 6)
  let S : Finset (Set.Icc (0 : ℝ) 1) := {t₀, t₁, t₂}
  have hsupp_sub : lam.support ⊆ S := by
    intro t ht
    rw [Finsupp.mem_support_iff] at ht
    by_contra hnot
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨hne0, hne1, hne2⟩
    apply ht
    simp only [lam, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne0,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne1,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne2]
    norm_num
  have hlam0 : lam t₀ = -1 / 6 := by
    simp only [lam, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm ht01,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm ht02]
    norm_num
  have hlam1 : lam t₁ = -2 / 3 := by
    simp only [lam, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht01,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm ht12]
    norm_num
  have hlam2 : lam t₂ = -1 / 6 := by
    simp only [lam, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht02,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht12]
    norm_num
  have h0_not : t₀ ∉ ({t₁, t₂} : Finset (Set.Icc (0 : ℝ) 1)) := by simp [ht01, ht02]
  have h1_not : t₁ ∉ ({t₂} : Finset (Set.Icc (0 : ℝ) 1)) := by simp [ht12]
  have hDual : PolyFarkasDual 3 g (1 / 2) (1 / 3) := by
    rw [polyFarkasDual_iff]
    refine ⟨lam, fun i ↦ ?_, ?_⟩
    · rw [Finset.sum_subset hsupp_sub (fun t _ ht ↦ by
        rw [Finsupp.notMem_support_iff.mp ht, zero_mul])]
      dsimp only [S]
      rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_singleton,
        hlam0, hlam1, hlam2]
      fin_cases i <;> norm_num [t₀, t₁, t₂]
    · rw [Finset.sum_subset hsupp_sub (fun t _ ht ↦ by
        rw [Finsupp.notMem_support_iff.mp ht]; simp)]
      dsimp only [S]
      rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_singleton,
        hlam0, hlam1, hlam2]
      change (1 / 3 : ℝ) ≤ -((-1 / 6 * (0 : ℝ) ^ 2 + 1 / 2 * max (-1 / 6 : ℝ) 0) +
        ((-2 / 3 * (1 / 2 : ℝ) ^ 2 + 1 / 2 * max (-2 / 3 : ℝ) 0) +
          (-1 / 6 * (1 : ℝ) ^ 2 + 1 / 2 * max (-1 / 6 : ℝ) 0)))
      norm_num
  have hPrimal : PolyFarkasPrimal 3 g (1 / 2) (1 / 3) :=
    polyFarkasDual_imp_polyFarkasPrimal hDual
  have hfeas_ex : ∃ x : Fin 3 → ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1, g t ≤ polyEval x (t : ℝ) ∧ polyEval x (t : ℝ) ≤ g t + 1 / 2 :=
    ⟨x₀, mem_polyEpsFeasibleSet_iff.mp hx₀_feas⟩
  have hnot_cl_lam := (polyApprox_consistent_iff_notMem_closure_lambda_add_ray
    3 g (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hfeas_ex
  have hnot_cl := (polyApprox_consistent_iff_notMem_closure_secondMomentCone
    3 g (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hfeas_ex
  have hcl_primal := (polyFarkas_iff_primalClosedness 3 g (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (1 / 3)).mp ⟨fun _ ↦ hDual, fun _ ↦ hPrimal⟩
  have hcl_dual := (polyFarkas_iff_dualClosedness (1 / 3) hfeas_ex).mp
    ⟨fun _ ↦ hDual, fun _ ↦ hPrimal⟩
  exact ⟨g, x₀, fun _ ↦ rfl, hx₀_feas, hx₀_obj, hPrimal, hDual, hnot_cl_lam, hnot_cl,
    hcl_primal, hcl_dual⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2503_04226
