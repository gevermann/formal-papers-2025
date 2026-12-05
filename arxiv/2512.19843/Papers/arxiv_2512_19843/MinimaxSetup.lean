module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Ketz, Adam McCloskey, Jan Scherer,
   "Numerical Analysis of Test Optimality", arXiv:2512.19843 (v1),
   https://arxiv.org/abs/2512.19843v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Papers.arxiv_2512_19843.TestingDefs

/-!
# Discretized Simplex, Minimax / Maximin Objectives, and Solution Sets (`arXiv:2512.19843v1`)

This module formalizes Sections 3.2–3.3 and Appendix A.1 (`(5)`, `(6)`, `(13)`) of Ketz, McCloskey,
and Scherer (2025), *"Numerical Analysis of Test Optimality"*: the unit simplex $\Delta_{M}$
bridged to `Optimization.stdSimplex (Fin M)`, discretized mixture densities $g_\omega$, discretized
weighted average power (`discreteWap`) and power-difference criteria (`discreteWapDiff`), equation
`(6)` (`sSup_discreteWapDiff_eq_sSup_discreteWap_sub`), the maximin objective `minPowerDiff`,
equation `(13)` (`minPowerDiff_eq_sInf_discreteWapDiff`), the outer-loop minimax objective
`outerObj`, and the optimal solution sets `maximinTestSet` ($\Phi^*$) and `minimaxWeightSet`
($\Delta_{M_1}^*$).

## Main declarations

- `Papers.arxiv_2512_19843.unitSimplex`, `Papers.arxiv_2512_19843.toEuclideanSimplex`,
  `Papers.arxiv_2512_19843.mem_optimizationStdSimplex_iff`: unit simplex $\Delta_M$ and canonical
  bridge to `Optimization.stdSimplex (Fin M)`.
- `Papers.arxiv_2512_19843.discreteMixDensity`, `Papers.arxiv_2512_19843.discreteWap`,
  `Papers.arxiv_2512_19843.discreteWapDiff`,
  `Papers.arxiv_2512_19843.sSup_discreteWapDiff_eq_sSup_discreteWap_sub`.
- `Papers.arxiv_2512_19843.minPowerDiff`,
  `Papers.arxiv_2512_19843.minPowerDiff_eq_sInf_discreteWapDiff`,
  `Papers.arxiv_2512_19843.sSup_minPowerDiff_nonneg`.
- `Papers.arxiv_2512_19843.outerObj`, `Papers.arxiv_2512_19843.maximinTestSet`,
  `Papers.arxiv_2512_19843.minimaxWeightSet`.

## Source correspondence

- Section 3.2 (`\eqref{eq:discrete power optimization}`, `\eqref{eq:discrete WAP-max}`,
  lines 360–369): `unitSimplex`, `discreteMixDensity`, `discreteWap`, `discreteWapDiff`,
  `sSup_discreteWapDiff_eq_sSup_discreteWap_sub`.
- Section 3.3 (`\eqref{eq:maxmin problem}`, lines 373–394): `minPowerDiff`,
  `sSup_minPowerDiff_nonneg`, `outerObj`, `maximinTestSet`, `minimaxWeightSet`.
- Appendix A.1 (`\eqref{eq:min over j or simplex}`, lines 965–1000):
  `minPowerDiff_eq_sInf_discreteWapDiff`.

## Formalization Notes

None.
-/

public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2512_19843

/-! ### Discretized Unit Simplex $\Delta_M$ and Bridge to `Optimization.stdSimplex` -/

/-- The $M$-dimensional unit simplex
$\Delta_M = \{\omega \in \mathbb{R}^M : (\forall j,\, \omega_j \ge 0) \wedge
\sum_{j=1}^M \omega_j = 1\}$. -/
def unitSimplex (M : ℕ) : Set (Fin M → ℝ) :=
  {ω | (∀ j, 0 ≤ ω j) ∧ ∑ j, ω j = 1}

theorem unitSimplex_def (M : ℕ) :
    unitSimplex M = {ω | (∀ j, 0 ≤ ω j) ∧ ∑ j, ω j = 1} := by rfl

@[simp, grind =]
theorem mem_unitSimplex_iff {M : ℕ} {ω : Fin M → ℝ} :
    ω ∈ unitSimplex M ↔ (∀ j, 0 ≤ ω j) ∧ ∑ j, ω j = 1 := by rfl

/-- Canonical embedding of `Fin M → ℝ` into `EuclideanSpace ℝ (Fin M)` for interfacing with
`Optimization.stdSimplex` and `Optimization.projSimplex`. -/
def toEuclideanSimplex (M : ℕ) (ω : Fin M → ℝ) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 ω

theorem toEuclideanSimplex_def (M : ℕ) (ω : Fin M → ℝ) :
    toEuclideanSimplex M ω = WithLp.toLp 2 ω := by rfl

@[simp, grind =]
theorem toEuclideanSimplex_apply {M : ℕ} (ω : Fin M → ℝ) (j : Fin M) :
    toEuclideanSimplex M ω j = ω j := by rfl

@[simp, grind =]
theorem ofLp_toEuclideanSimplex {M : ℕ} (ω : Fin M → ℝ) :
    WithLp.ofLp (toEuclideanSimplex M ω) = ω := by rfl

/-- Bridge identifying `unitSimplex M` with `Optimization.stdSimplex (Fin M)`. -/
theorem mem_optimizationStdSimplex_iff {M : ℕ} {ω : Fin M → ℝ} :
    toEuclideanSimplex M ω ∈ Optimization.stdSimplex (Fin M) ↔ ω ∈ unitSimplex M := by
  simp [Optimization.mem_stdSimplex_iff, mem_unitSimplex_iff]

/-- Converse bridge identifying an element of `Optimization.stdSimplex (Fin M)` with
`unitSimplex M` on its underlying coordinate function. -/
theorem ofLp_mem_unitSimplex_iff {M : ℕ} {ω : EuclideanSpace ℝ (Fin M)} :
    WithLp.ofLp ω ∈ unitSimplex M ↔ ω ∈ Optimization.stdSimplex (Fin M) := by
  simp [Optimization.mem_stdSimplex_iff, mem_unitSimplex_iff]

/-- The unit simplex $\Delta_M$ is convex. -/
theorem convex_unitSimplex (M : ℕ) : Convex ℝ (unitSimplex M) := by
  intro ω₁ hω₁ ω₂ hω₂ a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hω₁.1 j)) (mul_nonneg hb (hω₂.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hω₁.2, hω₂.2, mul_one, hab]

/-- The unit simplex $\Delta_M$ is closed. -/
theorem isClosed_unitSimplex (M : ℕ) : IsClosed (unitSimplex M) := by
  have heq : unitSimplex M =
      (⋂ j : Fin M, {ω : Fin M → ℝ | 0 ≤ ω j}) ∩ {ω : Fin M → ℝ | ∑ j, ω j = 1} := by
    ext ω; simp [mem_unitSimplex_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))
    (isClosed_eq (by fun_prop) continuous_const)

/-- The unit simplex $\Delta_M$ is compact. -/
theorem isCompact_unitSimplex (M : ℕ) : IsCompact (unitSimplex M) := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hpi.of_isClosed_subset (isClosed_unitSimplex M) fun ω hω j _ ↦ ⟨hω.1 j, ?_⟩
  rw [← hω.2]
  exact Finset.single_le_sum (fun i _ ↦ hω.1 i) (Finset.mem_univ j)

/-- Every canonical basis vector $e_j$ belongs to the unit simplex $\Delta_M$. -/
theorem basisVec_mem_unitSimplex {M : ℕ} (j : Fin M) :
    Pi.single j (1 : ℝ) ∈ unitSimplex M := by
  refine ⟨fun i ↦ ?_, by simp⟩
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- When $M > 0$, the unit simplex $\Delta_M$ is nonempty. -/
theorem nonempty_unitSimplex (M : ℕ) [NeZero M] : (unitSimplex M).Nonempty :=
  ⟨Pi.single 0 1, basisVec_mem_unitSimplex 0⟩

/-! ### Discretized Mixture Densities, WAP, and Equation (6) -/

/-- The finite mixture density $g_\omega(y) = \sum_{j=1}^M \omega_j f_{\theta_j}(y)$ associated
with support points $\theta : \mathrm{Fin}\, M \to \Theta$ and weights
$\omega : \mathrm{Fin}\, M \to \mathbb{R}$. -/
def discreteMixDensity {Y Θ : Type*} {M : ℕ} (f : Θ → Y → ℝ)
    (θ : Fin M → Θ) (ω : Fin M → ℝ) (y : Y) : ℝ :=
  ∑ j, ω j * f (θ j) y

theorem discreteMixDensity_def {Y Θ : Type*} {M : ℕ} (f : Θ → Y → ℝ)
    (θ : Fin M → Θ) (ω : Fin M → ℝ) (y : Y) :
    discreteMixDensity f θ ω y = ∑ j, ω j * f (θ j) y := by rfl

@[simp, grind =]
theorem discreteMixDensity_apply {Y Θ : Type*} {M : ℕ} (f : Θ → Y → ℝ)
    (θ : Fin M → Θ) (ω : Fin M → ℝ) (y : Y) :
    discreteMixDensity f θ ω y = ∑ j, ω j * f (θ j) y := by rfl

/-- If each component density $f_{\theta_j}$ is measurable, the discrete mixture density is
measurable. -/
theorem measurable_discreteMixDensity {Y Θ : Type*} [MeasurableSpace Y] {M : ℕ}
    {f : Θ → Y → ℝ} {θ : Fin M → Θ} (ω : Fin M → ℝ)
    (hf : ∀ j, Measurable (f (θ j))) :
    Measurable (discreteMixDensity f θ ω) := by
  have heq : discreteMixDensity f θ ω = fun y ↦ ∑ j, ω j * f (θ j) y := by
    ext y; exact discreteMixDensity_apply f θ ω y
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (hf j).const_mul (ω j)

/-- If each component density $f_{\theta_j}$ is $\nu$-integrable, the discrete mixture density is
$\nu$-integrable. -/
theorem integrable_discreteMixDensity {Y Θ : Type*} [MeasurableSpace Y] {M : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ : Fin M → Θ} (ω : Fin M → ℝ)
    (hf : ∀ j, Integrable (f (θ j)) ν) :
    Integrable (discreteMixDensity f θ ω) ν := by
  have heq : discreteMixDensity f θ ω = fun y ↦ ∑ j, ω j * f (θ j) y := by
    ext y; exact discreteMixDensity_apply f θ ω y
  rw [heq]
  exact integrable_finsetSum Finset.univ fun j _ ↦ (hf j).const_mul (ω j)

/-- The discretized weighted average power
$\sum_{j=1}^{M_1} \omega_j \int \varphi(y) f_{\theta_{1,j}}(y) \, d\nu(y)$ over finite alternative
support points $\bar{\Theta}_1 = (\theta_{1,1}, \dots, \theta_{1,M_1})$. -/
def discreteWap {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₁ : Fin M₁ → Θ) (ω : Fin M₁ → ℝ) (φ : Y → ℝ) : ℝ :=
  ∑ j, ω j * rejectionProb ν f φ (θ₁ j)

theorem discreteWap_def {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₁ : Fin M₁ → Θ) (ω : Fin M₁ → ℝ) (φ : Y → ℝ) :
    discreteWap ν f θ₁ ω φ = ∑ j, ω j * rejectionProb ν f φ (θ₁ j) := by rfl

/-- For $\varphi \in \Phi$ and $\nu$-integrable component densities $f_{\theta_{1,j}}$, the
discretized WAP equals the integral of $\varphi$ against the discrete mixture density. -/
theorem discreteWap_eq_integral_discreteMixDensity {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ₁ : Fin M₁ → Θ} (ω : Fin M₁ → ℝ) {φ : Y → ℝ}
    (hφ : φ ∈ testSet Y) (hf : ∀ j, Integrable (f (θ₁ j)) ν) :
    discreteWap ν f θ₁ ω φ = ∫ y, φ y * discreteMixDensity f θ₁ ω y ∂ν := by
  simp only [discreteWap_def, rejectionProb_def, discreteMixDensity_apply, Finset.mul_sum]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin M₁)),
      Integrable (fun y ↦ ω j * (φ y * f (θ₁ j) y)) ν :=
    fun j _ ↦ (integrable_mul_of_mem_testSet hφ (hf j)).const_mul (ω j)
  have hfun : (fun y ↦ ∑ j, φ y * (ω j * f (θ₁ j) y)) =
      (fun y ↦ ∑ j, ω j * (φ y * f (θ₁ j) y)) := by
    ext y; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, integral_finsetSum Finset.univ hint]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm

/-- The discretized weighted average power difference
$\sum_{j=1}^{M_1} \omega_j \int (\varphi - \varphi_{ah}) f_{\theta_{1,j}} \, d\nu$ from equation
`(5)` (`\eqref{eq:discrete power optimization}`, line 362). -/
def discreteWapDiff {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah : Y → ℝ) (ω : Fin M₁ → ℝ) (φ : Y → ℝ) : ℝ :=
  ∑ j, ω j * powerDiff ν f φ_ah φ (θ₁ j)

theorem discreteWapDiff_def {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah : Y → ℝ) (ω : Fin M₁ → ℝ) (φ : Y → ℝ) :
    discreteWapDiff ν f θ₁ φ_ah ω φ = ∑ j, ω j * powerDiff ν f φ_ah φ (θ₁ j) := by rfl

/-- For $\varphi_{ah}, \varphi \in \Phi$ and $\nu$-integrable component densities
$f_{\theta_{1,j}}$, the discretized WAP difference equals the difference of discretized WAPs. -/
theorem discreteWapDiff_eq_discreteWap_sub {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ₁ : Fin M₁ → Θ} {φ_ah φ : Y → ℝ} (ω : Fin M₁ → ℝ)
    (hφ_ah : φ_ah ∈ testSet Y) (hφ : φ ∈ testSet Y) (hf : ∀ j, Integrable (f (θ₁ j)) ν) :
    discreteWapDiff ν f θ₁ φ_ah ω φ =
      discreteWap ν f θ₁ ω φ - discreteWap ν f θ₁ ω φ_ah := by
  simp only [discreteWapDiff_def, discreteWap_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [powerDiff_eq_rejectionProb_sub hφ_ah hφ (hf j), mul_sub]

/-- For $\varphi_{ah}, \varphi \in \Phi$ and $\nu$-integrable component densities
$f_{\theta_{1,j}}$, the discretized WAP difference equals
$\int (\varphi - \varphi_{ah}) g_\omega \, d\nu$. -/
theorem discreteWapDiff_eq_integral_discreteMixDensity {Y Θ : Type*} [MeasurableSpace Y]
    {M₁ : ℕ} {ν : Measure Y} {f : Θ → Y → ℝ} {θ₁ : Fin M₁ → Θ} {φ_ah φ : Y → ℝ}
    (ω : Fin M₁ → ℝ) (hφ_ah : φ_ah ∈ testSet Y) (hφ : φ ∈ testSet Y)
    (hf : ∀ j, Integrable (f (θ₁ j)) ν) :
    discreteWapDiff ν f θ₁ φ_ah ω φ =
      ∫ y, (φ y - φ_ah y) * discreteMixDensity f θ₁ ω y ∂ν := by
  rw [discreteWapDiff_eq_discreteWap_sub ω hφ_ah hφ hf,
    discreteWap_eq_integral_discreteMixDensity ω hφ hf,
    discreteWap_eq_integral_discreteMixDensity ω hφ_ah hf]
  have hmix_int : Integrable (discreteMixDensity f θ₁ ω) ν :=
    integrable_discreteMixDensity ω hf
  have hint₁ := integrable_mul_of_mem_testSet hφ hmix_int
  have hint₂ := integrable_mul_of_mem_testSet hφ_ah hmix_int
  simp only [sub_mul]
  exact (integral_sub hint₁ hint₂).symm

/-- Equation `(6)` (`\eqref{eq:discrete WAP-max}`, line 366): the supremum of the discretized WAP
difference over $\Phi_\alpha$ equals the supremum of the discretized WAP minus the discretized WAP
of $\varphi_{ah}$. -/
theorem sSup_discreteWapDiff_eq_sSup_discreteWap_sub {Y Θ : Type*} [MeasurableSpace Y]
    {M₁ : ℕ} {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {θ₁ : Fin M₁ → Θ}
    {φ_ah : Y → ℝ} (ω : Fin M₁ → ℝ) (hα : 0 ≤ α) (hφ_ah : φ_ah ∈ testSet Y)
    (hf_int : ∀ j, Integrable (f (θ₁ j)) ν) :
    sSup (discreteWapDiff ν f θ₁ φ_ah ω '' levelTestSet ν f Θ₀ α) =
      sSup (discreteWap ν f θ₁ ω '' levelTestSet ν f Θ₀ α) -
        discreteWap ν f θ₁ ω φ_ah := by
  have himage : discreteWapDiff ν f θ₁ φ_ah ω '' levelTestSet ν f Θ₀ α =
      (fun x ↦ x - discreteWap ν f θ₁ ω φ_ah) ''
        (discreteWap ν f θ₁ ω '' levelTestSet ν f Θ₀ α) := by
    ext z
    simp only [mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨φ, hφ, hz⟩ ↦ ⟨φ, hφ, ?_⟩, fun ⟨φ, hφ, hz⟩ ↦ ⟨φ, hφ, ?_⟩⟩
    · rw [← hz, discreteWapDiff_eq_discreteWap_sub ω hφ_ah (mem_levelTestSet_iff.mp hφ).1 hf_int]
    · rw [← hz, discreteWapDiff_eq_discreteWap_sub ω hφ_ah (mem_levelTestSet_iff.mp hφ).1 hf_int]
  rw [himage]
  set S := discreteWap ν f θ₁ ω '' levelTestSet ν f Θ₀ α
  set c := discreteWap ν f θ₁ ω φ_ah
  have hS_ne : S.Nonempty := (nonempty_levelTestSet ν f Θ₀ hα).image _
  have hS_bdd : BddAbove S := by
    refine ⟨∑ j, |ω j| * ∫ y, |f (θ₁ j) y| ∂ν, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    rw [discreteWap_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle_abs : ω j * rejectionProb ν f φ (θ₁ j) ≤ |ω j| * |rejectionProb ν f φ (θ₁ j)| := by
      rw [← abs_mul]; exact le_abs_self _
    refine hle_abs.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [rejectionProb_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono
      (integrable_mul_of_mem_testSet (mem_levelTestSet_iff.mp hφ).1 (hf_int j)).norm
      (hf_int j).norm ?_
    intro y
    simp only [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [← Real.norm_eq_abs]
    exact norm_le_one_of_mem_testSet (mem_levelTestSet_iff.mp hφ).1 y
  have hSc_bdd : BddAbove ((fun x ↦ x - c) '' S) := by
    refine ⟨sSup S - c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact sub_le_sub_right (le_csSup hS_bdd hx) c
  refine le_antisymm (csSup_le (hS_ne.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact sub_le_sub_right (le_csSup hS_bdd hx) c
  · rw [sub_le_iff_le_add]
    refine csSup_le hS_ne fun x hx ↦ ?_
    have hle : x - c ≤ sSup ((fun x ↦ x - c) '' S) := le_csSup hSc_bdd ⟨x, hx, rfl⟩
    linarith

/-! ### Maximin Power Difference, Equation (13), and Solution Sets -/

/-- The minimum power difference
$\min_{j=1,\dots,M_1} \int (\varphi - \varphi_{ah}) f_{\theta_{1,j}} \, d\nu$ over the finite set of
alternative support points $\bar{\Theta}_1$ (`\eqref{eq:maxmin problem}`, line 378). -/
def minPowerDiff {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    (ν : Measure Y) (f : Θ → Y → ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah φ : Y → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ powerDiff ν f φ_ah φ (θ₁ j)

theorem minPowerDiff_def {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    (ν : Measure Y) (f : Θ → Y → ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah φ : Y → ℝ) :
    minPowerDiff ν f θ₁ φ_ah φ =
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ powerDiff ν f φ_ah φ (θ₁ j) := by rfl

@[simp, grind =]
theorem minPowerDiff_self {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    (ν : Measure Y) (f : Θ → Y → ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah : Y → ℝ) :
    minPowerDiff ν f θ₁ φ_ah φ_ah = 0 := by
  simp [minPowerDiff_def]

/-- The minimum power difference over $\bar{\Theta}_1$ is bounded above by the power difference at
each support point $\theta_{1,j}$. -/
theorem minPowerDiff_le {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    (ν : Measure Y) (f : Θ → Y → ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah φ : Y → ℝ) (j : Fin M₁) :
    minPowerDiff ν f θ₁ φ_ah φ ≤ powerDiff ν f φ_ah φ (θ₁ j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- A real number $c$ is bounded above by the minimum power difference if and only if it is bounded
above by the power difference at every support point $\theta_{1,j}$. -/
theorem le_minPowerDiff_iff {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ₁ : Fin M₁ → Θ} {φ_ah φ : Y → ℝ} {c : ℝ} :
    c ≤ minPowerDiff ν f θ₁ φ_ah φ ↔ ∀ j, c ≤ powerDiff ν f φ_ah φ (θ₁ j) := by
  rw [minPowerDiff_def, Finset.le_inf'_iff]; simp

/-- Equation `(13)` (`\eqref{eq:min over j or simplex}`, Appendix A.1, line 967): for any test
$\varphi$, the minimum power difference over support points $j = 1, \dots, M_1$ equals the infimum
of the discretized WAP difference over weights $\bar{\Omega} \in \Delta_{M_1}$. -/
theorem minPowerDiff_eq_sInf_discreteWapDiff {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ}
    [NeZero M₁] (ν : Measure Y) (f : Θ → Y → ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah φ : Y → ℝ) :
    minPowerDiff ν f θ₁ φ_ah φ =
      sInf ((fun ω ↦ discreteWapDiff ν f θ₁ φ_ah ω φ) '' unitSimplex M₁) := by
  have hle_all : ∀ ω ∈ unitSimplex M₁,
      minPowerDiff ν f θ₁ φ_ah φ ≤ discreteWapDiff ν f θ₁ φ_ah ω φ := by
    intro ω hω
    rw [discreteWapDiff_def]
    calc
      minPowerDiff ν f θ₁ φ_ah φ
          = (∑ j : Fin M₁, ω j) * minPowerDiff ν f θ₁ φ_ah φ := by rw [hω.2, one_mul]
      _ = ∑ j : Fin M₁, ω j * minPowerDiff ν f θ₁ φ_ah φ := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin M₁, ω j * powerDiff ν f φ_ah φ (θ₁ j) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (minPowerDiff_le ν f θ₁ φ_ah φ j) (hω.1 j)
  refine le_antisymm (le_csInf ((nonempty_unitSimplex M₁).image _) ?_) ?_
  · rintro _ ⟨ω, hω, rfl⟩; exact hle_all ω hω
  · obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ powerDiff ν f φ_ah φ (θ₁ j))
    rw [minPowerDiff_def, hj₀]
    have hbdd : BddBelow ((fun ω ↦ discreteWapDiff ν f θ₁ φ_ah ω φ) '' unitSimplex M₁) := by
      refine ⟨minPowerDiff ν f θ₁ φ_ah φ, ?_⟩
      rintro _ ⟨ω, hω, rfl⟩; exact hle_all ω hω
    have hsingle :
        discreteWapDiff ν f θ₁ φ_ah (Pi.single j₀ 1) φ = powerDiff ν f φ_ah φ (θ₁ j₀) := by
      rw [discreteWapDiff_def, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
    rw [← hsingle]
    exact csInf_le hbdd ⟨Pi.single j₀ 1, basisVec_mem_unitSimplex j₀, rfl⟩

/-- When the reference ad hoc test satisfies $\varphi_{ah} \in \Phi_\alpha$ and the support-point
densities are integrable, the maximin power difference value over $\Phi_\alpha$ is nonnegative
(Section 3.3, line 375). -/
theorem sSup_minPowerDiff_nonneg {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {θ₁ : Fin M₁ → Θ}
    {φ_ah : Y → ℝ} (hφ_ah : φ_ah ∈ levelTestSet ν f Θ₀ α)
    (hf_int : ∀ j, Integrable (f (θ₁ j)) ν) :
    0 ≤ sSup (minPowerDiff ν f θ₁ φ_ah '' levelTestSet ν f Θ₀ α) := by
  have hbdd : BddAbove (minPowerDiff ν f θ₁ φ_ah '' levelTestSet ν f Θ₀ α) := by
    refine ⟨2 * ∫ y, |f (θ₁ 0) y| ∂ν, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    refine (minPowerDiff_le ν f θ₁ φ_ah φ 0).trans ((le_abs_self _).trans ?_)
    rw [powerDiff_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint : Integrable (fun y ↦ (φ y - φ_ah y) * f (θ₁ 0) y) ν := by
      have hfun : (fun y ↦ (φ y - φ_ah y) * f (θ₁ 0) y) =
          (fun y ↦ φ y * f (θ₁ 0) y - φ_ah y * f (θ₁ 0) y) := by ext y; ring
      exact hfun ▸ (integrable_mul_of_mem_testSet (mem_levelTestSet_iff.mp hφ).1 (hf_int 0)).sub
        (integrable_mul_of_mem_testSet (mem_levelTestSet_iff.mp hφ_ah).1 (hf_int 0))
    rw [← integral_const_mul]
    refine integral_mono hint.norm ((hf_int 0).norm.const_mul 2) fun y ↦ ?_
    simp only [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := nonneg_of_mem_testSet (mem_levelTestSet_iff.mp hφ).1 y
    have h2 := le_one_of_mem_testSet (mem_levelTestSet_iff.mp hφ).1 y
    have h3 := nonneg_of_mem_testSet (mem_levelTestSet_iff.mp hφ_ah).1 y
    have h4 := le_one_of_mem_testSet (mem_levelTestSet_iff.mp hφ_ah).1 y
    rw [abs_le]; constructor <;> linarith
  exact le_csSup hbdd ⟨φ_ah, hφ_ah, minPowerDiff_self ν f θ₁ φ_ah⟩

/-- The outer-loop minimax objective function
$\phi(\bar{\Omega}) = \sup_{\varphi \in \Phi_\alpha} \sum_{j=1}^{M_1} \omega_j
\int (\varphi - \varphi_{ah}) f_{\theta_{1,j}} \, d\nu$ (Section 4.2, line 554 & Appendix A.1,
line 999). -/
def outerObj {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah : Y → ℝ)
    (ω : Fin M₁ → ℝ) : ℝ :=
  sSup (discreteWapDiff ν f θ₁ φ_ah ω '' levelTestSet ν f Θ₀ α)

theorem outerObj_def {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah : Y → ℝ)
    (ω : Fin M₁ → ℝ) :
    outerObj ν f Θ₀ α θ₁ φ_ah ω =
      sSup (discreteWapDiff ν f θ₁ φ_ah ω '' levelTestSet ν f Θ₀ α) := by rfl

/-- The set $\Phi^*$ of maximin optimal level-$\alpha$ tests solving
$\max_{\varphi \in \Phi_\alpha} \min_{j=1,\dots,M_1} \int (\varphi - \varphi_{ah})
f_{\theta_{1,j}} \, d\nu$ (Section 3.3, line 387). -/
def maximinTestSet {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah : Y → ℝ) :
    Set (Y → ℝ) :=
  {φ ∈ levelTestSet ν f Θ₀ α |
    minPowerDiff ν f θ₁ φ_ah φ = sSup (minPowerDiff ν f θ₁ φ_ah '' levelTestSet ν f Θ₀ α)}

theorem maximinTestSet_def {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    (ν : Measure Y) (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (θ₁ : Fin M₁ → Θ)
    (φ_ah : Y → ℝ) :
    maximinTestSet ν f Θ₀ α θ₁ φ_ah =
      {φ ∈ levelTestSet ν f Θ₀ α |
        minPowerDiff ν f θ₁ φ_ah φ =
          sSup (minPowerDiff ν f θ₁ φ_ah '' levelTestSet ν f Θ₀ α)} := by rfl

@[simp, grind =]
theorem mem_maximinTestSet_iff {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {θ₁ : Fin M₁ → Θ}
    {φ_ah φ : Y → ℝ} :
    φ ∈ maximinTestSet ν f Θ₀ α θ₁ φ_ah ↔
      φ ∈ levelTestSet ν f Θ₀ α ∧
        minPowerDiff ν f θ₁ φ_ah φ =
          sSup (minPowerDiff ν f θ₁ φ_ah '' levelTestSet ν f Θ₀ α) := by rfl

/-- The set $\Delta_{M_1}^*$ of minimax optimal weight vectors solving
$\min_{\bar{\Omega} \in \Delta_{M_1}} \sup_{\varphi \in \Phi_\alpha} \sum_{j=1}^{M_1} \omega_j
\int (\varphi - \varphi_{ah}) f_{\theta_{1,j}} \, d\nu$ (Section 3.3, line 391). -/
def minimaxWeightSet {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah : Y → ℝ) :
    Set (Fin M₁ → ℝ) :=
  {ω ∈ unitSimplex M₁ |
    outerObj ν f Θ₀ α θ₁ φ_ah ω = sInf (outerObj ν f Θ₀ α θ₁ φ_ah '' unitSimplex M₁)}

theorem minimaxWeightSet_def {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah : Y → ℝ) :
    minimaxWeightSet ν f Θ₀ α θ₁ φ_ah =
      {ω ∈ unitSimplex M₁ |
        outerObj ν f Θ₀ α θ₁ φ_ah ω =
          sInf (outerObj ν f Θ₀ α θ₁ φ_ah '' unitSimplex M₁)} := by rfl

@[simp, grind =]
theorem mem_minimaxWeightSet_iff {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {θ₁ : Fin M₁ → Θ}
    {φ_ah : Y → ℝ} {ω : Fin M₁ → ℝ} :
    ω ∈ minimaxWeightSet ν f Θ₀ α θ₁ φ_ah ↔
      ω ∈ unitSimplex M₁ ∧
        outerObj ν f Θ₀ α θ₁ φ_ah ω =
          sInf (outerObj ν f Θ₀ α θ₁ φ_ah '' unitSimplex M₁) := by rfl

end Papers.arxiv_2512_19843
