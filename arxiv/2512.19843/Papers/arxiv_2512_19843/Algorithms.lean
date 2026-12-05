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

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Probability.Decision.WeakStarCompact
public import Papers.arxiv_2512_19843.MinimaxSetup

/-!
# Numerical Implementation, Subdifferential Bounds, and Convergence (`arXiv:2512.19843v1`)

Formalizes Sections 4.1–4.3, Section 5, and Appendix A.2 (Lemmas 4–5) of Ketz, McCloskey, and
Scherer (2025), *"Numerical Analysis of Test Optimality"*: inner-loop Lagrangian/KKT test and
Proposition 1 (`NP_thm_KKT_form`), orthogonal projections and normalized updates, Section 4.3
switching tests and thresholds, Lemmas 4–5 (`dual_subdiff`, `outer_loop_subdiff`), and Theorems 3–4
(`EMW_convergence`, `outer_loop_convergence`). See `Papers/arxiv_2512_19843/Counterexamples.lean`
and `README.md#formalization-notes` for verified discrepancies at lines 538, 584, and 1363 of
`TestOpt.tex`.
-/

public noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2512_19843

/-! ### Section 4.1: Inner-Loop Lagrangian and Proposition 1 (`NP_thm_KKT_form`) -/

/-- Inner-loop Lagrangian $L(\widetilde\Lambda, \varphi)$. -/
def innerLagrangian {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α : ℝ) (lam : Fin M₀ → ℝ)
    (φ : Y → ℝ) : ℝ :=
  ∫ y, φ y * g y ∂ν - ∑ i : Fin M₀, lam i * (rejectionProb ν f φ (θ₀ i) - α)

theorem innerLagrangian_def {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α : ℝ) (lam : Fin M₀ → ℝ) (φ : Y → ℝ) :
    innerLagrangian ν f θ₀ g α lam φ =
      ∫ y, φ y * g y ∂ν - ∑ i : Fin M₀, lam i * (rejectionProb ν f φ (θ₀ i) - α) := by rfl

/-- KKT optimal test $\tilde\varphi_{\widetilde\Lambda}(y) =
\mathbf{1}\{g(y) \ge \sum_{i=1}^{M_0} \tilde\lambda_i f_{\tilde\theta_i}(y)\}$. -/
def kktInnerTest {Y Θ : Type*} {M₀ : ℕ} (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ)
    (lam : Fin M₀ → ℝ) (y : Y) : ℝ :=
  if ∑ i : Fin M₀, lam i * f (θ₀ i) y ≤ g y then (1 : ℝ) else 0

theorem kktInnerTest_def {Y Θ : Type*} {M₀ : ℕ} (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ)
    (lam : Fin M₀ → ℝ) (y : Y) : kktInnerTest f θ₀ g lam y =
      if ∑ i : Fin M₀, lam i * f (θ₀ i) y ≤ g y then 1 else 0 := by rfl

@[simp, grind =] theorem kktInnerTest_apply {Y Θ : Type*} {M₀ : ℕ} (f : Θ → Y → ℝ)
    (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (lam : Fin M₀ → ℝ) (y : Y) : kktInnerTest f θ₀ g lam y =
      if ∑ i : Fin M₀, lam i * f (θ₀ i) y ≤ g y then 1 else 0 := by rfl

/-- Reformulated dual objective $\tilde\phi(\widetilde\Lambda) =
L(\widetilde\Lambda, \tilde\varphi_{\widetilde\Lambda})$. -/
def dualObj {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y) (f : Θ → Y → ℝ)
    (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α : ℝ) (lam : Fin M₀ → ℝ) : ℝ :=
  innerLagrangian ν f θ₀ g α lam (kktInnerTest f θ₀ g lam)

theorem dualObj_def {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y) (f : Θ → Y → ℝ)
    (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α : ℝ) (lam : Fin M₀ → ℝ) : dualObj ν f θ₀ g α lam =
      innerLagrangian ν f θ₀ g α lam (kktInnerTest f θ₀ g lam) := by rfl

/-- Measurability of `g` and `f (θ₀ i)` places `kktInnerTest` in `testSet Y`. -/
theorem kktInnerTest_mem_testSet {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} {f : Θ → Y → ℝ}
    {θ₀ : Fin M₀ → Θ} {g : Y → ℝ} (lam : Fin M₀ → ℝ) (hg : Measurable g)
    (hf : ∀ i, Measurable (f (θ₀ i))) : kktInnerTest f θ₀ g lam ∈ testSet Y := by
  rw [mem_testSet_iff]; refine ⟨?_, fun y ↦ ?_⟩
  · have hsum := Finset.measurable_sum Finset.univ fun i _ ↦ (hf i).const_mul (lam i)
    simpa only [funext (kktInnerTest_apply f θ₀ g lam)] using
      Measurable.ite (measurableSet_le hsum hg) measurable_const measurable_const
  · simp only [kktInnerTest_apply]; split_ifs <;> constructor <;> norm_num

/-- Integrand rearrangement for `innerLagrangian` (proof of Proposition 1). -/
theorem innerLagrangian_eq_integral_sub_add {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {g : Y → ℝ} {α : ℝ} (lam : Fin M₀ → ℝ)
    {φ : Y → ℝ} (hφ : φ ∈ testSet Y) (hg_int : Integrable g ν)
    (hf_int : ∀ i, Integrable (f (θ₀ i)) ν) : innerLagrangian ν f θ₀ g α lam φ =
      ∫ y, φ y * (g y - ∑ i : Fin M₀, lam i * f (θ₀ i) y) ∂ν + α * ∑ i : Fin M₀, lam i := by
  have hfi : ∀ i ∈ (Finset.univ : Finset (Fin M₀)),
      Integrable (fun y ↦ lam i * (φ y * f (θ₀ i) y)) ν :=
    fun i _ ↦ (integrable_mul_of_mem_testSet hφ (hf_int i)).const_mul (lam i)
  have hfun : (fun y ↦ φ y * (g y - ∑ i : Fin M₀, lam i * f (θ₀ i) y)) =
      (fun y ↦ φ y * g y - ∑ i : Fin M₀, lam i * (φ y * f (θ₀ i) y)) := by
    ext y; rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, integral_sub (integrable_mul_of_mem_testSet hφ hg_int)
      (integrable_finsetSum Finset.univ hfi), integral_finsetSum Finset.univ hfi]
  simp only [integral_const_mul, innerLagrangian_def, rejectionProb_def, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

/-- **Proposition 1 (`NP_thm_KKT_form`)**: `kktInnerTest` maximizes `innerLagrangian` over
`testSet Y`. -/
theorem innerLagrangian_le_kktInnerTest {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {g : Y → ℝ} (α : ℝ)
    (lam : Fin M₀ → ℝ) {φ : Y → ℝ} (hφ : φ ∈ testSet Y) (hg_meas : Measurable g)
    (hg_int : Integrable g ν) (hf_meas : ∀ i, Measurable (f (θ₀ i)))
    (hf_int : ∀ i, Integrable (f (θ₀ i)) ν) : innerLagrangian ν f θ₀ g α lam φ ≤
      innerLagrangian ν f θ₀ g α lam (kktInnerTest f θ₀ g lam) := by
  have hkkt := kktInnerTest_mem_testSet lam hg_meas hf_meas
  rw [innerLagrangian_eq_integral_sub_add lam hφ hg_int hf_int,
    innerLagrangian_eq_integral_sub_add lam hkkt hg_int hf_int]
  have hd : Integrable (fun y ↦ g y - ∑ i : Fin M₀, lam i * f (θ₀ i) y) ν :=
    hg_int.sub (integrable_finsetSum Finset.univ fun i _ ↦ (hf_int i).const_mul (lam i))
  have hm := integral_mono (integrable_mul_of_mem_testSet hφ hd)
    (integrable_mul_of_mem_testSet hkkt hd) fun y ↦ by
    have hy := mem_Icc_of_mem_testSet hφ y
    have hpt : 0 ≤ (kktInnerTest f θ₀ g lam y - φ y) *
        (g y - ∑ i : Fin M₀, lam i * f (θ₀ i) y) := by
      simp only [kktInnerTest_apply]; split_ifs with hle
      · exact mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hle)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hy.1])
          (sub_nonpos.mpr (not_le.mp hle).le)
    linarith
  linarith

/-- `dualObj` equals the supremum of `innerLagrangian` over `testSet Y`. -/
theorem dualObj_eq_sSup_innerLagrangian {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {g : Y → ℝ} (α : ℝ)
    (lam : Fin M₀ → ℝ) (hg_meas : Measurable g) (hg_int : Integrable g ν)
    (hf_meas : ∀ i, Measurable (f (θ₀ i))) (hf_int : ∀ i, Integrable (f (θ₀ i)) ν) :
    dualObj ν f θ₀ g α lam = sSup (innerLagrangian ν f θ₀ g α lam '' testSet Y) := by
  have hle : ∀ y ∈ innerLagrangian ν f θ₀ g α lam '' testSet Y, y ≤ dualObj ν f θ₀ g α lam := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact innerLagrangian_le_kktInnerTest α lam hφ hg_meas hg_int hf_meas hf_int
  exact le_antisymm (le_csSup ⟨_, hle⟩ ⟨_, kktInnerTest_mem_testSet lam hg_meas hf_meas, rfl⟩)
    (csSup_le ((nonempty_testSet Y).image _) hle)

/-- Normalized nonnegative multipliers with strictly positive sum belong to `unitSimplex M₀`. -/
theorem div_sum_mem_unitSimplex {M₀ : ℕ} {lam : Fin M₀ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hcv : 0 < ∑ i : Fin M₀, lam i) : (fun i ↦ lam i / ∑ j : Fin M₀, lam j) ∈ unitSimplex M₀ :=
  mem_unitSimplex_iff.mpr ⟨fun i ↦ div_nonneg (hlam i) hcv.le,
    by rw [← Finset.sum_div, div_self hcv.ne']⟩

/-- Conversion from `kktInnerTest` to `npDensityTest` (`TestOpt.tex:547`). -/
theorem kktInnerTest_eq_npDensityTest {Y Θ : Type*} {M₀ : ℕ} (f : Θ → Y → ℝ)
    (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) {lam : Fin M₀ → ℝ} (hcv : ∑ i : Fin M₀, lam i ≠ 0) (y : Y) :
    let cv : ℝ := ∑ i : Fin M₀, lam i
    kktInnerTest f θ₀ g lam y =
      npDensityTest g (discreteMixDensity f θ₀ (fun i ↦ lam i / cv)) cv 1 y := by
  intro cv
  have hmix : cv * discreteMixDensity f θ₀ (fun i ↦ lam i / cv) y =
      ∑ i : Fin M₀, lam i * f (θ₀ i) y := by
    simp only [discreteMixDensity_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [cv]; field_simp [hcv]
  simp only [kktInnerTest_apply, npDensityTest_apply, hmix]
  rcases lt_trichotomy (∑ i : Fin M₀, lam i * f (θ₀ i) y) (g y) with hlt | heq | hgt
  · simp [hlt.le, hlt]
  · simp [heq]
  · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne]

/-- Weak duality: for `lam ≥ 0`, any `φ ∈ testSet Y` with size `≤ α` on `θ₀` has power
`≤ dualObj`. -/
theorem integral_mul_le_dualObj_of_forall_le {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {g : Y → ℝ} {α : ℝ}
    {lam : Fin M₀ → ℝ} (hlam : ∀ i, 0 ≤ lam i) {φ : Y → ℝ} (hφ : φ ∈ testSet Y)
    (hsize : ∀ i, rejectionProb ν f φ (θ₀ i) ≤ α) (hg_meas : Measurable g)
    (hg_int : Integrable g ν) (hf_meas : ∀ i, Measurable (f (θ₀ i)))
    (hf_int : ∀ i, Integrable (f (θ₀ i)) ν) : ∫ y, φ y * g y ∂ν ≤ dualObj ν f θ₀ g α lam := by
  have hnp : ∑ i : Fin M₀, lam i * (rejectionProb ν f φ (θ₀ i) - α) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (sub_nonpos.mpr (hsize i))
  have hlag : ∫ y, φ y * g y ∂ν ≤ innerLagrangian ν f θ₀ g α lam φ := by
    rw [innerLagrangian_def]; linarith
  exact hlag.trans (innerLagrangian_le_kktInnerTest α lam hφ hg_meas hg_int hf_meas hf_int)

/-- Gap identity between `dualObj` and the power of `kktInnerTest` (`TestOpt.tex:547`). -/
theorem dualObj_sub_integral_kktInnerTest_eq {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    (ν : Measure Y) (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α : ℝ) (lam : Fin M₀ → ℝ) :
    dualObj ν f θ₀ g α lam - ∫ y, kktInnerTest f θ₀ g lam y * g y ∂ν =
      ∑ i : Fin M₀, lam i * (α - rejectionProb ν f (kktInnerTest f θ₀ g lam) (θ₀ i)) := by
  rw [dualObj_def, innerLagrangian_def, sub_sub_cancel_left, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Sections 4.1–4.2: Projections, Subgradients, and Normalized Update Steps -/

private lemma metricProj_properCone_nonnegOrthant_eq_proj {M : ℕ}
    (x : EuclideanSpace ℝ (Fin M)) :
    Optimization.metricProj (ProperCone.nonnegOrthant (Fin M) : Set (EuclideanSpace ℝ (Fin M)))
      x = (ProperCone.nonnegOrthant (Fin M)).proj x := by
  refine (Optimization.eq_metricProj_iff
    (Ω := (ProperCone.nonnegOrthant (Fin M) : Set (EuclideanSpace ℝ (Fin M))))
    ⟨0, (ProperCone.nonnegOrthant (Fin M)).zero_mem⟩
    (ProperCone.nonnegOrthant (Fin M)).isClosed (ProperCone.nonnegOrthant (Fin M)).convex).mpr
    ⟨(ProperCone.nonnegOrthant (Fin M)).proj_mem x, fun y hy ↦
      ProperCone.inner_sub_proj_le_zero hy⟩ |>.symm

/-- Metric projection onto `Optimization.stdSimplex (Fin M)` equals `Optimization.projSimplex`. -/
theorem metricProj_stdSimplex {M : ℕ} [NeZero M] (x : EuclideanSpace ℝ (Fin M)) :
    Optimization.metricProj (Optimization.stdSimplex (Fin M)) x = Optimization.projSimplex x := by
  symm; rw [Optimization.eq_metricProj_iff Optimization.stdSimplex_nonempty
    Optimization.isClosed_stdSimplex Optimization.convex_stdSimplex]
  exact Optimization.eq_projSimplex_iff.mp rfl

/-- Inner-loop residual $\tau_i(\varphi) = \int \varphi f_{\tilde\theta_i} \, d\nu - \alpha$. -/
def innerTau {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y) (f : Θ → Y → ℝ)
    (θ₀ : Fin M₀ → Θ) (α : ℝ) (φ : Y → ℝ) (i : Fin M₀) : ℝ := rejectionProb ν f φ (θ₀ i) - α
theorem innerTau_def {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y) (f : Θ → Y → ℝ)
    (θ₀ : Fin M₀ → Θ) (α : ℝ) (φ : Y → ℝ) (i : Fin M₀) :
    innerTau ν f θ₀ α φ i = rejectionProb ν f φ (θ₀ i) - α := by rfl

/-- Inner-loop dual subgradient $k = -\tau \in \mathbb{R}^{M_0}$. -/
def dualSubgrad {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y) (f : Θ → Y → ℝ)
    (θ₀ : Fin M₀ → Θ) (α : ℝ) (φ : Y → ℝ) : EuclideanSpace ℝ (Fin M₀) :=
  WithLp.toLp 2 (fun i ↦ -innerTau ν f θ₀ α φ i)
theorem dualSubgrad_def {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (α : ℝ) (φ : Y → ℝ) :
    dualSubgrad ν f θ₀ α φ = WithLp.toLp 2 (fun i ↦ -innerTau ν f θ₀ α φ i) := by rfl
@[simp, grind =] theorem dualSubgrad_apply {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    (ν : Measure Y) (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (α : ℝ) (φ : Y → ℝ) (i : Fin M₀) :
    dualSubgrad ν f θ₀ α φ i = -innerTau ν f θ₀ α φ i := by rfl

/-- Outer-loop subgradient $\gamma_j = \int (\varphi - \varphi_{ah}) f_{\theta_j} \, d\nu$. -/
def outerSubgrad {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} (ν : Measure Y) (f : Θ → Y → ℝ)
    (θ₁ : Fin M₁ → Θ) (φ_ah φ : Y → ℝ) : EuclideanSpace ℝ (Fin M₁) :=
  WithLp.toLp 2 (fun j ↦ powerDiff ν f φ_ah φ (θ₁ j))
theorem outerSubgrad_def {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah φ : Y → ℝ) :
    outerSubgrad ν f θ₁ φ_ah φ = WithLp.toLp 2 (fun j ↦ powerDiff ν f φ_ah φ (θ₁ j)) := by rfl
@[simp, grind =] theorem outerSubgrad_apply {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ}
    (ν : Measure Y) (f : Θ → Y → ℝ) (θ₁ : Fin M₁ → Θ) (φ_ah φ : Y → ℝ) (j : Fin M₁) :
    outerSubgrad ν f θ₁ φ_ah φ j = powerDiff ν f φ_ah φ (θ₁ j) := by rfl

/-- Vector-normalized inner-loop update $\Pi_{\mathbb{R}^{M_0}_+}(x - (\tilde h / \|k\|_2) k)$. -/
def innerDualNextStep {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α h : ℝ)
    (x : EuclideanSpace ℝ (Fin M₀)) : EuclideanSpace ℝ (Fin M₀) :=
  let k := dualSubgrad ν f θ₀ α (kktInnerTest f θ₀ g (WithLp.ofLp x))
  Optimization.metricProj (ProperCone.nonnegOrthant (Fin M₀) : Set (EuclideanSpace ℝ (Fin M₀)))
    (x - (h / ‖k‖) • k)
theorem innerDualNextStep_def {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α h : ℝ) (x : EuclideanSpace ℝ (Fin M₀)) :
    innerDualNextStep ν f θ₀ g α h x =
      let k := dualSubgrad ν f θ₀ α (kktInnerTest f θ₀ g (WithLp.ofLp x))
      Optimization.metricProj
        (ProperCone.nonnegOrthant (Fin M₀) : Set (EuclideanSpace ℝ (Fin M₀)))
        (x - (h / ‖k‖) • k) := by rfl
theorem innerDualNextStep_eq_projNormSubgradStep {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    (ν : Measure Y) (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α h : ℝ)
    (x : EuclideanSpace ℝ (Fin M₀)) :
    innerDualNextStep ν f θ₀ g α h x = Optimization.projNormSubgradStep
      (ProperCone.nonnegOrthant (Fin M₀) : Set (EuclideanSpace ℝ (Fin M₀))) h
      (dualSubgrad ν f θ₀ α (kktInnerTest f θ₀ g (WithLp.ofLp x))) x := by
  rw [innerDualNextStep_def, Optimization.projNormSubgradStep_def]
theorem innerDualNextStep_mem {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α h : ℝ) (x : EuclideanSpace ℝ (Fin M₀)) :
    innerDualNextStep ν f θ₀ g α h x ∈ ProperCone.nonnegOrthant (Fin M₀) := by
  rw [innerDualNextStep_def]
  exact Optimization.metricProj_mem ⟨0, (ProperCone.nonnegOrthant (Fin M₀)).zero_mem⟩
    (ProperCone.nonnegOrthant (Fin M₀)).isClosed (ProperCone.nonnegOrthant (Fin M₀)).convex _
theorem innerDualNextStep_apply {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α h : ℝ)
    (x : EuclideanSpace ℝ (Fin M₀)) (i : Fin M₀) : innerDualNextStep ν f θ₀ g α h x i =
      let τ := innerTau ν f θ₀ α (kktInnerTest f θ₀ g (WithLp.ofLp x))
      let k := dualSubgrad ν f θ₀ α (kktInnerTest f θ₀ g (WithLp.ofLp x))
      max (x i + (h / ‖k‖) * τ i) 0 := by
  rw [innerDualNextStep_def, metricProj_properCone_nonnegOrthant_eq_proj,
    ProperCone.nonnegOrthant_proj_apply]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    dualSubgrad_apply]
  congr 1; ring

/-- Vector-normalized outer-loop update $\pi_\Delta(\omega - (h / \|\gamma\|_2) \gamma)$. -/
def outerWeightNextStep {M₁ : ℕ} (h : ℝ) (γ ω : EuclideanSpace ℝ (Fin M₁)) :
    EuclideanSpace ℝ (Fin M₁) := Optimization.projSimplex (ω - (h / ‖γ‖) • γ)
theorem outerWeightNextStep_def {M₁ : ℕ} (h : ℝ) (γ ω : EuclideanSpace ℝ (Fin M₁)) :
    outerWeightNextStep h γ ω = Optimization.projSimplex (ω - (h / ‖γ‖) • γ) := by rfl
theorem outerWeightNextStep_eq_projNormSubgradStep {M₁ : ℕ} [NeZero M₁] (h : ℝ)
    (γ ω : EuclideanSpace ℝ (Fin M₁)) : outerWeightNextStep h γ ω =
      Optimization.projNormSubgradStep (Optimization.stdSimplex (Fin M₁)) h γ ω := by
  rw [outerWeightNextStep_def, Optimization.projNormSubgradStep_def, metricProj_stdSimplex]
theorem outerWeightNextStep_mem {M₁ : ℕ} [NeZero M₁] (h : ℝ) (γ ω : EuclideanSpace ℝ (Fin M₁)) :
    outerWeightNextStep h γ ω ∈ Optimization.stdSimplex (Fin M₁) := by
  rw [outerWeightNextStep_def]; exact Optimization.projSimplex_mem _

/-! ### Section 4.3: Implementation Details (Switching Tests, Thresholds, Grid Refinement) -/

/-- Switching test (`TestOpt.tex:613`): `phiS` when `deltaSP < D y`, `kktInnerTest` otherwise. -/
def switchingTest {Y Θ : Type*} {M₀ : ℕ} (D : Y → ℝ) (deltaSP : ℝ) (phiS : Y → ℝ)
    (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (lam : Fin M₀ → ℝ) (y : Y) : ℝ :=
  if deltaSP < D y then phiS y else kktInnerTest f θ₀ g lam y
theorem switchingTest_def {Y Θ : Type*} {M₀ : ℕ} (D : Y → ℝ) (deltaSP : ℝ) (phiS : Y → ℝ)
    (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (lam : Fin M₀ → ℝ) (y : Y) :
    switchingTest D deltaSP phiS f θ₀ g lam y =
      if deltaSP < D y then phiS y else kktInnerTest f θ₀ g lam y := by rfl
@[simp, grind =] theorem switchingTest_apply {Y Θ : Type*} {M₀ : ℕ} (D : Y → ℝ) (deltaSP : ℝ)
    (phiS : Y → ℝ) (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (lam : Fin M₀ → ℝ) (y : Y) :
    switchingTest D deltaSP phiS f θ₀ g lam y =
      if deltaSP < D y then phiS y else kktInnerTest f θ₀ g lam y := by rfl
theorem switchingTest_mem_testSet {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} {D : Y → ℝ}
    (deltaSP : ℝ) {phiS : Y → ℝ} {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {g : Y → ℝ}
    (lam : Fin M₀ → ℝ) (hD : Measurable D) (hphiS : phiS ∈ testSet Y) (hg : Measurable g)
    (hf : ∀ i, Measurable (f (θ₀ i))) :
    switchingTest D deltaSP phiS f θ₀ g lam ∈ testSet Y := by
  have hkkt := kktInnerTest_mem_testSet lam hg hf; rw [mem_testSet_iff]; refine ⟨?_, fun y ↦ ?_⟩
  · simpa only [funext (switchingTest_apply D deltaSP phiS f θ₀ g lam)] using
      Measurable.ite (measurableSet_lt measurable_const hD) (measurable_of_mem_testSet hphiS)
        (measurable_of_mem_testSet hkkt)
  · simp only [switchingTest_apply]; split_ifs
    · exact mem_Icc_of_mem_testSet hphiS y
    · exact mem_Icc_of_mem_testSet hkkt y
theorem switchingTest_eq_phiS_of_gt {Y Θ : Type*} {M₀ : ℕ} {D : Y → ℝ} {deltaSP : ℝ}
    {phiS : Y → ℝ} {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {g : Y → ℝ} {lam : Fin M₀ → ℝ} {y : Y}
    (hy : deltaSP < D y) : switchingTest D deltaSP phiS f θ₀ g lam y = phiS y := by
  simp [switchingTest_apply, hy]
theorem switchingTest_eq_kktInnerTest_of_le {Y Θ : Type*} {M₀ : ℕ} {D : Y → ℝ} {deltaSP : ℝ}
    {phiS : Y → ℝ} {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {g : Y → ℝ} {lam : Fin M₀ → ℝ} {y : Y}
    (hy : D y ≤ deltaSP) : switchingTest D deltaSP phiS f θ₀ g lam y =
      kktInnerTest f θ₀ g lam y := by simp [switchingTest_apply, not_lt.mpr hy]

/-- Approximate inequality $a \le b + \varepsilon$ (`TestOpt.tex:623`). -/
def approxLe (ε a b : ℝ) : Prop := a ≤ b + ε
@[simp, grind =] theorem approxLe_iff {ε a b : ℝ} : approxLe ε a b ↔ a ≤ b + ε := by rfl
/-- Approximate WAP strict dominance threshold (`TestOpt.tex:626`). -/
def approxWapLt {Y Θ : Type*} [MeasurableSpace Y] (ε : ℝ) (ν : Measure Y) (f : Θ → Y → ℝ)
    (φ_hat φ_ah : Y → ℝ) (θ : Θ) : Prop := powerDiff ν f φ_ah φ_hat θ < ε
@[simp, grind =] theorem approxWapLt_iff {Y Θ : Type*} [MeasurableSpace Y] {ε : ℝ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {φ_hat φ_ah : Y → ℝ} {θ : Θ} :
    approxWapLt ε ν f φ_hat φ_ah θ ↔ powerDiff ν f φ_ah φ_hat θ < ε := by rfl
/-- Approximate WAP weak dominance threshold (`TestOpt.tex:627`). -/
def approxWapGt {Y Θ : Type*} [MeasurableSpace Y] (ε : ℝ) (ν : Measure Y) (f : Θ → Y → ℝ)
    (φ_hat φ_ah : Y → ℝ) (θ : Θ) : Prop := -ε < powerDiff ν f φ_ah φ_hat θ
@[simp, grind =] theorem approxWapGt_iff {Y Θ : Type*} [MeasurableSpace Y] {ε : ℝ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {φ_hat φ_ah : Y → ℝ} {θ : Θ} :
    approxWapGt ε ν f φ_hat φ_ah θ ↔ -ε < powerDiff ν f φ_ah φ_hat θ := by rfl
/-- Approximate WAP equality threshold (`TestOpt.tex:628`). -/
def approxWapEq {Y Θ : Type*} [MeasurableSpace Y] (ε : ℝ) (ν : Measure Y) (f : Θ → Y → ℝ)
    (φ_hat φ_ah : Y → ℝ) (θ : Θ) : Prop := |powerDiff ν f φ_ah φ_hat θ| ≤ ε
@[simp, grind =] theorem approxWapEq_iff {Y Θ : Type*} [MeasurableSpace Y] {ε : ℝ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {φ_hat φ_ah : Y → ℝ} {θ : Θ} :
    approxWapEq ε ν f φ_hat φ_ah θ ↔ |powerDiff ν f φ_ah φ_hat θ| ≤ ε := by rfl
/-- Step 2 approximate size criterion on a null grid `S` (`TestOpt.tex:640`). -/
def hasApproxSize {Y Θ : Type*} [MeasurableSpace Y] (ε α : ℝ) (ν : Measure Y) (f : Θ → Y → ℝ)
    (φ_hat : Y → ℝ) (S : Set Θ) : Prop := ∀ θ ∈ S, approxLe ε (rejectionProb ν f φ_hat θ) α
@[simp, grind =] theorem hasApproxSize_iff {Y Θ : Type*} [MeasurableSpace Y] {ε α : ℝ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {φ_hat : Y → ℝ} {S : Set Θ} :
    hasApproxSize ε α ν f φ_hat S ↔ ∀ θ ∈ S, approxLe ε (rejectionProb ν f φ_hat θ) α := by rfl
/-- Step 3 approximate power envelope condition on `S` (`TestOpt.tex:645`). -/
def isApproxPowerEnvelope {Y Θ : Type*} [MeasurableSpace Y] (ε : ℝ) (ν : Measure Y)
    (f : Θ → Y → ℝ) (φ_hat φ_ah : Y → ℝ) (S : Set Θ) : Prop :=
  ∀ θ ∈ S, approxWapGt ε ν f φ_hat φ_ah θ
@[simp, grind =] theorem isApproxPowerEnvelope_iff {Y Θ : Type*} [MeasurableSpace Y] {ε : ℝ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {φ_hat φ_ah : Y → ℝ} {S : Set Θ} :
    isApproxPowerEnvelope ε ν f φ_hat φ_ah S ↔
      ∀ θ ∈ S, approxWapGt ε ν f φ_hat φ_ah θ := by rfl
/-- Step 3 effective optimality conclusion (`TestOpt.tex:647`). -/
def isEffectivelyOptimal {Y Θ : Type*} [MeasurableSpace Y] (ε : ℝ) (ν : Measure Y)
    (f : Θ → Y → ℝ) (φ_hat φ_ah : Y → ℝ) (S : Set Θ) : Prop :=
  isApproxPowerEnvelope ε ν f φ_hat φ_ah S ∧ ∀ θ ∈ S, approxWapEq ε ν f φ_hat φ_ah θ
@[simp, grind =] theorem isEffectivelyOptimal_iff {Y Θ : Type*} [MeasurableSpace Y] {ε : ℝ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {φ_hat φ_ah : Y → ℝ} {S : Set Θ} :
    isEffectivelyOptimal ε ν f φ_hat φ_ah S ↔ isApproxPowerEnvelope ε ν f φ_hat φ_ah S ∧
      ∀ θ ∈ S, approxWapEq ε ν f φ_hat φ_ah θ := by rfl
/-- Step 3 effective domination conclusion (`TestOpt.tex:648`). -/
def isEffectivelyDominated {Y Θ : Type*} [MeasurableSpace Y] (ε : ℝ) (ν : Measure Y)
    (f : Θ → Y → ℝ) (φ_hat φ_ah : Y → ℝ) (S : Set Θ) : Prop :=
  isApproxPowerEnvelope ε ν f φ_hat φ_ah S ∧ ∃ θ ∈ S, ¬ approxWapLt ε ν f φ_hat φ_ah θ
@[simp, grind =] theorem isEffectivelyDominated_iff {Y Θ : Type*} [MeasurableSpace Y] {ε : ℝ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {φ_hat φ_ah : Y → ℝ} {S : Set Θ} :
    isEffectivelyDominated ε ν f φ_hat φ_ah S ↔ isApproxPowerEnvelope ε ν f φ_hat φ_ah S ∧
      ∃ θ ∈ S, ¬ approxWapLt ε ν f φ_hat φ_ah θ := by rfl
/-- Dichotomy of Step 3 on an approximate power envelope (`TestOpt.tex:645–649`). -/
theorem isApproxPowerEnvelope_dichotomy {Y Θ : Type*} [MeasurableSpace Y] {ε : ℝ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {φ_ah : Y → ℝ} {S : Set Θ} {φ_hat : Y → ℝ}
    (henv : isApproxPowerEnvelope ε ν f φ_hat φ_ah S) :
    isEffectivelyOptimal ε ν f φ_hat φ_ah S ∨ isEffectivelyDominated ε ν f φ_hat φ_ah S := by
  by_cases hopt : ∀ θ ∈ S, approxWapEq ε ν f φ_hat φ_ah θ
  · exact Or.inl ⟨henv, hopt⟩
  · push Not at hopt; obtain ⟨θ, hθ, hnot⟩ := hopt
    have hgt := (approxWapGt_iff).mp (henv θ hθ); rw [approxWapEq_iff, not_le, lt_abs] at hnot
    refine Or.inr ⟨henv, θ, hθ, ?_⟩; rw [approxWapLt_iff, not_lt]
    rcases hnot with h1 | h2 <;> linarith

/-! ### Appendix A.2, Lemma 4 (`dual_subdiff`): Inner Dual Subdifferential and Lipschitz Bound -/

private lemma lipschitz_of_hilbertSubdiff_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → ℝ} {L : ℝ}
    (hF : ∀ x, ∃ g ∈ Optimization.hilbertSubdiff F x, ‖g‖ ≤ L) (x y : E) :
    |F x - F y| ≤ L * ‖x - y‖ := by
  obtain ⟨g₁, hg₁, hn₁⟩ := hF x; obtain ⟨g₂, hg₂, hn₂⟩ := hF y
  have hcs₁ : ⟪g₁, x - y⟫_ℝ ≤ L * ‖x - y‖ :=
    (real_inner_le_norm g₁ (x - y)).trans (mul_le_mul_of_nonneg_right hn₁ (norm_nonneg _))
  have hcs₂ : ⟪g₂, y - x⟫_ℝ ≤ L * ‖x - y‖ := by
    simpa only [norm_sub_rev] using
      (real_inner_le_norm g₂ (y - x)).trans (mul_le_mul_of_nonneg_right hn₂ (norm_nonneg _))
  have hi₁ : -⟪g₁, y - x⟫_ℝ = ⟪g₁, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  have hi₂ : -⟪g₂, x - y⟫_ℝ = ⟪g₂, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  rw [abs_le]; constructor <;>
    linarith [Optimization.mem_hilbertSubdiff_iff.mp hg₁ y,
      Optimization.mem_hilbertSubdiff_iff.mp hg₂ x]

private lemma max_one_sub_mul_sqrt_le (M : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    max (1 - α) α * Real.sqrt M ≤ Real.sqrt (M * max (1 - α) α) := by
  have hα' := Set.mem_Icc.mp hα; set p := max (1 - α) α
  have hp0 : 0 ≤ p := hα'.1.trans (le_max_right (1 - α) α)
  have hp1 : p ≤ 1 := max_le (by linarith [hα'.1]) hα'.2
  have hp_sq : p ^ 2 ≤ p := by rw [sq]; exact mul_le_of_le_one_right hp0 hp1
  refine Real.le_sqrt_of_sq_le ?_; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), mul_comm]
  exact mul_le_mul_of_nonneg_left hp_sq (Nat.cast_nonneg M)

/-- **Lemma 4(2) (`dual_subdiff`)**: `dualSubgrad` belongs to `hilbertSubdiff` of `dualObj`. -/
theorem inner_subgradient_mem_hilbertSubdiff {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {g : Y → ℝ} (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin M₀)) (hg_meas : Measurable g) (hg_int : Integrable g ν)
    (hf_meas : ∀ i, Measurable (f (θ₀ i))) (hf_int : ∀ i, Integrable (f (θ₀ i)) ν) :
    dualSubgrad ν f θ₀ α (kktInnerTest f θ₀ g (WithLp.ofLp lam)) ∈
      Optimization.hilbertSubdiff (fun x ↦ dualObj ν f θ₀ g α (WithLp.ofLp x)) lam := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro lam'
  set φ := kktInnerTest f θ₀ g (WithLp.ofLp lam)
  have hmax : innerLagrangian ν f θ₀ g α (WithLp.ofLp lam') φ ≤
      dualObj ν f θ₀ g α (WithLp.ofLp lam') :=
    innerLagrangian_le_kktInnerTest α (WithLp.ofLp lam')
      (kktInnerTest_mem_testSet (WithLp.ofLp lam) hg_meas hf_meas) hg_meas hg_int hf_meas hf_int
  have hinner : ⟪dualSubgrad ν f θ₀ α φ, lam' - lam⟫_ℝ =
      innerLagrangian ν f θ₀ g α (WithLp.ofLp lam') φ -
        innerLagrangian ν f θ₀ g α (WithLp.ofLp lam) φ := by
    rw [PiLp.inner_apply, innerLagrangian_def, innerLagrangian_def]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, dualSubgrad_apply, innerTau_def, RCLike.inner_apply,
      conj_trivial]
    have hsum : ∑ i : Fin M₀, (lam' i - lam i) * (-(rejectionProb ν f φ (θ₀ i) - α)) =
        ∑ i : Fin M₀, lam i * (rejectionProb ν f φ (θ₀ i) - α) -
          ∑ i : Fin M₀, lam' i * (rejectionProb ν f φ (θ₀ i) - α) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring
  rw [hinner, ← dualObj_def]; linarith

/-- Convexity of `dualObj` on `EuclideanSpace ℝ (Fin M₀)`. -/
theorem convexOn_dualObj {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} {ν : Measure Y}
    {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {g : Y → ℝ} (α : ℝ) (hg_meas : Measurable g)
    (hg_int : Integrable g ν) (hf_meas : ∀ i, Measurable (f (θ₀ i)))
    (hf_int : ∀ i, Integrable (f (θ₀ i)) ν) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin M₀)))
      (fun x ↦ dualObj ν f θ₀ g α (WithLp.ofLp x)) :=
  Optimization.IsSubdifferentiableOn.convexOn convex_univ fun x _ ↦
    ⟨_, inner_subgradient_mem_hilbertSubdiff α x hg_meas hg_int hf_meas hf_int⟩

/-- Sharp norm bound $\|k\|_2 \le \max\{1 - \alpha, \alpha\} \sqrt{M_0}$ for `dualSubgrad`. -/
theorem dualSubgrad_norm_le {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} {ν : Measure Y}
    {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {α : ℝ} {φ : Y → ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hφ : φ ∈ testSet Y) (hf_nonneg : ∀ i, ∀ᵐ y ∂ν, 0 ≤ f (θ₀ i) y)
    (hf_int : ∀ i, Integrable (f (θ₀ i)) ν) (hf_one : ∀ i, ∫ y, f (θ₀ i) y ∂ν = 1) :
    ‖dualSubgrad ν f θ₀ α φ‖ ≤ max (1 - α) α * Real.sqrt M₀ := by
  set p : ℝ := max (1 - α) α
  have hsq : ‖dualSubgrad ν f θ₀ α φ‖ ^ 2 ≤ (p * Real.sqrt M₀) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin M₀, ‖dualSubgrad ν f θ₀ α φ i‖ ^ 2
        ≤ ∑ _i : Fin M₀, p ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hmem := rejectionProb_mem_Icc hφ (hf_nonneg i) (hf_int i) (hf_one i)
          rw [dualSubgrad_apply, innerTau_def, Real.norm_eq_abs, abs_neg]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
            ⟨by linarith [hmem.1, le_max_right (1 - α) α],
              by linarith [hmem.2, le_max_left (1 - α) α]⟩) 2
      _ = (p * Real.sqrt M₀) ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg M₀), mul_comm]
  exact le_of_sq_le_sq hsq
    (mul_nonneg (le_max_of_le_right (Set.mem_Icc.mp hα).1) (Real.sqrt_nonneg M₀))

/-- Relaxed norm bound $\|k\|_2 \le \sqrt{M_0 \max\{1 - \alpha, \alpha\}}$ (`TestOpt.tex:1363`). -/
theorem dualSubgrad_norm_le_sqrt {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} {ν : Measure Y}
    {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {α : ℝ} {φ : Y → ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hφ : φ ∈ testSet Y) (hf_nonneg : ∀ i, ∀ᵐ y ∂ν, 0 ≤ f (θ₀ i) y)
    (hf_int : ∀ i, Integrable (f (θ₀ i)) ν) (hf_one : ∀ i, ∫ y, f (θ₀ i) y ∂ν = 1) :
    ‖dualSubgrad ν f θ₀ α φ‖ ≤ Real.sqrt (M₀ * max (1 - α) α) :=
  (dualSubgrad_norm_le hα hφ hf_nonneg hf_int hf_one).trans (max_one_sub_mul_sqrt_le M₀ hα)

/-- Sharp Lipschitz continuity of `dualObj` with constant $\max\{1-\alpha,\alpha\}\sqrt{M_0}$. -/
theorem dualObj_lipschitz {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} {ν : Measure Y}
    {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} (g : Y → ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hg_meas : Measurable g) (hg_int : Integrable g ν) (hf_meas : ∀ i, Measurable (f (θ₀ i)))
    (hf_nonneg : ∀ i, ∀ᵐ y ∂ν, 0 ≤ f (θ₀ i) y) (hf_int : ∀ i, Integrable (f (θ₀ i)) ν)
    (hf_one : ∀ i, ∫ y, f (θ₀ i) y ∂ν = 1) (lam lam' : EuclideanSpace ℝ (Fin M₀)) :
    |dualObj ν f θ₀ g α (WithLp.ofLp lam) - dualObj ν f θ₀ g α (WithLp.ofLp lam')| ≤
      max (1 - α) α * Real.sqrt M₀ * ‖lam - lam'‖ :=
  lipschitz_of_hilbertSubdiff_norm_le (F := fun x ↦ dualObj ν f θ₀ g α (WithLp.ofLp x)) (fun x ↦
    ⟨_, inner_subgradient_mem_hilbertSubdiff α x hg_meas hg_int hf_meas hf_int,
      dualSubgrad_norm_le hα (kktInnerTest_mem_testSet _ hg_meas hf_meas)
        hf_nonneg hf_int hf_one⟩) lam lam'

/-- **Lemma 4(1) (`dual_subdiff`)**: Lipschitz continuity of `dualObj` with constant
$\sqrt{M_0 \max\{1 - \alpha, \alpha\}}$. -/
theorem dualObj_lipschitz_sqrt {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} {ν : Measure Y}
    {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} (g : Y → ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hg_meas : Measurable g) (hg_int : Integrable g ν) (hf_meas : ∀ i, Measurable (f (θ₀ i)))
    (hf_nonneg : ∀ i, ∀ᵐ y ∂ν, 0 ≤ f (θ₀ i) y) (hf_int : ∀ i, Integrable (f (θ₀ i)) ν)
    (hf_one : ∀ i, ∫ y, f (θ₀ i) y ∂ν = 1) (lam lam' : EuclideanSpace ℝ (Fin M₀)) :
    |dualObj ν f θ₀ g α (WithLp.ofLp lam) - dualObj ν f θ₀ g α (WithLp.ofLp lam')| ≤
      Real.sqrt (M₀ * max (1 - α) α) * ‖lam - lam'‖ :=
  (dualObj_lipschitz g hα hg_meas hg_int hf_meas hf_nonneg hf_int hf_one lam lam').trans
    (mul_le_mul_of_nonneg_right (max_one_sub_mul_sqrt_le M₀ hα) (norm_nonneg _))

/-- `LipschitzWith` packaging of `dualObj_lipschitz`. -/
theorem lipschitzWith_dualObj {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} {ν : Measure Y}
    {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} (g : Y → ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hg_meas : Measurable g) (hg_int : Integrable g ν) (hf_meas : ∀ i, Measurable (f (θ₀ i)))
    (hf_nonneg : ∀ i, ∀ᵐ y ∂ν, 0 ≤ f (θ₀ i) y) (hf_int : ∀ i, Integrable (f (θ₀ i)) ν)
    (hf_one : ∀ i, ∫ y, f (θ₀ i) y ∂ν = 1) :
    LipschitzWith ⟨max (1 - α) α * Real.sqrt M₀,
      mul_nonneg (le_max_of_le_right (Set.mem_Icc.mp hα).1) (Real.sqrt_nonneg M₀)⟩
      (fun lam : EuclideanSpace ℝ (Fin M₀) ↦ dualObj ν f θ₀ g α (WithLp.ofLp lam)) :=
  LipschitzWith.of_dist_le_mul fun lam lam' ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact dualObj_lipschitz g hα hg_meas hg_int hf_meas hf_nonneg hf_int hf_one lam lam'

/-! ### Appendix A.2, Lemma 5 (`outer_loop_subdiff`): Outer Subdifferential and Lipschitz Bound -/

/-- Existence of a maximizer `φStar ∈ levelTestSet` for `discreteWapDiff` at any weight `ω`. -/
theorem exists_outerMaximizer {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ}
    {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} (hα : 0 ≤ α)
    (θ₁ : Fin M₁ → Θ) {φ_ah : Y → ℝ} (hφ_ah : φ_ah ∈ testSet Y)
    (hf_int_null : ∀ θ ∈ Θ₀, Integrable (f θ) ν) (hf_int_alt : ∀ j, Integrable (f (θ₁ j)) ν)
    (ω : Fin M₁ → ℝ) : ∃ φStar ∈ levelTestSet ν f Θ₀ α,
      IsMaxOn (discreteWapDiff ν f θ₁ φ_ah ω) (levelTestSet ν f Θ₀ α) φStar := by
  let H₀ : Set (Lp ℝ 1 ν) :=
    (fun θ : Θ₀ ↦ (memLp_one_iff_integrable.mpr (hf_int_null θ.1 θ.2)).toLp (f θ.1)) '' Set.univ
  have hgMix_int := integrable_discreteMixDensity ω hf_int_alt
  let gLp : Lp ℝ 1 ν := (memLp_one_iff_integrable.mpr hgMix_int).toLp (discreteMixDensity f θ₁ ω)
  obtain ⟨TStar, hTStar_mem, hTStar_max⟩ := ProbabilityTheory.exists_isMaxOn_weakLevelTestSet_eval
    ⟨0, ProbabilityTheory.zero_mem_weakLevelTestSet ν H₀ hα⟩ gLp
  have hTStar' := ProbabilityTheory.mem_weakLevelTestSet_iff.mp hTStar_mem
  obtain ⟨φStar, hφStar_rand, hφStar_eq⟩ :=
    ProbabilityTheory.exists_isRandomizedTest_of_mem_weakTestSet hTStar'.1
  have hφStar_test : φStar ∈ testSet Y :=
    mem_testSet_iff.mpr (ProbabilityTheory.isRandomizedTest_iff.mp hφStar_rand)
  have hφStar_level : φStar ∈ levelTestSet ν f Θ₀ α := mem_levelTestSet_iff.mpr ⟨hφStar_test,
    fun θ hθ ↦ by
      let hθLp : Lp ℝ 1 ν := (memLp_one_iff_integrable.mpr (hf_int_null θ hθ)).toLp (f θ)
      have hae : (fun y ↦ φStar y * f θ y) =ᵐ[ν] fun y ↦ φStar y * hθLp y := by
        filter_upwards [(memLp_one_iff_integrable.mpr (hf_int_null θ hθ)).coeFn_toLp] with y hy
        rw [hy]
      rw [rejectionProb_def, integral_congr_ae hae, ← hφStar_eq hθLp]
      exact hTStar'.2 hθLp ⟨⟨θ, hθ⟩, Set.mem_univ _, rfl⟩⟩
  refine ⟨φStar, hφStar_level, fun φ hφ ↦ ?_⟩
  have hφ' := mem_levelTestSet_iff.mp hφ; have hφ_rand := isRandomizedTest_of_mem_testSet hφ'.1
  let Tφ := ProbabilityTheory.toWeakTest ν hφ_rand
  have hTφ_mem : Tφ ∈ ProbabilityTheory.weakLevelTestSet ν H₀ α := by
    refine ProbabilityTheory.mem_weakLevelTestSet_iff.mpr
      ⟨ProbabilityTheory.toWeakTest_mem_weakTestSet ν hφ_rand, ?_⟩
    rintro _ ⟨⟨θ, hθ⟩, -, rfl⟩
    rw [ProbabilityTheory.toWeakTest_toLp hφ_rand (hf_int_null θ hθ), ← rejectionProb_def]
    exact hφ'.2 θ hθ
  have hmax : Tφ gLp ≤ TStar gLp := hTStar_max hTφ_mem
  have hTStar_g : TStar gLp = ∫ y, φStar y * discreteMixDensity f θ₁ ω y ∂ν := by
    rw [hφStar_eq gLp]; refine integral_congr_ae ?_
    filter_upwards [(memLp_one_iff_integrable.mpr hgMix_int).coeFn_toLp] with y hy; rw [hy]
  rw [ProbabilityTheory.toWeakTest_toLp hφ_rand hgMix_int, hTStar_g] at hmax
  change discreteWapDiff ν f θ₁ φ_ah ω φ ≤ discreteWapDiff ν f θ₁ φ_ah ω φStar
  rw [discreteWapDiff_eq_discreteWap_sub ω hφ_ah hφ'.1 hf_int_alt,
    discreteWapDiff_eq_discreteWap_sub ω hφ_ah hφStar_test hf_int_alt,
    discreteWap_eq_integral_discreteMixDensity ω hφ'.1 hf_int_alt,
    discreteWap_eq_integral_discreteMixDensity ω hφStar_test hf_int_alt]; linarith

private lemma bddAbove_discreteWapDiff {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} (θ₁ : Fin M₁ → Θ) {φ_ah : Y → ℝ}
    (hφ_ah : φ_ah ∈ testSet Y) (hf_int : ∀ j, Integrable (f (θ₁ j)) ν) (ω : Fin M₁ → ℝ) :
    BddAbove (discreteWapDiff ν f θ₁ φ_ah ω '' levelTestSet ν f Θ₀ α) := by
  refine ⟨∑ j : Fin M₁, |ω j| * (2 * ∫ y, |f (θ₁ j) y| ∂ν), ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have hφ_test := (mem_levelTestSet_iff.mp hφ).1; rw [discreteWapDiff_def]
  refine Finset.sum_le_sum fun j _ ↦ (by rw [← abs_mul]; exact le_abs_self _ :
    ω j * powerDiff ν f φ_ah φ (θ₁ j) ≤ |ω j| * |powerDiff ν f φ_ah φ (θ₁ j)|).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  rw [powerDiff_eq_rejectionProb_sub hφ_ah hφ_test (hf_int j)]
  have hbound : ∀ ψ ∈ testSet Y, |rejectionProb ν f ψ (θ₁ j)| ≤ ∫ y, |f (θ₁ j) y| ∂ν := by
    intro ψ hψ; rw [rejectionProb_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (integrable_mul_of_mem_testSet hψ (hf_int j)).norm (hf_int j).norm fun y ↦ ?_)
    simpa only [Real.norm_eq_abs, abs_mul] using mul_le_of_le_one_left (abs_nonneg _)
      (by rw [← Real.norm_eq_abs]; exact norm_le_one_of_mem_testSet hψ y)
  linarith [abs_sub (rejectionProb ν f φ (θ₁ j)) (rejectionProb ν f φ_ah (θ₁ j)),
    hbound φ hφ_test, hbound φ_ah hφ_ah]

/-- Any level-$\alpha$ maximizer of `discreteWapDiff` attains `outerObj`. -/
theorem outerObj_eq_discreteWapDiff_of_isMaxOn {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {θ₁ : Fin M₁ → Θ}
    {φ_ah φStar : Y → ℝ} {ω : Fin M₁ → ℝ} (hφStar_mem : φStar ∈ levelTestSet ν f Θ₀ α)
    (hφStar_max : IsMaxOn (discreteWapDiff ν f θ₁ φ_ah ω) (levelTestSet ν f Θ₀ α) φStar) :
    outerObj ν f Θ₀ α θ₁ φ_ah ω = discreteWapDiff ν f θ₁ φ_ah ω φStar := by
  have hle : ∀ y ∈ discreteWapDiff ν f θ₁ φ_ah ω '' levelTestSet ν f Θ₀ α,
      y ≤ discreteWapDiff ν f θ₁ φ_ah ω φStar := by rintro _ ⟨φ, hφ, rfl⟩; exact hφStar_max hφ
  rw [outerObj_def]; exact le_antisymm (csSup_le ⟨_, φStar, hφStar_mem, rfl⟩ hle)
    (le_csSup ⟨_, hle⟩ ⟨_, hφStar_mem, rfl⟩)

/-- Convexity of `outerObj` on `EuclideanSpace ℝ (Fin M₁)`. -/
theorem convexOn_outerObj {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} {ν : Measure Y}
    {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} (hα : 0 ≤ α) (θ₁ : Fin M₁ → Θ) {φ_ah : Y → ℝ}
    (hφ_ah : φ_ah ∈ testSet Y) (hf_int : ∀ j, Integrable (f (θ₁ j)) ν) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin M₁)))
      (fun x ↦ outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩; simp only [smul_eq_mul, outerObj_def]
  refine csSup_le ((nonempty_levelTestSet ν f Θ₀ hα).image _) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  have hlin : discreteWapDiff ν f θ₁ φ_ah (WithLp.ofLp (a • x + b • y)) φ =
      a * discreteWapDiff ν f θ₁ φ_ah (WithLp.ofLp x) φ +
        b * discreteWapDiff ν f θ₁ φ_ah (WithLp.ofLp y) φ := by
    simp only [discreteWapDiff_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hlin]; exact add_le_add (mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_discreteWapDiff θ₁ hφ_ah hf_int _) ⟨φ, hφ, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_discreteWapDiff θ₁ hφ_ah hf_int _) ⟨φ, hφ, rfl⟩) hb)

/-- **Lemma 5(2) (`outer_loop_subdiff`)**: any maximizer $\varphi_{\bar\Omega}^* \in \Phi_\alpha$
induces a Hilbert subgradient `outerSubgrad` of `outerObj`. -/
theorem outer_subgradient_mem_hilbertSubdiff {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {θ₁ : Fin M₁ → Θ}
    {φ_ah φStar : Y → ℝ} (ω : EuclideanSpace ℝ (Fin M₁)) (hφ_ah : φ_ah ∈ testSet Y)
    (hf_int : ∀ j, Integrable (f (θ₁ j)) ν) (hφStar_mem : φStar ∈ levelTestSet ν f Θ₀ α)
    (hφStar_max : IsMaxOn (discreteWapDiff ν f θ₁ φ_ah (WithLp.ofLp ω))
      (levelTestSet ν f Θ₀ α) φStar) :
    outerSubgrad ν f θ₁ φ_ah φStar ∈
      Optimization.hilbertSubdiff (fun x ↦ outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp x)) ω := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro ω'
  have h_eq := outerObj_eq_discreteWapDiff_of_isMaxOn hφStar_mem hφStar_max
  have h_le : discreteWapDiff ν f θ₁ φ_ah (WithLp.ofLp ω') φStar ≤
      outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp ω') := by
    rw [outerObj_def]
    exact le_csSup (bddAbove_discreteWapDiff θ₁ hφ_ah hf_int _) ⟨_, hφStar_mem, rfl⟩
  have hinner : ⟪outerSubgrad ν f θ₁ φ_ah φStar, ω' - ω⟫_ℝ =
      discreteWapDiff ν f θ₁ φ_ah (WithLp.ofLp ω') φStar -
        discreteWapDiff ν f θ₁ φ_ah (WithLp.ofLp ω) φStar := by
    rw [PiLp.inner_apply, discreteWapDiff_def, discreteWapDiff_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, outerSubgrad_apply, RCLike.inner_apply, conj_trivial]
    ring
  linarith

/-- Euclidean norm bound $\|\gamma\|_2 \le \sqrt{M_1}$ for `outerSubgrad`. -/
theorem outerSubgrad_norm_le {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} {ν : Measure Y}
    {f : Θ → Y → ℝ} {θ₁ : Fin M₁ → Θ} {φ_ah φ : Y → ℝ} (hφ_ah : φ_ah ∈ testSet Y)
    (hφ : φ ∈ testSet Y) (hf_nonneg : ∀ j, ∀ᵐ y ∂ν, 0 ≤ f (θ₁ j) y)
    (hf_int : ∀ j, Integrable (f (θ₁ j)) ν) (hf_one : ∀ j, ∫ y, f (θ₁ j) y ∂ν = 1) :
    ‖outerSubgrad ν f θ₁ φ_ah φ‖ ≤ Real.sqrt M₁ := by
  refine Real.le_sqrt_of_sq_le ?_; rw [EuclideanSpace.norm_sq_eq]
  calc ∑ j : Fin M₁, ‖outerSubgrad ν f θ₁ φ_ah φ j‖ ^ 2
      ≤ ∑ _j : Fin M₁, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        rw [outerSubgrad_apply, Real.norm_eq_abs, ← sq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _)
          (abs_powerDiff_le_one hφ_ah hφ (hf_nonneg j) (hf_int j) (hf_one j)) 2
    _ = M₁ := by simp

/-- **Lemma 5(1) (`outer_loop_subdiff`)**: Lipschitz continuity of `outerObj` with constant
$\sqrt{M_1}$. -/
theorem outerObj_lipschitz {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} {ν : Measure Y}
    [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} (hα : 0 ≤ α)
    (θ₁ : Fin M₁ → Θ) {φ_ah : Y → ℝ} (hφ_ah : φ_ah ∈ testSet Y)
    (hf_int_null : ∀ θ ∈ Θ₀, Integrable (f θ) ν)
    (hf_nonneg : ∀ j, ∀ᵐ y ∂ν, 0 ≤ f (θ₁ j) y) (hf_int_alt : ∀ j, Integrable (f (θ₁ j)) ν)
    (hf_one : ∀ j, ∫ y, f (θ₁ j) y ∂ν = 1) (ω ω' : EuclideanSpace ℝ (Fin M₁)) :
    |outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp ω) -
        outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp ω')| ≤ Real.sqrt M₁ * ‖ω - ω'‖ := by
  refine lipschitz_of_hilbertSubdiff_norm_le
    (F := fun x ↦ outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp x)) (fun x ↦ ?_) ω ω'
  obtain ⟨φ, hφ_mem, hφ_max⟩ :=
    exists_outerMaximizer hα θ₁ hφ_ah hf_int_null hf_int_alt (WithLp.ofLp x)
  exact ⟨_, outer_subgradient_mem_hilbertSubdiff x hφ_ah hf_int_alt hφ_mem hφ_max,
    outerSubgrad_norm_le hφ_ah (mem_levelTestSet_iff.mp hφ_mem).1 hf_nonneg hf_int_alt hf_one⟩

/-- `LipschitzWith` packaging of `outerObj_lipschitz`. -/
theorem lipschitzWith_outerObj {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} {ν : Measure Y}
    [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} (hα : 0 ≤ α)
    (θ₁ : Fin M₁ → Θ) {φ_ah : Y → ℝ} (hφ_ah : φ_ah ∈ testSet Y)
    (hf_int_null : ∀ θ ∈ Θ₀, Integrable (f θ) ν)
    (hf_nonneg : ∀ j, ∀ᵐ y ∂ν, 0 ≤ f (θ₁ j) y) (hf_int_alt : ∀ j, Integrable (f (θ₁ j)) ν)
    (hf_one : ∀ j, ∫ y, f (θ₁ j) y ∂ν = 1) :
    LipschitzWith ⟨Real.sqrt M₁, Real.sqrt_nonneg M₁⟩
      (fun ω : EuclideanSpace ℝ (Fin M₁) ↦ outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp ω)) :=
  LipschitzWith.of_dist_le_mul fun ω ω' ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact outerObj_lipschitz hα θ₁ hφ_ah hf_int_null hf_nonneg hf_int_alt hf_one ω ω'

/-! ### Section 5: Convergence Theory for the Inner and Outer Loop Algorithms -/

private lemma Icc_one_eq_image_succ (k : ℕ) :
    Finset.Icc 1 (k + 1) = (Finset.range (k + 1)).image Nat.succ := by
  ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨h1, hk⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨i, hi, heq⟩ ↦ ⟨by omega, by omega⟩⟩

private lemma best_norm_subgrad_le_zero_idx {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (X : Set H) (f : H → ℝ) (k : ℕ) (s : ℕ → ℝ)
    (u subg : ℕ → H) (xStar : H) (B : ℝ) (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hxStar_mem : xStar ∈ X) (hxStar_min : IsMinOn f X xStar) (hu0 : u 0 ∈ X)
    (hsubg : ∀ i ≤ k, subg i ∈ Optimization.hilbertSubdiff f (u i))
    (hstep : ∀ i < k, u (i + 1) = Optimization.projNormSubgradStep X (s i) (subg i) (u i))
    (hs_nonneg : ∀ i ≤ k, 0 ≤ s i) (hs_sum : 0 < ∑ i ∈ Finset.range (k + 1), s i)
    (hB_nonneg : 0 ≤ B) (hsubg_norm : ∀ i ≤ k, ‖subg i‖ ≤ B) :
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one (fun i ↦ f (u i)) - f xStar ≤
      B * (‖u 0 - xStar‖ ^ 2 + ∑ i ∈ Finset.range (k + 1), (s i) ^ 2) /
        (2 * ∑ i ∈ Finset.range (k + 1), s i) := by
  classical
  let x : ℕ → H := fun m ↦ u (m - 1); let t : ℕ → ℝ := fun m ↦ s (m - 1)
  let g : ℕ → H := fun m ↦ subg (m - 1)
  have hsum_eq (w : ℕ → ℝ) : ∑ m ∈ Finset.Icc 1 (k + 1), w (m - 1) =
      ∑ i ∈ Finset.range (k + 1), w i := by
    rw [Icc_one_eq_image_succ, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]; rfl
  have hinf_eq : (Finset.Icc 1 (k + 1)).inf' (by simp) (fun m ↦ f (x m)) =
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one (fun i ↦ f (u i)) := by
    simp only [Icc_one_eq_image_succ, Finset.inf'_image]; rfl
  have htraj : Optimization.IsProjNormSubgradTraj X f k t x g :=
    ⟨hu0, fun m hm ↦ hsubg (m - 1) (by have := (Finset.mem_Icc.mp hm).2; omega), fun m hm ↦ by
      obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
      simp only [x, t, g, show (m + 1) - 1 = (m - 1) + 1 by omega]; exact hstep (m - 1) (by omega)⟩
  set m0 : ℝ := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one (fun i ↦ f (u i))
  by_cases hzero : ∃ i ≤ k, subg i = 0
  · obtain ⟨i, hik, hi0⟩ := hzero
    have hgi := hsubg i hik; rw [hi0, Optimization.zero_mem_hilbertSubdiff_iff] at hgi
    have hm_le : m0 - f xStar ≤ 0 := sub_nonpos.mpr
      ((Finset.inf'_le (fun j ↦ f (u j)) (Finset.mem_range.mpr (by omega))).trans (hgi xStar))
    exact hm_le.trans (div_nonneg (mul_nonneg hB_nonneg (add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (mul_nonneg zero_le_two hs_sum.le))
  · push Not at hzero
    have hg_nz : ∀ m ∈ Finset.Icc 1 (k + 1), g m ≠ 0 := fun m hm ↦
      hzero (m - 1) (by have := (Finset.mem_Icc.mp hm).2; omega)
    have hB_pos : 0 < B := (norm_pos_iff.mpr (hzero 0 (Nat.zero_le k))).trans_le
      (hsubg_norm 0 (Nat.zero_le k))
    let h : ℕ → ℝ := fun m ↦ if g m = 0 then 0 else t m / ‖g m‖
    have hh_nn : ∀ m ∈ Finset.Icc 1 (k + 1), 0 ≤ h m := fun m hm ↦ by
      simp only [h, hg_nz m hm, ↓reduceIte]; exact div_nonneg (hs_nonneg _
        (by have := (Finset.mem_Icc.mp hm).2; omega)) (norm_nonneg _)
    have htel := Optimization.sum_mul_sub_le_of_isProjSubgradTraj hclosed hf hxStar_mem
      (htraj.isProjSubgradTraj (fun _ ↦ 0))
      (by simpa only [x, g, Nat.add_sub_cancel] using hsubg k le_rfl) hh_nn
    have hsq_eq : ∑ m ∈ Finset.Icc 1 (k + 1), (h m) ^ 2 * ‖g m‖ ^ 2 =
        ∑ i ∈ Finset.range (k + 1), (s i) ^ 2 := by
      rw [← hsum_eq (fun i ↦ (s i) ^ 2)]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hgn : ‖g m‖ ≠ 0 := norm_ne_zero_iff.mpr (hg_nz m hm)
      simp only [h, hg_nz m hm, ↓reduceIte]; dsimp [t]; field_simp [hgn]
    have hsum_le : (∑ i ∈ Finset.range (k + 1), s i) / B * (m0 - f xStar) ≤
        ∑ m ∈ Finset.Icc 1 (k + 1), h m * (f (x m) - f xStar) := by
      rw [← hsum_eq s, Finset.sum_div, Finset.sum_mul]; refine Finset.sum_le_sum fun m hm ↦ ?_
      have hms : m - 1 ≤ k := by have := (Finset.mem_Icc.mp hm).2; omega
      have hfx_nn : 0 ≤ f (x m) - f xStar :=
        sub_nonneg.mpr (hxStar_min (htraj.mem_of_le hclosed hf.1 hm))
      have ht_le_h : t m / B ≤ h m := by
        simp only [h, hg_nz m hm, ↓reduceIte]; exact div_le_div_of_nonneg_left
          (hs_nonneg _ hms) (norm_pos_iff.mpr (hg_nz m hm)) (hsubg_norm _ hms)
      exact (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hinf_eq ▸ Finset.inf'_le (fun j ↦ f (x j)) hm) _)
        (div_nonneg (hs_nonneg _ hms) hB_pos.le)).trans (mul_le_mul_of_nonneg_right ht_le_h hfx_nn)
    rw [hsq_eq] at htel; dsimp [x] at htel hsum_le; rw [le_div_iff₀ (by positivity)]
    have hmul : B * ((∑ i ∈ Finset.range (k + 1), s i) / B * (m0 - f xStar)) =
        (m0 - f xStar) * ∑ i ∈ Finset.range (k + 1), s i := by field_simp [hB_pos.ne']
    linarith [mul_le_mul_of_nonneg_left (by linarith :
      (∑ i ∈ Finset.range (k + 1), s i) / B * (m0 - f xStar) ≤
        (1 / 2) * (‖u 0 - xStar‖ ^ 2 + ∑ i ∈ Finset.range (k + 1), (s i) ^ 2)) hB_pos.le]

private lemma const_step_tail {m B c R ε : ℝ} {N : ℕ} (hB : 0 < B) (hε : 0 < ε)
    (hB_sq : B ^ 2 = c) (hN : c * R / ε ^ 2 ≤ (N : ℝ))
    (hrate : m ≤ B * (R + ∑ _i ∈ Finset.range (N + 1), (ε / B) ^ 2) /
        (2 * ∑ _i ∈ Finset.range (N + 1), (ε / B))) : m ≤ ε := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hrate
  have hR_le : B ^ 2 * R ≤ (N : ℝ) * ε ^ 2 := hB_sq.symm ▸ (div_le_iff₀ (sq_pos_of_pos hε)).mp hN
  refine hrate.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have h1 : B * (R + ((N + 1 : ℕ) : ℝ) * (ε / B) ^ 2) =
      (B ^ 2 * R + ((N + 1 : ℕ) : ℝ) * ε ^ 2) / B := by field_simp [hB.ne']
  have h2 : ε * (2 * (((N + 1 : ℕ) : ℝ) * (ε / B))) =
      (2 * ((N + 1 : ℕ) : ℝ) * ε ^ 2) / B := by field_simp [hB.ne']
  rw [h1, h2]; exact div_le_div_of_nonneg_right (by push_cast; nlinarith [sq_nonneg ε]) hB.le

/-- **Theorem 3 (`EMW_convergence`)**: convergence rate of the inner-loop algorithm over
$\mathbb{R}^{M_0}_+$. -/
theorem emw_inner_loop_convergence {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {g : Y → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hg_meas : Measurable g) (hg_int : Integrable g ν)
    (hf_meas : ∀ i, Measurable (f (θ₀ i))) (hf_nonneg : ∀ i, ∀ᵐ y ∂ν, 0 ≤ f (θ₀ i) y)
    (hf_int : ∀ i, Integrable (f (θ₀ i)) ν) (hf_one : ∀ i, ∫ y, f (θ₀ i) y ∂ν = 1)
    {Λ : ℕ → EuclideanSpace ℝ (Fin M₀)} {htilde : ℕ → ℝ} {k : ℕ}
    (hΛ0 : Λ 0 ∈ ProperCone.nonnegOrthant (Fin M₀))
    (hstep : ∀ i < k, Λ (i + 1) = innerDualNextStep ν f θ₀ g α (htilde i) (Λ i))
    (hh_nonneg : ∀ i ≤ k, 0 ≤ htilde i) (hh_sum : 0 < ∑ i ∈ Finset.range (k + 1), htilde i)
    {ΛStar : EuclideanSpace ℝ (Fin M₀)} (hΛStar_mem : ΛStar ∈ ProperCone.nonnegOrthant (Fin M₀))
    (hΛStar_min : IsMinOn (fun x ↦ dualObj ν f θ₀ g α (WithLp.ofLp x))
      (ProperCone.nonnegOrthant (Fin M₀) : Set (EuclideanSpace ℝ (Fin M₀))) ΛStar) :
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ dualObj ν f θ₀ g α (WithLp.ofLp (Λ i))) -
        dualObj ν f θ₀ g α (WithLp.ofLp ΛStar) ≤
      Real.sqrt (M₀ * max (1 - α) α) *
          (‖Λ 0 - ΛStar‖ ^ 2 + ∑ i ∈ Finset.range (k + 1), (htilde i) ^ 2) /
        (2 * ∑ i ∈ Finset.range (k + 1), htilde i) :=
  best_norm_subgrad_le_zero_idx
    (ProperCone.nonnegOrthant (Fin M₀) : Set (EuclideanSpace ℝ (Fin M₀)))
    (fun x ↦ dualObj ν f θ₀ g α (WithLp.ofLp x))
    k htilde Λ (fun i ↦ dualSubgrad ν f θ₀ α (kktInnerTest f θ₀ g (WithLp.ofLp (Λ i)))) ΛStar
    (Real.sqrt (M₀ * max (1 - α) α)) (ProperCone.nonnegOrthant (Fin M₀)).isClosed
    ((convexOn_dualObj α hg_meas hg_int hf_meas hf_int).subset (Set.subset_univ _)
      (ProperCone.nonnegOrthant (Fin M₀)).convex) hΛStar_mem hΛStar_min hΛ0
    (fun i _ ↦ inner_subgradient_mem_hilbertSubdiff α (Λ i) hg_meas hg_int hf_meas hf_int)
    (fun i hi ↦ by rw [hstep i hi, innerDualNextStep_eq_projNormSubgradStep]) hh_nonneg hh_sum
    (Real.sqrt_nonneg _) (fun _ _ ↦ dualSubgrad_norm_le_sqrt ⟨hα.1.le, hα.2.le⟩
      (kktInnerTest_mem_testSet _ hg_meas hf_meas) hf_nonneg hf_int hf_one)

/-- Constant-step complexity bound from Theorem 3 (`EMW_convergence`, lines 684–691). -/
theorem emw_inner_loop_const_step {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} [NeZero M₀]
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {g : Y → ℝ} {α ε : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hg_meas : Measurable g)
    (hg_int : Integrable g ν) (hf_meas : ∀ i, Measurable (f (θ₀ i)))
    (hf_nonneg : ∀ i, ∀ᵐ y ∂ν, 0 ≤ f (θ₀ i) y) (hf_int : ∀ i, Integrable (f (θ₀ i)) ν)
    (hf_one : ∀ i, ∫ y, f (θ₀ i) y ∂ν = 1) {Λ : ℕ → EuclideanSpace ℝ (Fin M₀)} {N : ℕ}
    (hΛ0 : Λ 0 ∈ ProperCone.nonnegOrthant (Fin M₀))
    (hstep : ∀ i < N,
      Λ (i + 1) = innerDualNextStep ν f θ₀ g α (ε / Real.sqrt (M₀ * max (1 - α) α)) (Λ i))
    {ΛStar : EuclideanSpace ℝ (Fin M₀)} (hΛStar_mem : ΛStar ∈ ProperCone.nonnegOrthant (Fin M₀))
    (hΛStar_min : IsMinOn (fun x ↦ dualObj ν f θ₀ g α (WithLp.ofLp x))
      (ProperCone.nonnegOrthant (Fin M₀) : Set (EuclideanSpace ℝ (Fin M₀))) ΛStar)
    (hN : max (1 - α) α * M₀ * ‖Λ 0 - ΛStar‖ ^ 2 / ε ^ 2 ≤ (N : ℝ)) :
    (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ dualObj ν f θ₀ g α (WithLp.ofLp (Λ i))) -
        dualObj ν f θ₀ g α (WithLp.ofLp ΛStar) ≤ ε := by
  have hM₀ : (0 : ℝ) < M₀ := Nat.cast_pos.mpr (NeZero.pos M₀)
  have hmax : 0 < max (1 - α) α := lt_max_of_lt_right hα.1
  have hB : 0 < Real.sqrt (M₀ * max (1 - α) α) := Real.sqrt_pos.mpr (mul_pos hM₀ hmax)
  exact const_step_tail hB hε (Real.sq_sqrt (mul_nonneg hM₀.le hmax.le))
    (by simpa only [mul_comm (M₀ : ℝ) (max (1 - α) α)] using hN)
    (emw_inner_loop_convergence hα hg_meas hg_int hf_meas hf_nonneg hf_int hf_one hΛ0 hstep
      (fun _ _ ↦ div_nonneg hε.le hB.le)
      (Finset.sum_pos (fun _ _ ↦ div_pos hε hB) Finset.nonempty_range_add_one)
      hΛStar_mem hΛStar_min)

/-- **Theorem 4 (`outer_loop_convergence`)**: convergence rate of the outer-loop algorithm over
$\Delta_{M_1}$. -/
theorem outer_loop_convergence {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} (hα : 0 ≤ α)
    (θ₁ : Fin M₁ → Θ) {φ_ah : Y → ℝ} (hφ_ah : φ_ah ∈ testSet Y)
    (hf_nonneg : ∀ j, ∀ᵐ y ∂ν, 0 ≤ f (θ₁ j) y) (hf_int : ∀ j, Integrable (f (θ₁ j)) ν)
    (hf_one : ∀ j, ∫ y, f (θ₁ j) y ∂ν = 1) {ω : ℕ → EuclideanSpace ℝ (Fin M₁)}
    {h : ℕ → ℝ} {φStar : ℕ → Y → ℝ} {k : ℕ} (hω0 : ω 0 ∈ Optimization.stdSimplex (Fin M₁))
    (hφStar_mem : ∀ i ≤ k, φStar i ∈ levelTestSet ν f Θ₀ α)
    (hφStar_max : ∀ i ≤ k,
      IsMaxOn (discreteWapDiff ν f θ₁ φ_ah (WithLp.ofLp (ω i)))
        (levelTestSet ν f Θ₀ α) (φStar i))
    (hstep : ∀ i < k,
      ω (i + 1) = outerWeightNextStep (h i) (outerSubgrad ν f θ₁ φ_ah (φStar i)) (ω i))
    (hh_nonneg : ∀ i ≤ k, 0 ≤ h i) (hh_sum : 0 < ∑ i ∈ Finset.range (k + 1), h i)
    {ωStar : EuclideanSpace ℝ (Fin M₁)} (hωStar_mem : ωStar ∈ Optimization.stdSimplex (Fin M₁))
    (hωStar_min : IsMinOn (fun x ↦ outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp x))
      (Optimization.stdSimplex (Fin M₁)) ωStar) :
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp (ω i))) -
        outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp ωStar) ≤
      Real.sqrt M₁ * (‖ω 0 - ωStar‖ ^ 2 + ∑ i ∈ Finset.range (k + 1), (h i) ^ 2) /
        (2 * ∑ i ∈ Finset.range (k + 1), h i) :=
  best_norm_subgrad_le_zero_idx (Optimization.stdSimplex (Fin M₁))
    (fun x ↦ outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp x)) k h ω
    (fun i ↦ outerSubgrad ν f θ₁ φ_ah (φStar i)) ωStar (Real.sqrt M₁)
    Optimization.isClosed_stdSimplex
    ((convexOn_outerObj hα θ₁ hφ_ah hf_int).subset (Set.subset_univ _)
      Optimization.convex_stdSimplex) hωStar_mem hωStar_min hω0
    (fun i hi ↦ outer_subgradient_mem_hilbertSubdiff (ω i) hφ_ah hf_int
      (hφStar_mem i hi) (hφStar_max i hi))
    (fun i hi ↦ by rw [hstep i hi, outerWeightNextStep_eq_projNormSubgradStep])
    hh_nonneg hh_sum (Real.sqrt_nonneg M₁)
    (fun i hi ↦ outerSubgrad_norm_le hφ_ah (mem_levelTestSet_iff.mp (hφStar_mem i hi)).1
      hf_nonneg hf_int hf_one)

/-- Constant-step complexity bound from Theorem 4 (`outer_loop_convergence`, lines 712–719). -/
theorem outer_loop_const_step {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (θ₁ : Fin M₁ → Θ) {φ_ah : Y → ℝ} (hφ_ah : φ_ah ∈ testSet Y)
    (hf_nonneg : ∀ j, ∀ᵐ y ∂ν, 0 ≤ f (θ₁ j) y) (hf_int : ∀ j, Integrable (f (θ₁ j)) ν)
    (hf_one : ∀ j, ∫ y, f (θ₁ j) y ∂ν = 1) {ω : ℕ → EuclideanSpace ℝ (Fin M₁)}
    {φStar : ℕ → Y → ℝ} {N : ℕ} (hω0 : ω 0 ∈ Optimization.stdSimplex (Fin M₁))
    (hφStar_mem : ∀ i ≤ N, φStar i ∈ levelTestSet ν f Θ₀ α)
    (hφStar_max : ∀ i ≤ N,
      IsMaxOn (discreteWapDiff ν f θ₁ φ_ah (WithLp.ofLp (ω i)))
        (levelTestSet ν f Θ₀ α) (φStar i))
    (hstep : ∀ i < N,
      ω (i + 1) = outerWeightNextStep (ε / Real.sqrt M₁)
        (outerSubgrad ν f θ₁ φ_ah (φStar i)) (ω i))
    {ωStar : EuclideanSpace ℝ (Fin M₁)} (hωStar_mem : ωStar ∈ Optimization.stdSimplex (Fin M₁))
    (hωStar_min : IsMinOn (fun x ↦ outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp x))
      (Optimization.stdSimplex (Fin M₁)) ωStar)
    (hN : (M₁ : ℝ) * ‖ω 0 - ωStar‖ ^ 2 / ε ^ 2 ≤ (N : ℝ)) :
    (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp (ω i))) -
        outerObj ν f Θ₀ α θ₁ φ_ah (WithLp.ofLp ωStar) ≤ ε := by
  have hM₁ : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (NeZero.pos M₁); have hB := Real.sqrt_pos.mpr hM₁
  exact const_step_tail hB hε (Real.sq_sqrt hM₁.le) hN
    (outer_loop_convergence hα θ₁ hφ_ah hf_nonneg hf_int hf_one hω0 hφStar_mem hφStar_max hstep
      (fun _ _ ↦ div_nonneg hε.le hB.le)
      (Finset.sum_pos (fun _ _ ↦ div_pos hε hB) Finset.nonempty_range_add_one)
      hωStar_mem hωStar_min)

end Papers.arxiv_2512_19843
