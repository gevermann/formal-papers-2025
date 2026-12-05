module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Immersion.Basic
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Manifold.RegularValue.Open
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Singular Integrals with Degenerate Denominators: Basic Definitions

Core geometric and analytic definitions for Alexey Elokhin, *Asymptotics for a class of singular
integrals of quotients with highly degenerate denominators* (`arXiv:2509.21604v1`), Section 1.1:
the zero-level set $\Sigma = \Omega^{-1}(\{0\})$, the critical zero locus
$\Psi = \{x \in \Sigma : d\Omega(x) = 0\}$, the regular hypersurface
$\Sigma_0 = \Sigma \setminus \Psi$ equipped with its induced Riemannian metric and volume measure,
the gradient degeneracy condition $\|d\Omega(b)\|_g \geq C \mathrm{dist}(a, b)^q$, the
oscillatory singular integrals $I^A_\nu$, $I^B_\nu$, $I_\nu$, the limiting hypersurface integral
$I_0$, and the logarithmic threshold factor $\chi_{a,b}(r)$.

## Main declarations

* `Papers.arxiv_2509_21604.zeroLevelSet`: the zero-level set $\Sigma = \Omega^{-1}(\{0\})$.
* `Papers.arxiv_2509_21604.criticalZeroSet`: the critical zero set $\Psi$.
* `Papers.arxiv_2509_21604.regularZeroSet`: the regular zero locus
  $\Sigma_0 = \Sigma \setminus \Psi$.
* `Papers.arxiv_2509_21604.HasDegeneracyLowerBound`: the local gradient lower bound
  $\|d\Omega(b)\|_g \geq C \mathrm{dist}(a, b)^q$ near each $a \in \Psi$.
* `Papers.arxiv_2509_21604.chiFactor`: the threshold factor $\chi_{a,b}(r)$.
* `Papers.arxiv_2509_21604.singularIntegral`, `singularIntegralA`, `singularIntegralB`: the
  singular integrals $I_\nu$, $I^A_\nu$, and $I^B_\nu$.
* `Papers.arxiv_2509_21604.regularZeroVolume`, `asymptoticIntegral`: the induced Riemannian
  volume measure on $\Sigma_0$ and the limiting integral $I_0$.

## Source correspondence

* Section 1.1:
  `integrals_en_7_.tex` lines 53–102.

## Formalization notes

None.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
open scoped Bundle ContDiff ENNReal Manifold Topology

noncomputable section

namespace Papers.arxiv_2509_21604

/-! ### Logarithmic threshold factor `χ_{a,b}(r)` -/

/-- The logarithmic threshold factor `\chi_{a,b}(r)`: equal to `1` when `a ≠ b`, and `|\ln r|`
when `a = b` (`integrals_en_7_.tex`, Section 1.1). -/
def chiFactor (a b r : ℝ) : ℝ :=
  if a ≠ b then 1 else |Real.log r|

/-- Unfolding lemma for `chiFactor`. -/
theorem chiFactor_def (a b r : ℝ) :
    chiFactor a b r = if a ≠ b then 1 else |Real.log r| :=
  rfl

/-- Evaluation of `chiFactor` when the two indices differ. -/
@[simp]
theorem chiFactor_of_ne {a b : ℝ} (h : a ≠ b) (r : ℝ) : chiFactor a b r = 1 := by
  rw [chiFactor_def, ite_eq_left]
  exact fun h' ↦ h h'

/-- Evaluation of `chiFactor` on the diagonal `a = b`. -/
@[simp]
theorem chiFactor_self (a r : ℝ) : chiFactor a a r = |Real.log r| := by
  rw [chiFactor_def, ite_eq_right]
  exact fun h ↦ h rfl

/-- `chiFactor` is always nonnegative. -/
theorem chiFactor_nonneg (a b r : ℝ) : 0 ≤ chiFactor a b r := by
  rw [chiFactor_def]
  split_ifs
  · exact zero_le_one
  · exact abs_nonneg _

/-- For `r ∈ (0, 1 / 2]`, `chiFactor a b r` is bounded below by `Real.log 2 > 0`. -/
theorem log_two_le_chiFactor {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) (a b : ℝ) :
    Real.log 2 ≤ chiFactor a b r := by
  rw [chiFactor_def]
  split_ifs
  · have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hlog : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]
      exact h2
    exact hlog
  · have hlog_le : Real.log r ≤ Real.log (1 / 2) := Real.log_le_log hr0 hr
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hlog_le
    have hpos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have habs : -Real.log r ≤ |Real.log r| := neg_le_abs _
    linarith

/-- Rescaling the argument by `κ * ν ^ (1 / (2 * q))` preserves the upper bound in terms of
`chiFactor d (4 * q) ν` for `ν ∈ (0, 1 / 2]`. -/
theorem chiFactor_scale_rpow_le {d q κ : ℝ} (hq : 1 ≤ q) (hκ : 0 < κ) :
    ∃ C > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      chiFactor d (4 * q) (κ * ν ^ (1 / (2 * q))) ≤ C * chiFactor d (4 * q) ν := by
  by_cases hdq : d ≠ 4 * q
  · refine ⟨1, zero_lt_one, fun {_} _ _ ↦ ?_⟩
    simp [hdq]
  · push Not at hdq
    subst hdq
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp_pos : 0 < 1 / (2 * q) := by positivity
    let C : ℝ := |Real.log κ| / Real.log 2 + 1 / (2 * q)
    have hC : 0 < C := by
      have : 0 ≤ |Real.log κ| / Real.log 2 := div_nonneg (abs_nonneg _) hlog2.le
      linarith
    refine ⟨C, hC, fun {ν} hν0 hν ↦ ?_⟩
    simp only [chiFactor_self]
    have hpow_pos : 0 < ν ^ (1 / (2 * q)) := Real.rpow_pos_of_pos hν0 _
    rw [Real.log_mul hκ.ne' hpow_pos.ne', Real.log_rpow hν0]
    have hlogν_bound : Real.log 2 ≤ |Real.log ν| := by
      simpa using log_two_le_chiFactor hν0 hν (4 * q) (4 * q)
    calc |Real.log κ + 1 / (2 * q) * Real.log ν|
        ≤ |Real.log κ| + |1 / (2 * q) * Real.log ν| := abs_add_le _ _
      _ = |Real.log κ| + 1 / (2 * q) * |Real.log ν| := by
          rw [abs_mul, abs_of_pos hexp_pos]
      _ ≤ (|Real.log κ| / Real.log 2) * |Real.log ν| + 1 / (2 * q) * |Real.log ν| := by
          gcongr
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
          exact mul_le_mul_of_nonneg_left hlogν_bound (abs_nonneg _)
      _ = C * |Real.log ν| := by ring

/-! ### Zero-level sets, degeneracy condition, and singular integrals on manifolds -/

section ZeroSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [TopologicalSpace M] in
/-- The zero-level set `\Sigma = \Omega^{-1}(\{0\})` of a real-valued function `\Omega` on `M`. -/
def zeroLevelSet (Ω : M → ℝ) : Set M :=
  Ω ⁻¹' {0}

omit [TopologicalSpace M] in
/-- Membership in `zeroLevelSet`. -/
@[simp]
theorem mem_zeroLevelSet {Ω : M → ℝ} {x : M} : x ∈ zeroLevelSet Ω ↔ Ω x = 0 :=
  Set.mem_singleton_iff

/-- The critical zero set `\Psi = \{x \in \Sigma : d\Omega(x) = 0\}`. -/
def criticalZeroSet (I : ModelWithCorners ℝ E H) (Ω : M → ℝ) : Set M :=
  {x ∈ zeroLevelSet Ω | mvfderiv I Ω x = 0}

/-- Membership in `criticalZeroSet`. -/
@[simp]
theorem mem_criticalZeroSet (I : ModelWithCorners ℝ E H) {Ω : M → ℝ} {x : M} :
    x ∈ criticalZeroSet I Ω ↔ Ω x = 0 ∧ mvfderiv I Ω x = 0 :=
  Iff.rfl

/-- The regular zero locus `\Sigma_0 = \Sigma \setminus \Psi`. -/
def regularZeroSet (I : ModelWithCorners ℝ E H) (Ω : M → ℝ) : Set M :=
  zeroLevelSet Ω \ criticalZeroSet I Ω

/-- Membership in `regularZeroSet`. -/
@[simp]
theorem mem_regularZeroSet (I : ModelWithCorners ℝ E H) {Ω : M → ℝ} {x : M} :
    x ∈ regularZeroSet I Ω ↔ Ω x = 0 ∧ mvfderiv I Ω x ≠ 0 := by
  simp only [regularZeroSet, Set.mem_sdiff, mem_zeroLevelSet, mem_criticalZeroSet, not_and]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, h1 h0⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, fun _ ↦ h1⟩⟩

/-- Every point of `regularZeroSet I Ω` has nonzero differential. -/
theorem regularZeroSet_subset_noncritical (I : ModelWithCorners ℝ E H) (Ω : M → ℝ) :
    regularZeroSet I Ω ⊆ {x : M | mvfderiv I Ω x ≠ 0} :=
  fun _ hx ↦ ((mem_regularZeroSet I).mp hx).2

end ZeroSets

section RegularSubmanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 5 M]

/-- The open locus where `d\Omega(x) ≠ 0`, for a `C^5` function `\Omega`. -/
def noncriticalSet (I : ModelWithCorners ℝ E H) (Ω : M → ℝ) : Set M :=
  {x : M | mvfderiv I Ω x ≠ 0}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 5 M] in
/-- For a scalar function `\Omega : M → ℝ`, `IsRegularPoint I 𝓘(ℝ) Ω x` holds iff
`mvfderiv I Ω x ≠ 0`. -/
theorem isRegularPoint_iff_mvfderiv_ne_zero {Ω : M → ℝ} {x : M} :
    IsRegularPoint I 𝓘(ℝ) Ω x ↔ mvfderiv I Ω x ≠ 0 := by
  rw [isRegularPoint_iff_surjective_mvfderiv]
  refine ⟨fun hsurj h0 ↦ ?_, fun hne y ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hsurj 1
    simp [h0] at hv
  · obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hne
    refine ⟨(y / mvfderiv I Ω x v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- For a `C^5` function `\Omega`, the locus where `d\Omega(x) ≠ 0` is open. -/
theorem isOpen_noncriticalSet {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) :
    IsOpen (noncriticalSet I Ω) := by
  have : IsManifold I 1 M := IsManifold.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)
  have heq : noncriticalSet I Ω = {x : M | IsRegularPoint I 𝓘(ℝ) Ω x} := by
    ext x
    exact isRegularPoint_iff_mvfderiv_ne_zero.symm
  rw [heq]
  exact isOpen_setOf_isRegularPoint hΩ (by norm_cast)

/-- The open submanifold of points where `d\Omega(x) ≠ 0`. -/
def noncriticalOpens {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) : TopologicalSpace.Opens M :=
  ⟨noncriticalSet I Ω, isOpen_noncriticalSet hΩ⟩

/-- The regular zero locus `\Sigma_0` identified with the zero fibre of `\Omega` restricted to
`noncriticalOpens hΩ`. -/
def regularZeroFiberEquiv {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) :
    regularZeroSet I Ω ≃ {x : noncriticalOpens hΩ // Ω x.1 = 0} where
  toFun x := ⟨⟨x.1, ((mem_regularZeroSet I).mp x.2).2⟩, ((mem_regularZeroSet I).mp x.2).1⟩
  invFun x := ⟨x.1.1, (mem_regularZeroSet I).mpr ⟨x.2, x.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Homeomorphism identifying `regularZeroSet I Ω` with `{x : noncriticalOpens hΩ // Ω x.1 = 0}`. -/
def regularZeroFiberHomeomorph {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) :
    regularZeroSet I Ω ≃ₜ {x : noncriticalOpens hΩ // Ω x.1 = 0} where
  toEquiv := regularZeroFiberEquiv hΩ
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- On `noncriticalOpens hΩ`, `0` is a regular value of `\Omega`. -/
theorem isRegularValue_noncriticalSet {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) :
    IsRegularValue I 𝓘(ℝ) (fun x : noncriticalOpens hΩ ↦ Ω x.1) 0 := by
  have : IsManifold I 1 M := IsManifold.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)
  let U := noncriticalOpens hΩ
  rw [isRegularValue_iff]
  intro x _
  rw [isRegularPoint_iff_mvfderiv_ne_zero]
  have hsub : mvfderiv I (fun y : U ↦ Ω y.1) x =
      (mvfderiv I Ω x.1).comp (mfderiv I I (Subtype.val : U → M) x) := by
    have hΩat : MDifferentiableAt I 𝓘(ℝ) Ω x.1 :=
      (hΩ x.1).mdifferentiableAt (by norm_cast)
    have hval : MDifferentiableAt I I (Subtype.val : U → M) x :=
      (contMDiff_subtype_val (U := U) x).mdifferentiableAt one_ne_zero
    exact mvfderiv_comp x hΩat hval
  obtain ⟨A, hA⟩ := (isLocalDiffeomorph_subtype_val (I := I) (n := 1)
    (U := U) x).isInvertible_mfderiv one_ne_zero
  intro h0
  apply x.2
  ext v
  have h1 : mvfderiv I (fun y : U ↦ Ω y.1) x (A.symm v) = 0 := by
    rw [h0]
    rfl
  rw [hsub, ContinuousLinearMap.comp_apply, ← hA, ContinuousLinearEquiv.coe_coe,
    A.apply_symm_apply] at h1
  exact h1

/-- Canonical `(d - 1)`-dimensional `ChartedSpace` structure on `regularZeroSet I Ω` transported
from the regular zero fibre in `noncriticalOpens hΩ`. -/
@[instance_reducible]
def regularZeroChartedSpace {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) :
    ChartedSpace (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) (regularZeroSet I Ω) :=
  let U := noncriticalOpens hΩ
  have hΩU : ContMDiff I 𝓘(ℝ) 5 (fun x : U ↦ Ω x.1) := hΩ.comp contMDiff_subtype_val
  have hreg : IsRegularValue I 𝓘(ℝ) (fun x : U ↦ Ω x.1) 0 := isRegularValue_noncriticalSet hΩ
  have hc0 : (𝓘(ℝ, ℝ)).IsInteriorPoint (0 : ℝ) := by
    simp [ModelWithCorners.isInteriorPoint_iff]
  let := regularFiberChartedSpace (by norm_cast : (1 : ℕ∞ω) ≤ 5) hΩU hc0 hreg
  (regularZeroFiberHomeomorph hΩ).pullbackChartedSpace

/-- `regularZeroSet I Ω` with `regularZeroChartedSpace hΩ` is a `C^5` manifold of dimension
`finrank ℝ E - 1`. -/
theorem isManifold_regularZeroSet {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) :
    let := regularZeroChartedSpace hΩ
    IsManifold 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) 5 (regularZeroSet I Ω) := by
  let U := noncriticalOpens hΩ
  have hΩU : ContMDiff I 𝓘(ℝ) 5 (fun x : U ↦ Ω x.1) := hΩ.comp contMDiff_subtype_val
  have hreg : IsRegularValue I 𝓘(ℝ) (fun x : U ↦ Ω x.1) 0 := isRegularValue_noncriticalSet hΩ
  have hc0 : (𝓘(ℝ, ℝ)).IsInteriorPoint (0 : ℝ) := by
    simp [ModelWithCorners.isInteriorPoint_iff]
  let := regularFiberChartedSpace (by norm_cast : (1 : ℕ∞ω) ≤ 5) hΩU hc0 hreg
  have := isManifold_regularFiber (by norm_cast : (1 : ℕ∞ω) ≤ 5) hΩU hc0 hreg
  exact (regularZeroFiberHomeomorph hΩ).pullback_isManifold
    𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) 5

/-- The inclusion `Subtype.val : regularZeroSet I Ω → M` is a `C^5` smooth embedding. -/
theorem isSmoothEmbedding_coe_regularZeroSet {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) :
    let := regularZeroChartedSpace hΩ
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) I 5
      (Subtype.val : regularZeroSet I Ω → M) := by
  let _ := regularZeroChartedSpace hΩ
  let U := noncriticalOpens hΩ
  have hΩU : ContMDiff I 𝓘(ℝ) 5 (fun x : U ↦ Ω x.1) := hΩ.comp contMDiff_subtype_val
  have hreg : IsRegularValue I 𝓘(ℝ) (fun x : U ↦ Ω x.1) 0 := isRegularValue_noncriticalSet hΩ
  have hc0 : (𝓘(ℝ, ℝ)).IsInteriorPoint (0 : ℝ) := by
    simp [ModelWithCorners.isInteriorPoint_iff]
  let _ := regularFiberChartedSpace (by norm_cast : (1 : ℕ∞ω) ≤ 5) hΩU hc0 hreg
  have _ := isManifold_regularFiber (by norm_cast : (1 : ℕ∞ω) ≤ 5) hΩU hc0 hreg
  have _ := isManifold_regularZeroSet hΩ
  have h1 := isSmoothEmbedding_coe_regularFiber (by norm_cast : (1 : ℕ∞ω) ≤ 5) hΩU hc0 hreg
  let e := regularZeroFiberHomeomorph hΩ
  let d := e.pullbackDiffeomorph 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) 5
  have hcomp : (Subtype.val : regularZeroSet I Ω → M) =
      (Subtype.val : U → M) ∘ ((Subtype.val : {x : U // Ω x.1 = 0} → U) ∘ d) := by
    ext y
    change y.1 = (d y).1.1
    have hd_coe : (d y : {x : U // Ω x.1 = 0}) = e y :=
      congrFun (Homeomorph.coe_pullbackDiffeomorph
        (I := 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)) (n := 5) e) y
    rw [hd_coe]
    rfl
  rw [hcomp]
  exact (isSmoothEmbedding_subtypeVal_comp_iff (U := U)).2
    ⟨isImmersion_comp_diffeomorph d h1.isImmersion,
      h1.isEmbedding.comp d.toHomeomorph.isEmbedding⟩

end RegularSubmanifold

section RiemannianDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian covector norm `\|d\Omega(x)\|_g` at `x \in M`, realized via the fibrewise
Fréchet–Riesz dual of `mvfderiv I Ω x`. -/
def covectorNormGrad (Ω : M → ℝ) (x : M) : ℝ :=
  ‖rieszDual (I := I) x (mvfderiv I Ω x)‖

/-- `covectorNormGrad` is nonnegative. -/
theorem covectorNormGrad_nonneg (Ω : M → ℝ) (x : M) :
    0 ≤ covectorNormGrad (I := I) Ω x :=
  norm_nonneg _

/-- `covectorNormGrad` vanishes iff `mvfderiv I Ω x = 0`. -/
@[simp]
theorem covectorNormGrad_eq_zero_iff (Ω : M → ℝ) (x : M) :
    covectorNormGrad (I := I) Ω x = 0 ↔ mvfderiv I Ω x = 0 := by
  simp only [covectorNormGrad, norm_eq_zero, LinearIsometryEquiv.map_eq_zero_iff]

/-- The degeneracy lower bound `\eqref{grad_cond_manifold}`: for every critical zero
`a \in \Psi`, there exists a neighborhood `U` of `a` such that
`\|d\Omega(b)\|_g \geq C \mathrm{dist}(a, b)^q` for all `b \in U`. -/
def HasDegeneracyLowerBound [PseudoEMetricSpace M] (Ω : M → ℝ) (C q : ℝ) : Prop :=
  ∀ a ∈ criticalZeroSet I Ω, ∃ U ∈ 𝓝 a, ∀ b ∈ U,
    C * (edist a b).toReal ^ q ≤ covectorNormGrad (I := I) Ω b

/-- Uniform degeneracy lower bound for parameter-dependent functions `\Omega : \mathcal{K} → M → ℝ`
(`integrals_en_7_.tex`, Remark 1.2). -/
def HasUniformDegeneracyLowerBound {K : Type*} [PseudoEMetricSpace M]
    (Ω : K → M → ℝ) (C q : ℝ) : Prop :=
  ∀ k : K, ∀ a ∈ criticalZeroSet I (Ω k), ∃ U ∈ 𝓝 a, ∀ b ∈ U,
    C * (edist a b).toReal ^ q ≤ covectorNormGrad (I := I) (Ω k) b

variable (I M) in
/-- The normalized singular oscillatory integral `I_\nu`:
`I_\nu = \int_{\mathcal{M}} \frac{F(x) \cos(\rho \nu^{-1} \Omega(x))}{\Omega(x)^2 + \nu^2} dV_g(x)`.
-/
def singularIntegral [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (F Ω : M → ℝ) (ρ ν : ℝ) : ℝ :=
  ∫ x, (F x * Real.cos (ρ * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2) ∂TauCeti.riemannianVolume I M

variable (I M) in
/-- The first singular integral `I^A_\nu` from `\label{int_study}` with damping profile
`\Gamma_A`. -/
def singularIntegralA [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (F Ω ΓA : M → ℝ) (ν : ℝ) : ℝ :=
  ∫ x, F x / (Ω x ^ 2 + ν ^ 2 * ΓA x ^ 2) ∂TauCeti.riemannianVolume I M

variable (I M) in
/-- The second singular integral `I^B_\nu` from `\label{int_study}` with constant damping
`\Gamma_B`. -/
def singularIntegralB [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (F Ω : M → ℝ) (ΓB ρ ν : ℝ) : ℝ :=
  ∫ x, (F x * Real.cos (ρ * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2 * ΓB ^ 2) ∂TauCeti.riemannianVolume I M

/-- Induced `C^2` Riemannian metric on `regularZeroSet I Ω` pulled back from a `C^2` Riemannian
metric `g` on `M` along the inclusion map. -/
def regularZeroRiemannianMetric [I.Boundaryless] [IsManifold I 5 M]
    (g : ContMDiffRiemannianMetric I 2 E (fun x : M ↦ TangentSpace I x))
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) :
    let := regularZeroChartedSpace hΩ
    have : IsManifold 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) 1 (regularZeroSet I Ω) :=
      (isManifold_regularZeroSet hΩ).of_le (by norm_cast)
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) 2
      (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) (fun y : regularZeroSet I Ω ↦
        TangentSpace 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) y) := by
  let _ := regularZeroChartedSpace hΩ
  have _ := isManifold_regularZeroSet hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) 1 (regularZeroSet I Ω) :=
    (isManifold_regularZeroSet hΩ).of_le (by norm_cast)
  have hemb := isSmoothEmbedding_coe_regularZeroSet hΩ
  exact g.pullback (Subtype.val : regularZeroSet I Ω → M)
    (hemb.contMDiff.of_le (by norm_cast : (2 + 1 : ℕ∞ω) ≤ 5))
    (fun y ↦ hemb.isImmersion.mfderiv_injective (by norm_cast) y)

/-- The induced Riemannian volume measure on `regularZeroSet I Ω`. -/
def regularZeroVolume [I.Boundaryless] [IsManifold I 5 M] [SecondCountableTopology M]
    (g : ContMDiffRiemannianMetric I 2 E (fun x : M ↦ TangentSpace I x))
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) :
    let := borel (regularZeroSet I Ω)
    Measure (regularZeroSet I Ω) := by
  let _ := regularZeroChartedSpace hΩ
  have _ := isManifold_regularZeroSet hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) 1 (regularZeroSet I Ω) :=
    (isManifold_regularZeroSet hΩ).of_le (by norm_cast)
  let _ : MeasurableSpace (regularZeroSet I Ω) := borel (regularZeroSet I Ω)
  have _ : BorelSpace (regularZeroSet I Ω) := ⟨rfl⟩
  let _ : RiemannianBundle (fun y : regularZeroSet I Ω ↦
      TangentSpace 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) y) :=
    ⟨(regularZeroRiemannianMetric g hΩ).toRiemannianMetric⟩
  have h2 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) 2
      (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)
      (fun y : regularZeroSet I Ω ↦ TangentSpace 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) y) :=
    ⟨fun y ↦ (regularZeroRiemannianMetric g hΩ).inner y,
      (regularZeroRiemannianMetric g hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
  have _ : IsContinuousRiemannianBundle (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)
      (fun y : regularZeroSet I Ω ↦ TangentSpace 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) y) :=
    (h2.of_le (zero_le_two)).toIsContinuousRiemannianBundle
  exact TauCeti.riemannianVolume
    𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) (regularZeroSet I Ω)

variable (I M) in
/-- The asymptotic hypersurface integral `I_0`:
`I_0 = \pi \int_{\Sigma_0} \frac{F \omega_{\Sigma_0}}{\|d\Omega\|_g}`. -/
def asymptoticIntegral [I.Boundaryless] [IsManifold I 5 M] [SecondCountableTopology M]
    (g : ContMDiffRiemannianMetric I 2 E (fun x : M ↦ TangentSpace I x))
    (F Ω : M → ℝ) (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) : ℝ :=
  Real.pi * ∫ y : regularZeroSet I Ω,
    F y.1 / covectorNormGrad (I := I) Ω y.1 ∂regularZeroVolume g hΩ

/-! ### Exact reductions from `I^A_\nu` and `I^B_\nu` to `I_\nu` (`Section 1.1`) -/

/-- Exact reduction of `I^A_\nu` with positive `\Gamma_A` to `I_\nu` with `\rho = 0`, `\tilde{F}
= F / \Gamma_A^2`, and
`\tilde{\Omega} = \Omega / \Gamma_A`. -/
theorem singularIntegralA_eq_singularIntegral [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F Ω ΓA : M → ℝ} (hΓ : ∀ x, ΓA x ≠ 0) (ν : ℝ) :
    singularIntegralA I M F Ω ΓA ν =
      singularIntegral I M (fun x ↦ F x / ΓA x ^ 2) (fun x ↦ Ω x / ΓA x) 0 ν := by
  simp only [singularIntegralA, singularIntegral, zero_mul, Real.cos_zero, mul_one]
  congr 1 with x
  have hΓ2 : ΓA x ^ 2 ≠ 0 := pow_ne_zero 2 (hΓ x)
  field_simp [hΓ x]

/-- Exact reduction of `I^B_\nu` with nonzero constant `\Gamma_B` to `I_\nu` with `\tilde{F} = F
/ \Gamma_B^2`, `\tilde{\Omega} = \Omega / \Gamma_B`,
and `\tilde{\rho} = \rho \Gamma_B`. -/
theorem singularIntegralB_eq_singularIntegral [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F Ω : M → ℝ} {ΓB : ℝ} (hΓ : ΓB ≠ 0) (ρ ν : ℝ) :
    singularIntegralB I M F Ω ΓB ρ ν =
      singularIntegral I M (fun x ↦ F x / ΓB ^ 2) (fun x ↦ Ω x / ΓB) (ρ * ΓB) ν := by
  simp only [singularIntegralB, singularIntegral]
  congr 1 with x
  have hΓ2 : ΓB ^ 2 ≠ 0 := pow_ne_zero 2 hΓ
  have hcos : ρ * ΓB * ν⁻¹ * (Ω x / ΓB) = ρ * ν⁻¹ * Ω x := by field_simp [hΓ]
  rw [hcos]
  field_simp [hΓ]

end RiemannianDefinitions

section CriticalZeroFiniteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### Finiteness of the critical zero set `\Psi` on compact manifolds -/

/-- Under `HasDegeneracyLowerBound I Ω C q` with `C > 0` and `q ≥ 1`, every critical zero
`a \in \Psi` is isolated in `\Psi`. -/
theorem isolated_criticalZeroSet
    {Ω : M → ℝ} {C q : ℝ} (hC : 0 < C)
    (hdeg : HasDegeneracyLowerBound (I := I) Ω C q) {a : M} (ha : a ∈ criticalZeroSet I Ω) :
    ∀ᶠ b in 𝓝 a, b ∈ criticalZeroSet I Ω → b = a := by
  obtain ⟨U, hU, hbound⟩ := hdeg a ha
  filter_upwards [hU] with b hbU hbΨ
  by_contra hne
  have hdist_pos : 0 < dist a b := dist_pos.mpr (Ne.symm hne)
  have hed : (edist a b).toReal = dist a b := dist_edist a b ▸ rfl
  have hle := hbound b hbU
  rw [hed,
    (covectorNormGrad_eq_zero_iff (I := I) Ω b).mpr ((mem_criticalZeroSet I).mp hbΨ).2] at hle
  have hrpow_pos : 0 < dist a b ^ q := Real.rpow_pos_of_pos hdist_pos q
  linarith [mul_pos hC hrpow_pos]

/-- On a compact Riemannian manifold, the critical zero set `\Psi` is closed and hence finite
under the degeneracy condition `\eqref{grad_cond_manifold}`. -/
theorem finite_criticalZeroSet [CompactSpace M]
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) {C q : ℝ} (hC : 0 < C)
    (hdeg : HasDegeneracyLowerBound (I := I) Ω C q) :
    (criticalZeroSet I Ω).Finite := by
  have hclosed : IsClosed (criticalZeroSet I Ω) := by
    have hreg : IsClosed {x : M | ¬ IsRegularPoint I 𝓘(ℝ) Ω x} :=
      (isOpen_setOf_isRegularPoint hΩ (by norm_cast)).isClosed_compl
    have heq : criticalZeroSet I Ω =
        zeroLevelSet Ω ∩ {x : M | ¬ IsRegularPoint I 𝓘(ℝ) Ω x} := by
      ext x
      simp [isRegularPoint_iff_mvfderiv_ne_zero]
    rw [heq]
    exact (isClosed_singleton.preimage hΩ.continuous).inter hreg
  have hcomp : IsCompact (criticalZeroSet I Ω) := hclosed.isCompact
  have hdisc : DiscreteTopology (criticalZeroSet I Ω) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨a, ha⟩
    rw [isOpen_singleton_iff_nhds_eq_pure]
    refine le_antisymm ?_ (pure_le_nhds _)
    rw [nhds_induced, Filter.le_pure_iff, Filter.mem_comap]
    obtain ⟨V, hV, hVopen, haV⟩ :=
      _root_.eventually_nhds_iff.mp (isolated_criticalZeroSet hC hdeg ha)
    refine ⟨V, hVopen.mem_nhds haV, ?_⟩
    rintro ⟨b, hb⟩ hbV
    simp only [Set.mem_singleton_iff, Subtype.mk.injEq]
    exact hV b hbV hb
  exact hcomp.finite (isDiscrete_iff_discreteTopology.mpr hdisc)

end CriticalZeroFiniteness

end Papers.arxiv_2509_21604
