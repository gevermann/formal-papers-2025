module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangti Jin, Fengru Wang, Jun Zou, "A Stable
   Iterative Direct Sampling Method for Elliptic Inverse Problems with Partial Cauchy Data",
   arXiv:2511.08171, https://arxiv.org/abs/2511.08171. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Problem Formulation, Full-Data IDSM, and Data Completion

Formalizes Sections 2, 3, and 4.1 of Jin, Wang, and Zou (`arXiv:2511.08171v1`) on genuine
first-order Sobolev spaces `W^{1,2}(Ω)`, Euclidean boundary trace `L²(∂Ω, σ_∂)`, and `L^∞(Ω)`
over a bounded Lipschitz domain `Ω ⊆ ℝ^d`.

## Main declarations

* `Papers.«arxiv-2511.08171».admissibleSet`, `Papers.«arxiv-2511.08171».boxProj`,
  `Papers.«arxiv-2511.08171».piecewiseInclusion`: admissible parameter set `S`, box projection
  `𝒫_{[a,b]}`, and piecewise-constant inclusion representation.
* `Papers.«arxiv-2511.08171».linftyMulL2`, `Papers.«arxiv-2511.08171».boundaryIndicatorMulL`,
  `Papers.«arxiv-2511.08171».traceOp`, `Papers.«arxiv-2511.08171».traceD`,
  `Papers.«arxiv-2511.08171».traceN`: full and partial boundary trace operators and orthogonal
  `L²(Γ)` splitting.
* `Papers.«arxiv-2511.08171».IsForwardSolution`, `Papers.«arxiv-2511.08171».backgroundSolution`,
  `Papers.«arxiv-2511.08171».forwardOp`, `Papers.«arxiv-2511.08171».scatteringField_eq_forwardOp`,
  `Papers.«arxiv-2511.08171».forwardAdjointL2`, `Papers.«arxiv-2511.08171».gramianL2`: forward
  linearization, scattering field identity, `L²(Γ)` adjoint, and Gramian.
* `Papers.«arxiv-2511.08171».completedData`, `Papers.«arxiv-2511.08171».completedScattering`,
  `Papers.«arxiv-2511.08171».fullDataIndexUpdate`: full-data fixed-point scheme and partial-data
  completion.
* `Papers.«arxiv-2511.08171».dotBackgroundOp`, `Papers.«arxiv-2511.08171».dotConductivityOp`,
  `Papers.«arxiv-2511.08171».dotPotentialOp`,
  `Papers.«arxiv-2511.08171».isCoercive_dotBackgroundOp`,
  `Papers.«arxiv-2511.08171».isCoercive_dotTotalOp`: weak-form diffuse optical tomography (DOT)
  operators and coercivity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.08171v1`) Sections 2, 3,
and 4.1 (`sec:PRO`, `sec:MAT`, `subsec:dc`, equations `eqn1`, `eqn2`, `eqn3`, `eqn5`, `eqn6`,
`eqn7`, `eqn8`, `eqn9`, `eqn11`, `eqn31`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_08171

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1: Ambient Sobolev, Boundary, and Parameter Spaces -/

section Spaces

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Lebesgue volume restricted to an open domain `Ω ⊆ ℝ^d`. -/
abbrev VolMeasure {d : ℕ} (Ω : Opens (Euclid d)) : Measure (Euclid d) :=
  volume.restrict (Ω : Set (Euclid d))

/-- Euclidean `(d - 1)`-dimensional Hausdorff surface measure on `∂Ω`. -/
abbrev SurfaceMeasure {d : ℕ} (Ω : Opens (Euclid d)) : Measure (Euclid d) :=
  TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (Euclid d))

/-- First-order Hilbert Sobolev space `H¹(Ω) = W^{1,2}(Ω)`. -/
abbrev H1Space {d : ℕ} (Ω : Opens (Euclid d)) := TauCeti.W1p volume Ω 2

/-- Essentially bounded parameter space `L^∞(Ω)`. -/
abbrev LinftySpace {d : ℕ} (Ω : Opens (Euclid d)) :=
  Lp ℝ ∞ (volume.restrict (Ω : Set (Euclid d)))

/-- Integrable dual-density space `L¹(Ω)`. -/
abbrev L1Space {d : ℕ} (Ω : Opens (Euclid d)) :=
  Lp ℝ 1 (volume.restrict (Ω : Set (Euclid d)))

/-- Square-integrable interior space `L²(Ω)`. -/
abbrev L2VolSpace {d : ℕ} (Ω : Opens (Euclid d)) :=
  Lp ℝ 2 (volume.restrict (Ω : Set (Euclid d)))

/-- Square-integrable boundary space `L²(∂Ω, σ_∂)`. -/
abbrev BoundaryL2 {d : ℕ} (Ω : Opens (Euclid d)) :=
  Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (Euclid d)))

end Spaces

/-! ### Section 2: Admissible Set, Box Projection, and Piecewise-Constant Inclusions -/

section AdmissibleSet

variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Admissible box `S = {u ∈ L^∞(Ω) | a ≤ u ≤ b}` of physical parameter contrasts. -/
def admissibleSet (Ω : Opens (Euclid d)) (a b : ℝ) : Set (LinftySpace Ω) :=
  {u | a • (1 : LinftySpace Ω) ≤ u ∧ u ≤ b • (1 : LinftySpace Ω)}

/-- Definitional unfolding of `admissibleSet`. -/
theorem admissibleSet_def (Ω : Opens (Euclid d)) (a b : ℝ) :
    admissibleSet Ω a b = {u | a • (1 : LinftySpace Ω) ≤ u ∧ u ≤ b • (1 : LinftySpace Ω)} := rfl

/-- Membership characterization for `admissibleSet`. -/
@[simp, grind =]
theorem mem_admissibleSet_iff (a b : ℝ) (u : LinftySpace Ω) :
    u ∈ admissibleSet Ω a b ↔ a • (1 : LinftySpace Ω) ≤ u ∧ u ≤ b • (1 : LinftySpace Ω) :=
  Iff.rfl

/-- Almost-everywhere pointwise characterization of `admissibleSet Ω a b`. -/
theorem mem_admissibleSet_iff_ae (a b : ℝ) (u : LinftySpace Ω) :
    u ∈ admissibleSet Ω a b ↔ ∀ᵐ x ∂VolMeasure Ω, a ≤ u x ∧ u x ≤ b := by
  rw [mem_admissibleSet_iff, ← Lp.coeFn_le, ← Lp.coeFn_le]
  constructor
  · rintro ⟨ha, hb⟩
    filter_upwards [ha, hb, Lp.coeFn_smul a (1 : LinftySpace Ω),
      Lp.coeFn_smul b (1 : LinftySpace Ω), Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω)] with
      x hax hbx hsa hsb h1
    rw [hsa, Pi.smul_apply, h1, Pi.one_apply, smul_eq_mul, mul_one] at hax
    rw [hsb, Pi.smul_apply, h1, Pi.one_apply, smul_eq_mul, mul_one] at hbx
    exact ⟨hax, hbx⟩
  · intro h
    refine ⟨?_, ?_⟩
    · filter_upwards [h, Lp.coeFn_smul a (1 : LinftySpace Ω),
        Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω)] with x hx hsa h1
      rw [hsa, Pi.smul_apply, h1, Pi.one_apply, smul_eq_mul, mul_one]
      exact hx.1
    · filter_upwards [h, Lp.coeFn_smul b (1 : LinftySpace Ω),
        Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω)] with x hx hsb h1
      rw [hsb, Pi.smul_apply, h1, Pi.one_apply, smul_eq_mul, mul_one]
      exact hx.2

/-- When `a ≤ b`, `admissibleSet Ω a b` is nonempty (`a • 1 ∈ S`). -/
theorem admissibleSet_nonempty {a b : ℝ} (hab : a ≤ b) :
    (admissibleSet Ω a b).Nonempty := by
  refine ⟨a • (1 : LinftySpace Ω), ?_⟩
  rw [mem_admissibleSet_iff_ae]
  filter_upwards [Lp.coeFn_smul a (1 : LinftySpace Ω),
    Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω)] with x hsa h1
  rw [hsa, Pi.smul_apply, h1, Pi.one_apply, smul_eq_mul, mul_one]
  exact ⟨le_rfl, hab⟩

/-- `admissibleSet Ω a b` is convex in `L^∞(Ω)`. -/
theorem convex_admissibleSet (a b : ℝ) : Convex ℝ (admissibleSet Ω a b) := by
  intro u hu v hv s t hs ht hst
  rw [mem_admissibleSet_iff_ae] at hu hv ⊢
  filter_upwards [hu, hv, Lp.coeFn_add (s • u) (t • v), Lp.coeFn_smul s u, Lp.coeFn_smul t v]
    with x hux hvx hadd hsu htv
  rw [hadd, Pi.add_apply, hsu, htv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  constructor
  · calc a = s * a + t * a := by rw [← add_mul, hst, one_mul]
      _ ≤ s * u x + t * v x :=
        add_le_add (mul_le_mul_of_nonneg_left hux.1 hs) (mul_le_mul_of_nonneg_left hvx.1 ht)
  · calc s * u x + t * v x ≤ s * b + t * b :=
        add_le_add (mul_le_mul_of_nonneg_left hux.2 hs) (mul_le_mul_of_nonneg_left hvx.2 ht)
      _ = b := by rw [← add_mul, hst, one_mul]

/-- Pointwise projection `𝒫_{[a,b]}` onto `[a, b]` in `L^∞(μ)`, defined by
`max (a • 1) (min u (b • 1))`. -/
def boxProj {α : Type*} [MeasurableSpace α] {μ : Measure α} (a b : ℝ) (u : Lp ℝ ∞ μ) :
    Lp ℝ ∞ μ :=
  (a • (1 : Lp ℝ ∞ μ)) ⊔ (u ⊓ (b • (1 : Lp ℝ ∞ μ)))

/-- Definitional unfolding of `boxProj`. -/
theorem boxProj_def {α : Type*} [MeasurableSpace α] {μ : Measure α} (a b : ℝ) (u : Lp ℝ ∞ μ) :
    boxProj a b u = (a • (1 : Lp ℝ ∞ μ)) ⊔ (u ⊓ (b • (1 : Lp ℝ ∞ μ))) := rfl

/-- Almost-everywhere formula `(boxProj a b u) x = max a (min (u x) b)`. -/
theorem boxProj_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} (a b : ℝ) (u : Lp ℝ ∞ μ) :
    (boxProj a b u : α → ℝ) =ᵐ[μ] fun x ↦ max a (min (u x) b) := by
  rw [boxProj_def]
  filter_upwards [Lp.coeFn_sup (a • (1 : Lp ℝ ∞ μ)) (u ⊓ (b • (1 : Lp ℝ ∞ μ))),
    Lp.coeFn_inf u (b • (1 : Lp ℝ ∞ μ)), Lp.coeFn_smul a (1 : Lp ℝ ∞ μ),
    Lp.coeFn_smul b (1 : Lp ℝ ∞ μ), Lp.coeFn_one (E := ℝ) (μ := μ)] with x hs hi hsa hsb h1
  rw [hs, Pi.sup_apply, hi, Pi.inf_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, h1,
    Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

/-- For `a ≤ b`, `boxProj a b u` belongs to `admissibleSet Ω a b`. -/
theorem boxProj_mem_admissibleSet {a b : ℝ} (hab : a ≤ b) (u : LinftySpace Ω) :
    boxProj a b u ∈ admissibleSet Ω a b := by
  rw [mem_admissibleSet_iff_ae]
  filter_upwards [boxProj_ae a b u] with x hx
  rw [hx]
  exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

/-- `boxProj a b` fixes every element already in `admissibleSet Ω a b`. -/
theorem boxProj_eq_self_of_mem {a b : ℝ} {u : LinftySpace Ω} (hu : u ∈ admissibleSet Ω a b) :
    boxProj a b u = u := by
  refine Lp.ext ?_
  filter_upwards [boxProj_ae a b u, (mem_admissibleSet_iff_ae a b u).mp hu] with x hbox hux
  rw [hbox, min_eq_left hux.2, max_eq_right hux.1]

/-- `boxProj a b` is idempotent whenever `a ≤ b`. -/
@[simp]
theorem boxProj_idempotent {a b : ℝ} (hab : a ≤ b) (u : LinftySpace Ω) :
    boxProj a b (boxProj a b u) = boxProj a b u :=
  boxProj_eq_self_of_mem (boxProj_mem_admissibleSet hab u)

/-- Piecewise-constant inclusion representation `∑ i, c_i χ_{ω_i}` in `L^∞(Ω)`. -/
def piecewiseInclusion {n : ℕ} (Ω : Opens (Euclid d)) (c : Fin n → ℝ)
    (ω : Fin n → Set (Euclid d)) (hω : ∀ i, MeasurableSet (ω i)) : LinftySpace Ω :=
  ∑ i, c i • TauCeti.linftyIndicator (VolMeasure Ω) (ω i) (hω i)

/-- Definitional unfolding of `piecewiseInclusion`. -/
theorem piecewiseInclusion_def {n : ℕ} (Ω : Opens (Euclid d)) (c : Fin n → ℝ)
    (ω : Fin n → Set (Euclid d)) (hω : ∀ i, MeasurableSet (ω i)) :
    piecewiseInclusion Ω c ω hω =
      ∑ i, c i • TauCeti.linftyIndicator (VolMeasure Ω) (ω i) (hω i) := rfl

/-- Almost-everywhere evaluation of `piecewiseInclusion`. -/
theorem piecewiseInclusion_ae {n : ℕ} (Ω : Opens (Euclid d)) (c : Fin n → ℝ)
    (ω : Fin n → Set (Euclid d)) (hω : ∀ i, MeasurableSet (ω i)) :
    (piecewiseInclusion Ω c ω hω : Euclid d → ℝ) =ᵐ[VolMeasure Ω]
      fun x ↦ ∑ i, (ω i).indicator (fun _ ↦ c i) x := by
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ
    (fun i ↦ c i • TauCeti.linftyIndicator (VolMeasure Ω) (ω i) (hω i))
  have hterm : ∀ i, ∀ᵐ x ∂VolMeasure Ω,
      (c i • TauCeti.linftyIndicator (VolMeasure Ω) (ω i) (hω i)) x =
        (ω i).indicator (fun _ ↦ c i) x := fun i ↦ by
    filter_upwards [Lp.coeFn_smul (c i) (TauCeti.linftyIndicator (VolMeasure Ω) (ω i) (hω i)),
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (hω i)] with x hsm hind
    rw [hsm, Pi.smul_apply, hind, smul_eq_mul]
    by_cases hx : x ∈ ω i <;> simp [hx]
  filter_upwards [hsum, ae_all_iff.mpr hterm] with x hx1 hx2
  rw [piecewiseInclusion_def, hx1]
  exact Finset.sum_congr rfl fun i _ ↦ hx2 i

/-- On pairwise disjoint subdomains, a piecewise-constant inclusion with coefficients in `[a, b]`
(and background value `0 ∈ [a, b]`) lies in `admissibleSet Ω a b`. -/
theorem piecewiseInclusion_mem_admissibleSet {n : ℕ} (Ω : Opens (Euclid d)) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) {c : Fin n → ℝ} (hc : ∀ i, c i ∈ Icc a b)
    {ω : Fin n → Set (Euclid d)} (hω : ∀ i, MeasurableSet (ω i))
    (hdisj : Pairwise (Function.onFun Disjoint ω)) :
    piecewiseInclusion Ω c ω hω ∈ admissibleSet Ω a b := by
  rw [mem_admissibleSet_iff_ae]
  filter_upwards [piecewiseInclusion_ae Ω c ω hω] with x hx
  rw [hx]
  by_cases hmem : ∃ i, x ∈ ω i
  · obtain ⟨i, hi⟩ := hmem
    have hsum : (∑ j, (ω j).indicator (fun _ ↦ c j) x) = c i := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        exact indicator_of_notMem (Set.disjoint_left.mp (hdisj hji.symm) hi) _
      · simp
    rw [hsum]
    exact hc i
  · push Not at hmem
    have hsum : (∑ j, (ω j).indicator (fun _ ↦ c j) x) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hmem j) _
    rw [hsum]
    exact ⟨ha, hb⟩

end AdmissibleSet

/-! ### Section 3: Trace Operators and Orthogonal Partial-Boundary Partition -/

section Traces

/-- Pointwise `L^∞(μ) × L²(μ) → L²(μ)` multiplication operator via Hölder's inequality. -/
def linftyMulL2 {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Lp ℝ ∞ μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2

/-- Definitional unfolding of `linftyMulL2`. -/
theorem linftyMulL2_def {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    linftyMulL2 μ = (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 := rfl

/-- Almost-everywhere formula `(linftyMulL2 μ f g) x = f x * g x`. -/
theorem coeFn_linftyMulL2 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℝ ∞ μ) (g : Lp ℝ 2 μ) :
    (linftyMulL2 μ f g : α → ℝ) =ᵐ[μ] fun x ↦ f x * g x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder f g

/-- Norm bound `‖linftyMulL2 μ f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_linftyMulL2_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℝ ∞ μ) (g : Lp ℝ 2 μ) :
    ‖linftyMulL2 μ f g‖ ≤ ‖f‖ * ‖g‖ := by
  have h1 : ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    simp
  calc ‖linftyMulL2 μ f g‖
      ≤ ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * ‖f‖ * ‖g‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ f g
    _ ≤ 1 * ‖f‖ * ‖g‖ := by gcongr
    _ = ‖f‖ * ‖g‖ := by ring

/-- Multiplication by a real `L^∞` weight is symmetric in `L²(μ)`. -/
theorem inner_linftyMulL2_left {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℝ ∞ μ) (g h : Lp ℝ 2 μ) :
    ⟪linftyMulL2 μ f g, h⟫_ℝ = ⟪g, linftyMulL2 μ f h⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_linftyMulL2 μ f g, coeFn_linftyMulL2 μ f h] with x hfg hfh
  simp only [RCLike.inner_apply, conj_trivial, hfg, hfh]
  ring

/-- `L²`-inner-product formula for weighted `L^∞` multiplication as an integral. -/
theorem inner_linftyMulL2_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℝ ∞ μ) (g h : Lp ℝ 2 μ) :
    ⟪linftyMulL2 μ f g, h⟫_ℝ = ∫ x, f x * g x * h x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_linftyMulL2 μ f g] with x hfg
  simp only [RCLike.inner_apply, conj_trivial, hfg]
  ring

/-- Indicator multiplication operator `q ↦ χ_Γ * q` on `L²(∂Ω, σ_∂)`. -/
def boundaryIndicatorMulL {d : ℕ} (Ω : Opens (Euclid d)) (Γ : Set (Euclid d))
    (hΓ : MeasurableSet Γ) : BoundaryL2 Ω →L[ℝ] BoundaryL2 Ω :=
  linftyMulL2 (SurfaceMeasure Ω) (TauCeti.linftyIndicator (SurfaceMeasure Ω) Γ hΓ)

/-- Definitional unfolding of `boundaryIndicatorMulL`. -/
theorem boundaryIndicatorMulL_def {d : ℕ} (Ω : Opens (Euclid d)) (Γ : Set (Euclid d))
    (hΓ : MeasurableSet Γ) :
    boundaryIndicatorMulL Ω Γ hΓ =
      linftyMulL2 (SurfaceMeasure Ω) (TauCeti.linftyIndicator (SurfaceMeasure Ω) Γ hΓ) := rfl

/-- Almost-everywhere evaluation of `boundaryIndicatorMulL`. -/
theorem coeFn_boundaryIndicatorMulL {d : ℕ} (Ω : Opens (Euclid d)) (Γ : Set (Euclid d))
    (hΓ : MeasurableSet Γ) (q : BoundaryL2 Ω) :
    (boundaryIndicatorMulL Ω Γ hΓ q : Euclid d → ℝ) =ᵐ[SurfaceMeasure Ω]
      Γ.indicator q := by
  rw [boundaryIndicatorMulL]
  filter_upwards [coeFn_linftyMulL2 (SurfaceMeasure Ω)
      (TauCeti.linftyIndicator (SurfaceMeasure Ω) Γ hΓ) q,
    TauCeti.coeFn_linftyIndicator (μ := SurfaceMeasure Ω) hΓ] with x hmul hind
  rw [hmul, hind]
  by_cases hx : x ∈ Γ <;> simp [hx]

/-- Squared `L²(∂Ω)` norm of `boundaryIndicatorMulL Ω Γ hΓ q` equals `∫_Γ q(x)² dσ_∂`. -/
theorem norm_sq_boundaryIndicatorMulL {d : ℕ} {Ω : Opens (Euclid d)}
    (Γ : Set (Euclid d)) (hΓ : MeasurableSet Γ) (q : BoundaryL2 Ω) :
    ‖boundaryIndicatorMulL Ω Γ hΓ q‖ ^ 2 = ∫ x in Γ, (q x) ^ 2 ∂SurfaceMeasure Ω := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_indicator hΓ]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_boundaryIndicatorMulL Ω Γ hΓ q] with x hx
  rw [hx]
  by_cases hmem : x ∈ Γ <;> simp [hmem, sq_abs]

/-- Agreement with `TauCeti.PDE` restricted-measure integral norm. -/
theorem norm_sq_boundaryIndicatorMulL_eq_setIntegral {d : ℕ} {Ω : Opens (Euclid d)}
    (Γ : Set (Euclid d)) (hΓ : MeasurableSet Γ) (q : BoundaryL2 Ω) :
    ‖boundaryIndicatorMulL Ω Γ hΓ q‖ ^ 2 =
      ∫ x, (q x) ^ 2 ∂((SurfaceMeasure Ω).restrict Γ) :=
  norm_sq_boundaryIndicatorMulL Γ hΓ q

/-- Indicator multiplication is symmetric in `L²(∂Ω)`. -/
theorem inner_boundaryIndicatorMulL_left {d : ℕ} (Ω : Opens (Euclid d)) (Γ : Set (Euclid d))
    (hΓ : MeasurableSet Γ) (p q : BoundaryL2 Ω) :
    ⟪boundaryIndicatorMulL Ω Γ hΓ p, q⟫_ℝ = ⟪p, boundaryIndicatorMulL Ω Γ hΓ q⟫_ℝ :=
  inner_linftyMulL2_left (SurfaceMeasure Ω) _ p q

/-- `boundaryIndicatorMulL` is idempotent. -/
theorem boundaryIndicatorMulL_idempotent {d : ℕ} (Ω : Opens (Euclid d)) (Γ : Set (Euclid d))
    (hΓ : MeasurableSet Γ) (q : BoundaryL2 Ω) :
    boundaryIndicatorMulL Ω Γ hΓ (boundaryIndicatorMulL Ω Γ hΓ q) =
      boundaryIndicatorMulL Ω Γ hΓ q := by
  refine Lp.ext ?_
  filter_upwards [coeFn_boundaryIndicatorMulL Ω Γ hΓ (boundaryIndicatorMulL Ω Γ hΓ q),
    coeFn_boundaryIndicatorMulL Ω Γ hΓ q] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ Γ <;> simp [hx, h2]

/-- Complementary indicator multiplications annihilate each other in `L²(∂Ω)`. -/
theorem boundaryIndicatorMulL_compl_self {d : ℕ} (Ω : Opens (Euclid d)) (Γ : Set (Euclid d))
    (hΓ : MeasurableSet Γ) (q : BoundaryL2 Ω) :
    boundaryIndicatorMulL Ω Γ hΓ (boundaryIndicatorMulL Ω Γᶜ hΓ.compl q) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_boundaryIndicatorMulL Ω Γ hΓ (boundaryIndicatorMulL Ω Γᶜ hΓ.compl q),
    coeFn_boundaryIndicatorMulL Ω Γᶜ hΓ.compl q,
    Lp.coeFn_zero ℝ 2 (SurfaceMeasure Ω)] with x h1 h2 h0
  rw [h1, h0, Pi.zero_apply]
  by_cases hx : x ∈ Γ
  · simp [hx, h2]
  · simp [hx]

/-- Complementary indicator multiplications are orthogonal in `L²(∂Ω)`. -/
theorem inner_boundaryIndicatorMulL_compl {d : ℕ} (Ω : Opens (Euclid d)) (Γ : Set (Euclid d))
    (hΓ : MeasurableSet Γ) (p q : BoundaryL2 Ω) :
    ⟪boundaryIndicatorMulL Ω Γ hΓ p, boundaryIndicatorMulL Ω Γᶜ hΓ.compl q⟫_ℝ = 0 := by
  rw [inner_boundaryIndicatorMulL_left, boundaryIndicatorMulL_compl_self, inner_zero_right]

/-- Splitting `q = χ_Γ q + χ_{Γᶜ} q` in `L²(∂Ω)`. -/
theorem boundaryIndicatorMulL_add_compl {d : ℕ} (Ω : Opens (Euclid d)) (Γ : Set (Euclid d))
    (hΓ : MeasurableSet Γ) (q : BoundaryL2 Ω) :
    boundaryIndicatorMulL Ω Γ hΓ q + boundaryIndicatorMulL Ω Γᶜ hΓ.compl q = q := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (boundaryIndicatorMulL Ω Γ hΓ q)
      (boundaryIndicatorMulL Ω Γᶜ hΓ.compl q),
    coeFn_boundaryIndicatorMulL Ω Γ hΓ q,
    coeFn_boundaryIndicatorMulL Ω Γᶜ hΓ.compl q] with x ha h1 h2
  rw [ha, Pi.add_apply, h1, h2]
  by_cases hx : x ∈ Γ <;> simp [hx]

/-- Full-boundary Euclidean Sobolev trace operator `𝒯 : H¹(Ω) →L[ℝ] L²(∂Ω)`. -/
def traceOp {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d))) :
    H1Space Ω →L[ℝ] BoundaryL2 Ω :=
  TauCeti.PDE.frontierTraceEuclidL hd hΩ

/-- Definitional unfolding of `traceOp`. -/
theorem traceOp_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d))) :
    traceOp hd hΩ = TauCeti.PDE.frontierTraceEuclidL hd hΩ := rfl

/-- Restricted boundary trace `𝒯_D : H¹(Ω) →L[ℝ] L²(∂Ω)` supported on `Γ_D`. -/
def traceD {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) :
    H1Space Ω →L[ℝ] BoundaryL2 Ω :=
  (boundaryIndicatorMulL Ω ΓD hΓD).comp (traceOp hd hΩ)

/-- Definitional unfolding of `traceD`. -/
theorem traceD_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) :
    traceD hd hΩ ΓD hΓD = (boundaryIndicatorMulL Ω ΓD hΓD).comp (traceOp hd hΩ) := rfl

/-- Pointwise evaluation `traceD hd hΩ ΓD hΓD y = χ_{Γ_D} (traceOp hd hΩ y)`. -/
@[simp, grind =]
theorem traceD_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (y : H1Space Ω) :
    traceD hd hΩ ΓD hΓD y = boundaryIndicatorMulL Ω ΓD hΓD (traceOp hd hΩ y) := rfl

/-- Complementary boundary trace `𝒯_N = 𝒯 - 𝒯_D` supported on `Γ_N = Γ \ Γ_D`. -/
def traceN {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) :
    H1Space Ω →L[ℝ] BoundaryL2 Ω :=
  traceOp hd hΩ - traceD hd hΩ ΓD hΓD

/-- Definitional unfolding of `traceN`. -/
theorem traceN_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) :
    traceN hd hΩ ΓD hΓD = traceOp hd hΩ - traceD hd hΩ ΓD hΓD := rfl

/-- Pointwise evaluation `traceN hd hΩ ΓD hΓD y = traceOp hd hΩ y - traceD hd hΩ ΓD hΓD y`. -/
@[simp, grind =]
theorem traceN_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (y : H1Space Ω) :
    traceN hd hΩ ΓD hΓD y = traceOp hd hΩ y - traceD hd hΩ ΓD hΓD y := rfl

/-- Almost-everywhere evaluation `(𝒯_D y) x = Γ_D.indicator (𝒯 y) x`. -/
theorem traceD_ae {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (y : H1Space Ω) :
    (traceD hd hΩ ΓD hΓD y : Euclid d → ℝ) =ᵐ[SurfaceMeasure Ω]
      ΓD.indicator (traceOp hd hΩ y) :=
  coeFn_boundaryIndicatorMulL Ω ΓD hΓD (traceOp hd hΩ y)

/-- `𝒯_N` equals multiplication by `χ_{Γ_Dᶜ}` after `𝒯`. -/
theorem traceN_eq_compl {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (y : H1Space Ω) :
    traceN hd hΩ ΓD hΓD y = boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl (traceOp hd hΩ y) := by
  rw [traceN, sub_apply, traceD, ContinuousLinearMap.comp_apply]
  have h := boundaryIndicatorMulL_add_compl Ω ΓD hΓD (traceOp hd hΩ y)
  exact sub_eq_iff_eq_add'.mpr h.symm

/-- Almost-everywhere evaluation `(𝒯_N y) x = Γ_Dᶜ.indicator (𝒯 y) x`. -/
theorem traceN_ae {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (y : H1Space Ω) :
    (traceN hd hΩ ΓD hΓD y : Euclid d → ℝ) =ᵐ[SurfaceMeasure Ω]
      ΓDᶜ.indicator (traceOp hd hΩ y) := by
  rw [traceN_eq_compl]
  exact coeFn_boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl (traceOp hd hΩ y)

/-- Partition identity `𝒯_D y + 𝒯_N y = 𝒯 y` in `L²(∂Ω)`. -/
theorem traceD_add_traceN {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (y : H1Space Ω) :
    traceD hd hΩ ΓD hΓD y + traceN hd hΩ ΓD hΓD y = traceOp hd hΩ y := by
  simp [traceN]

/-- Orthogonality `⟪𝒯_D y, 𝒯_N z⟫_ℝ = 0` in `L²(∂Ω)`. -/
theorem inner_traceD_traceN_eq_zero {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (y z : H1Space Ω) :
    ⟪traceD hd hΩ ΓD hΓD y, traceN hd hΩ ΓD hΓD z⟫_ℝ = 0 := by
  rw [traceD, ContinuousLinearMap.comp_apply, traceN_eq_compl]
  exact inner_boundaryIndicatorMulL_compl Ω ΓD hΓD _ _

/-- Pythagorean norm identity `‖𝒯 y‖² = ‖𝒯_D y‖² + ‖𝒯_N y‖²`. -/
theorem norm_traceOp_sq_eq {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (y : H1Space Ω) :
    ‖traceOp hd hΩ y‖ ^ 2 = ‖traceD hd hΩ ΓD hΓD y‖ ^ 2 + ‖traceN hd hΩ ΓD hΓD y‖ ^ 2 := by
  calc ‖traceOp hd hΩ y‖ ^ 2
      = ‖traceD hd hΩ ΓD hΓD y + traceN hd hΩ ΓD hΓD y‖ ^ 2 := by rw [traceD_add_traceN]
    _ = ‖traceD hd hΩ ΓD hΓD y‖ ^ 2 +
          2 * ⟪traceD hd hΩ ΓD hΓD y, traceN hd hΩ ΓD hΓD y⟫_ℝ +
          ‖traceN hd hΩ ΓD hΓD y‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖traceD hd hΩ ΓD hΓD y‖ ^ 2 + ‖traceN hd hΩ ΓD hΓD y‖ ^ 2 := by
        rw [inner_traceD_traceN_eq_zero, mul_zero, add_zero]

end Traces

/-! ### Section 4: Forward Problem, Scattering Field, Gramian, and Data Completion -/

section ForwardOperators

variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Continuous embedding `L²(∂Ω) ↪ (H¹(Ω))'` of a boundary source `f` via trace duality. -/
def boundarySourceFunctional (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d))) (f : BoundaryL2 Ω) :
    StrongDual ℝ (H1Space Ω) :=
  (InnerProductSpace.toDual ℝ (BoundaryL2 Ω) f).comp (traceOp hd hΩ)

@[simp]
theorem boundarySourceFunctional_apply (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d))) (f : BoundaryL2 Ω) (v : H1Space Ω) :
    boundarySourceFunctional hd hΩ f v = ⟪f, traceOp hd hΩ v⟫_ℝ := rfl

/-- Continuous embedding `L²(Ω) ↪ (H¹(Ω))'` of a domain source `f`. -/
def domainSourceFunctional (f : L2VolSpace Ω) : StrongDual ℝ (H1Space Ω) :=
  (InnerProductSpace.toDual ℝ (L2VolSpace Ω) f).comp
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

@[simp]
theorem domainSourceFunctional_apply (f : L2VolSpace Ω) (v : H1Space Ω) :
    domainSourceFunctional f v = ⟪f, TauCeti.W1p.value v⟫_ℝ := by
  rw [domainSourceFunctional, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, TauCeti.W1p.valueL_apply]

/-- Transpose `ℬ_τ[y] u = ℬ[u] y` built from a uniformly bounded linear family
`ℬ : U → E →L[ℝ] E'` over abstract normed spaces. -/
def bilinearTransposeOp {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : U → E →L[ℝ] StrongDual ℝ E)
    (hadd : ∀ u1 u2 y v, B (u1 + u2) y v = B u1 y v + B u2 y v)
    (hsmul : ∀ c u y v, B (c • u) y v = c * B u y v)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ u y v, |B u y v| ≤ C * ‖u‖ * ‖y‖ * ‖v‖)
    (y : E) : U →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ B u y
      map_add' := fun u1 u2 ↦ ContinuousLinearMap.ext fun v ↦ by
        rw [add_apply, hadd]
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by
        rw [RingHom.id_apply, smul_apply, smul_eq_mul, hsmul] }
    (C * ‖y‖) fun u ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [Real.norm_eq_abs]
      exact (hB u y v).trans_eq (by ring)

@[simp]
theorem bilinearTransposeOp_apply {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : U → E →L[ℝ] StrongDual ℝ E)
    (hadd : ∀ u1 u2 y v, B (u1 + u2) y v = B u1 y v + B u2 y v)
    (hsmul : ∀ c u y v, B (c • u) y v = c * B u y v)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ u y v, |B u y v| ≤ C * ‖u‖ * ‖y‖ * ‖v‖)
    (y : E) (u : U) :
    bilinearTransposeOp B hadd hsmul hC hB y u = B u y := rfl

/-- Adjoint `ℬ_τ[y]^* : H¹(Ω) →L[ℝ] (L^∞(Ω))'` defined via
`⟨ℬ_τ[y]^* p, u⟩ = ⟨ℬ_τ[y] u, p⟩`. -/
def adjointTransposeOp (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    H1Space Ω →L[ℝ] StrongDual ℝ (LinftySpace Ω) :=
  Bτ_y.flip

@[simp, grind =]
theorem adjointTransposeOp_apply (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (p : H1Space Ω) (u : LinftySpace Ω) :
    adjointTransposeOp Bτ_y p u = Bτ_y u p := rfl

/-- Weak variational forward equation `𝒜[y] y + ℬ_τ[y] u = f` in `(H¹(Ω))'`. -/
def IsForwardSolution (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (u : LinftySpace Ω) (y : H1Space Ω) : Prop :=
  𝒜 y y + Bτ y u = f

/-- Definitional unfolding of `IsForwardSolution`. -/
theorem isForwardSolution_def (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (u : LinftySpace Ω) (y : H1Space Ω) :
    IsForwardSolution 𝒜 Bτ f u y ↔ 𝒜 y y + Bτ y u = f := Iff.rfl

/-- Weak pointwise form of `IsForwardSolution` against test functions `v ∈ H¹(Ω)`. -/
theorem isForwardSolution_iff_forall (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (u : LinftySpace Ω) (y : H1Space Ω) :
    IsForwardSolution 𝒜 Bτ f u y ↔ ∀ v : H1Space Ω, 𝒜 y y v + Bτ y u v = f v := by
  rw [isForwardSolution_def, ContinuousLinearMap.ext_iff]
  simp only [add_apply]

/-- Background state `y_∅(u) = (𝒜[y])⁻¹ f` via Lax–Milgram for coercive `𝒜_y`. -/
def backgroundSolution {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : IsCoercive 𝒜_y) (f : StrongDual ℝ (H1Space Ω)) : H1Space Ω :=
  hA.solutionOfFunctional f

/-- Definitional unfolding of `backgroundSolution`. -/
theorem backgroundSolution_def {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : IsCoercive 𝒜_y) (f : StrongDual ℝ (H1Space Ω)) :
    backgroundSolution hA f = hA.solutionOfFunctional f := rfl

/-- Variational identity `𝒜_y (backgroundSolution hA f) v = f v`. -/
@[simp, grind =]
theorem apply_backgroundSolution {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : IsCoercive 𝒜_y) (f : StrongDual ℝ (H1Space Ω)) (v : H1Space Ω) :
    𝒜_y (backgroundSolution hA f) v = f v :=
  hA.apply_solutionOfFunctional_eq f v

/-- Fixed-point form `y = (𝒜[y])⁻¹ (f - ℬ_τ[y] u)` of a forward solution `y`. -/
theorem forwardSolution_eq_inv_sub
    {𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {f : StrongDual ℝ (H1Space Ω)} {u : LinftySpace Ω} {y : H1Space Ω}
    (hy : IsForwardSolution 𝒜 Bτ f u y) (hA : IsCoercive (𝒜 y)) :
    y = hA.solutionOfFunctional (f - Bτ y u) := by
  refine hA.eq_solutionOfFunctional fun v ↦ ?_
  have h1 : 𝒜 y y v + Bτ y u v = f v := (isForwardSolution_iff_forall 𝒜 Bτ f u y).mp hy v
  simp only [sub_apply]
  linarith

/-- Forward operator `ℋ[u] = 𝒯 ∘ (𝒜[y(u)])⁻¹ ∘ ℬ_τ[y(u)] : L^∞(Ω) →L[ℝ] L²(∂Ω)`. -/
def forwardOp (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    LinftySpace Ω →L[ℝ] BoundaryL2 Ω :=
  (traceOp hd hΩ).comp (hA.solutionOfFunctional.comp Bτ_y)

/-- Definitional unfolding of `forwardOp`. -/
theorem forwardOp_def (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    forwardOp hd hΩ hA Bτ_y = (traceOp hd hΩ).comp (hA.solutionOfFunctional.comp Bτ_y) := rfl

/-- Pointwise evaluation `ℋ[u] v = 𝒯 ((𝒜_y)⁻¹ (ℬ_τ v))`. -/
@[simp, grind =]
theorem forwardOp_apply (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) (u : LinftySpace Ω) :
    forwardOp hd hΩ hA Bτ_y u = traceOp hd hΩ (hA.solutionOfFunctional (Bτ_y u)) := rfl

/-- Generic Hilbert-space difference identity for Lax–Milgram solutions. -/
theorem solutionOfFunctional_sub_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {A : V →L[ℝ] StrongDual ℝ V} (hA : IsCoercive A)
    {f g : StrongDual ℝ V} {y : V} (hy : ∀ v, A y v + g v = f v) :
    hA.solutionOfFunctional f - y = hA.solutionOfFunctional g := by
  refine hA.eq_solutionOfFunctional fun v ↦ ?_
  rw [map_sub, sub_apply, hA.apply_solutionOfFunctional_eq]
  linarith [hy v]

/-- Scattering field identity `𝒯 y_∅(u) - 𝒯 y(u) = ℋ[u] u`. -/
theorem scatteringField_eq_forwardOp (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {f : StrongDual ℝ (H1Space Ω)} {u : LinftySpace Ω} {y : H1Space Ω}
    (hy : IsForwardSolution 𝒜 Bτ f u y) (hA : IsCoercive (𝒜 y)) :
    traceOp hd hΩ (backgroundSolution hA f) - traceOp hd hΩ y =
      forwardOp hd hΩ hA (Bτ y) u := by
  have hdiff : backgroundSolution hA f - y = hA.solutionOfFunctional (Bτ y u) :=
    solutionOfFunctional_sub_eq hA ((isForwardSolution_iff_forall 𝒜 Bτ f u y).mp hy)
  rw [← (traceOp hd hΩ).map_sub (backgroundSolution hA f) y, hdiff, forwardOp_apply]

/-- Generic Hilbert-space adjoint pairing `(y, v) ↦ ⟪y, H v⟫_ℝ` over abstract spaces. -/
def adjointPairForm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (H : E →L[ℝ] G) :
    G →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ (innerSL ℝ y).comp H
      map_add' := fun y₁ y₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, add_apply, inner_add_left]
      map_smul' := fun c y ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, RingHom.id_apply,
          smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real] }
    ‖H‖ fun y ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [Real.norm_eq_abs]
      change |⟪y, H v⟫_ℝ| ≤ ‖H‖ * ‖y‖ * ‖v‖
      calc |⟪y, H v⟫_ℝ| ≤ ‖y‖ * ‖H v‖ := abs_real_inner_le_norm y (H v)
        _ ≤ ‖y‖ * (‖H‖ * ‖v‖) := by gcongr; exact H.le_opNorm v
        _ = ‖H‖ * ‖y‖ * ‖v‖ := by ring

@[simp]
theorem adjointPairForm_apply {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (H : E →L[ℝ] G) (y : G) (v : E) :
    adjointPairForm H y v = ⟪y, H v⟫_ℝ := rfl

/-- `L²(∂Ω)`-adjoint `H^* : L²(∂Ω) →L[ℝ] (L^∞(Ω))'` satisfying `⟨H^* y, v⟩ = ⟪y, H v⟫_ℝ`. -/
def forwardAdjointL2 (H : LinftySpace Ω →L[ℝ] BoundaryL2 Ω) :
    BoundaryL2 Ω →L[ℝ] StrongDual ℝ (LinftySpace Ω) :=
  adjointPairForm H

@[simp, grind =]
theorem forwardAdjointL2_apply (H : LinftySpace Ω →L[ℝ] BoundaryL2 Ω)
    (y : BoundaryL2 Ω) (v : LinftySpace Ω) :
    forwardAdjointL2 H y v = ⟪y, H v⟫_ℝ := rfl

/-- Gramian operator `𝒢 = H^* ∘ H : L^∞(Ω) →L[ℝ] (L^∞(Ω))'`. -/
def gramianL2 (H : LinftySpace Ω →L[ℝ] BoundaryL2 Ω) :
    LinftySpace Ω →L[ℝ] StrongDual ℝ (LinftySpace Ω) :=
  (forwardAdjointL2 H).comp H

@[simp, grind =]
theorem gramianL2_apply (H : LinftySpace Ω →L[ℝ] BoundaryL2 Ω) (u v : LinftySpace Ω) :
    gramianL2 H u v = ⟪H u, H v⟫_ℝ := rfl

/-- Symmetry of the `L²`-Gramian duality pairing. -/
theorem gramianL2_symm (H : LinftySpace Ω →L[ℝ] BoundaryL2 Ω) (u v : LinftySpace Ω) :
    gramianL2 H u v = gramianL2 H v u := by
  rw [gramianL2_apply, gramianL2_apply, real_inner_comm]

/-- Nonnegativity of `⟨𝒢 u, u⟩ = ‖H u‖²`. -/
theorem gramianL2_self_eq_norm_sq (H : LinftySpace Ω →L[ℝ] BoundaryL2 Ω) (u : LinftySpace Ω) :
    gramianL2 H u u = ‖H u‖ ^ 2 := by
  rw [gramianL2_apply, real_inner_self_eq_norm_sq]

/-- Completed boundary data `ỹ_d(y^k) = y_d + 𝒯_N y^k` on `∂Ω`. -/
def completedData (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (yd : BoundaryL2 Ω) (yk : H1Space Ω) : BoundaryL2 Ω :=
  yd + traceN hd hΩ ΓD hΓD yk

/-- Definitional unfolding of `completedData`. -/
theorem completedData_def (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (yd : BoundaryL2 Ω) (yk : H1Space Ω) :
    completedData hd hΩ ΓD hΓD yd yk = yd + traceN hd hΩ ΓD hΓD yk := rfl

/-- Completed scattering field `ỹ_d^s(y^k) = 𝒯 y_∅(u^k) - ỹ_d(y^k)`. -/
def completedScattering (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (yd : BoundaryL2 Ω) (y0 yk : H1Space Ω) : BoundaryL2 Ω :=
  traceOp hd hΩ y0 - completedData hd hΩ ΓD hΓD yd yk

/-- Definitional unfolding of `completedScattering`. -/
theorem completedScattering_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (yd : BoundaryL2 Ω) (y0 yk : H1Space Ω) :
    completedScattering hd hΩ ΓD hΓD yd y0 yk =
      traceOp hd hΩ y0 - completedData hd hΩ ΓD hΓD yd yk := rfl

/-- Decomposition `ỹ_d(y^k) = 𝒯_D y_* + 𝒯_N y^k + ε` when `y_d = 𝒯_D y_* + ε`. -/
theorem completedData_eq_decomposition (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {yd ε : BoundaryL2 Ω} {ystar yk : H1Space Ω}
    (hyd : yd = traceD hd hΩ ΓD hΓD ystar + ε) :
    completedData hd hΩ ΓD hΓD yd yk =
      traceD hd hΩ ΓD hΓD ystar + traceN hd hΩ ΓD hΓD yk + ε := by
  rw [completedData, hyd]
  abel

/-- Full-data fixed-point index update `η^{k+1} = ℛ (ℋ[u^k]^* (𝒯 y_∅(u^k) - 𝒯 y(u_*)))`. -/
def fullDataIndexUpdate (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (y0 ystar : H1Space Ω) : LinftySpace Ω :=
  R (forwardAdjointL2 (forwardOp hd hΩ hA Bτ_y) (traceOp hd hΩ y0 - traceOp hd hΩ ystar))

/-- Definitional unfolding of `fullDataIndexUpdate`. -/
theorem fullDataIndexUpdate_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (y0 ystar : H1Space Ω) :
    fullDataIndexUpdate hd hΩ R hA Bτ_y y0 ystar =
      R (forwardAdjointL2 (forwardOp hd hΩ hA Bτ_y)
        (traceOp hd hΩ y0 - traceOp hd hΩ ystar)) := rfl

end ForwardOperators

/-! ### Section 5: Diffuse Optical Tomography (DOT) Weak Operators -/

section DOTModel

/-- Continuous bilinear sum `(A + B) u v = A u v + B u v` over abstract normed spaces. -/
def bilinAdd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E →L[ℝ] F →L[ℝ] ℝ) : E →L[ℝ] F →L[ℝ] ℝ :=
  A + B

@[simp]
theorem bilinAdd_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E →L[ℝ] F →L[ℝ] ℝ) (u : E) (v : F) :
    bilinAdd A B u v = A u v + B u v := rfl

/-- Continuous bilinear scalar product `(c • A) u v = c * A u v` over abstract spaces. -/
def bilinSmul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (A : E →L[ℝ] F →L[ℝ] ℝ) : E →L[ℝ] F →L[ℝ] ℝ :=
  c • A

@[simp]
theorem bilinSmul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (A : E →L[ℝ] F →L[ℝ] ℝ) (u : E) (v : F) :
    bilinSmul c A u v = c * A u v := rfl

/-- Continuous bilinear pullback `(u, v) ↦ ⟪f u, f v⟫_ℝ` over abstract spaces. -/
def innerPullbackForm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (f : E →L[ℝ] G) :
    E →L[ℝ] StrongDual ℝ E :=
  ((ContinuousLinearMap.compL ℝ E G ℝ).flip f).comp
    ((innerSL ℝ : G →L[ℝ] StrongDual ℝ G).comp f)

@[simp]
theorem innerPullbackForm_apply {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (f : E →L[ℝ] G) (u v : E) :
    innerPullbackForm f u v = ⟪f u, f v⟫_ℝ := rfl

/-- Continuous bilinear form `(u, v) ↦ ⟪f u, g v⟫_ℝ` over abstract spaces. -/
def innerPairForm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (f g : E →L[ℝ] G) :
    E →L[ℝ] StrongDual ℝ E :=
  ((ContinuousLinearMap.compL ℝ E G ℝ).flip g).comp
    ((innerSL ℝ : G →L[ℝ] StrongDual ℝ G).comp f)

@[simp]
theorem innerPairForm_apply {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (f g : E →L[ℝ] G) (u v : E) :
    innerPairForm f g u v = ⟪f u, g v⟫_ℝ := rfl

/-- Generic weighted bilinear sum `y, v ↦ c₁ * ⟪f₁ y, g₁ v⟫_ℝ + c₂ * ⟪f₂ y, g₂ v⟫_ℝ`
over abstract normed spaces. -/
def weightedBilinPair₂ {E G₁ G₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂]
    (c₁ : ℝ) (f₁ g₁ : E →L[ℝ] G₁) (c₂ : ℝ) (f₂ g₂ : E →L[ℝ] G₂) :
    E →L[ℝ] StrongDual ℝ E :=
  c₁ • innerPairForm f₁ g₁ + c₂ • innerPairForm f₂ g₂

@[simp]
theorem weightedBilinPair₂_apply {E G₁ G₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂]
    (c₁ : ℝ) (f₁ g₁ : E →L[ℝ] G₁) (c₂ : ℝ) (f₂ g₂ : E →L[ℝ] G₂) (y v : E) :
    weightedBilinPair₂ c₁ f₁ g₁ c₂ f₂ g₂ y v = c₁ * ⟪f₁ y, g₁ v⟫_ℝ + c₂ * ⟪f₂ y, g₂ v⟫_ℝ := by
  rw [weightedBilinPair₂, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, innerPairForm_apply, innerPairForm_apply]

variable {d : ℕ} (Ω : Opens (Euclid d))

/-- Pointwise `L^∞(Ω) × H¹(Ω) → L²(Ω; ℝ^d)` gradient multiplication operator. -/
def linftyMulGradL :
    LinftySpace Ω →L[ℝ] H1Space Ω →L[ℝ] Lp (Euclid d) 2 (VolMeasure Ω) :=
  ((ContinuousLinearMap.lsmul ℝ ℝ (E := Euclid d)).holderL (VolMeasure Ω) ∞ 2 2).bilinearComp
    (ContinuousLinearMap.id ℝ _) (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))

private lemma linftyMulGradL_ae (u : LinftySpace Ω) (y : H1Space Ω) :
    (linftyMulGradL Ω u y : Euclid d → Euclid d) =ᵐ[VolMeasure Ω]
      fun x ↦ u x • TauCeti.W1p.gradient y x := by
  rw [linftyMulGradL, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
    TauCeti.W1p.gradientL_apply, ContinuousLinearMap.holderL_apply_apply]
  exact (ContinuousLinearMap.lsmul ℝ ℝ (E := Euclid d)).coeFn_holder u (TauCeti.W1p.gradient y)

private lemma norm_linftyMulGradL_le (u : LinftySpace Ω) (y : H1Space Ω) :
    ‖linftyMulGradL Ω u y‖ ≤ ‖u‖ * ‖y‖ := by
  have hmul : ‖(ContinuousLinearMap.lsmul ℝ ℝ (E := Euclid d) :
      ℝ →L[ℝ] Euclid d →L[ℝ] Euclid d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  rw [linftyMulGradL, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
    TauCeti.W1p.gradientL_apply]
  calc ‖((ContinuousLinearMap.lsmul ℝ ℝ (E := Euclid d)).holderL (VolMeasure Ω) ∞ 2 2) u
          (TauCeti.W1p.gradient y)‖
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ (E := Euclid d) :
            ℝ →L[ℝ] Euclid d →L[ℝ] Euclid d)‖ * ‖u‖ * ‖TauCeti.W1p.gradient y‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖u‖ * ‖y‖ := by gcongr; exact TauCeti.W1p.norm_gradient_le y
    _ = ‖u‖ * ‖y‖ := by rw [one_mul]

/-- Background DOT operator `⟨𝒜 y, v⟩ = ∫_Ω (c₀ ∇y · ∇v + p₀ y v) dx` on `H¹(Ω)`. -/
def dotBackgroundOp (c0 p0 : ℝ) : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω) :=
  weightedBilinPair₂
    c0 (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
       (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
    p0 (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
       (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

/-- Weak evaluation of `dotBackgroundOp`. -/
@[simp, grind =]
theorem dotBackgroundOp_apply (c0 p0 : ℝ) (y v : H1Space Ω) :
    dotBackgroundOp Ω c0 p0 y v =
      c0 * ⟪TauCeti.W1p.gradient y, TauCeti.W1p.gradient v⟫_ℝ +
        p0 * ⟪TauCeti.W1p.value y, TauCeti.W1p.value v⟫_ℝ := by
  rw [dotBackgroundOp, weightedBilinPair₂_apply,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]

/-- Integral representation of `dotBackgroundOp`. -/
theorem dotBackgroundOp_apply_eq_integral (c0 p0 : ℝ) (y v : H1Space Ω) :
    dotBackgroundOp Ω c0 p0 y v =
      ∫ x in (Ω : Set (Euclid d)),
        c0 * ⟪TauCeti.W1p.gradient y x, TauCeti.W1p.gradient v x⟫_ℝ +
          p0 * (TauCeti.W1p.value y x * TauCeti.W1p.value v x) ∂volume := by
  have hint1 : Integrable
      (fun x ↦ c0 * ⟪TauCeti.W1p.gradient y x, TauCeti.W1p.gradient v x⟫_ℝ) (VolMeasure Ω) :=
    (L2.integrable_inner (TauCeti.W1p.gradient y) (TauCeti.W1p.gradient v)).const_mul c0
  have hint2 : Integrable
      (fun x ↦ p0 * (TauCeti.W1p.value y x * TauCeti.W1p.value v x)) (VolMeasure Ω) := by
    have hi : Integrable (fun x ↦ ⟪TauCeti.W1p.value y x, TauCeti.W1p.value v x⟫_ℝ)
        (VolMeasure Ω) :=
      L2.integrable_inner (TauCeti.W1p.value y) (TauCeti.W1p.value v)
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hi.const_mul p0
  have hval : p0 * ⟪TauCeti.W1p.value y, TauCeti.W1p.value v⟫_ℝ =
      ∫ x in (Ω : Set (Euclid d)),
        p0 * (TauCeti.W1p.value y x * TauCeti.W1p.value v x) ∂volume := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [RCLike.inner_apply, mul_comm]
  have hgrad : c0 * ⟪TauCeti.W1p.gradient y, TauCeti.W1p.gradient v⟫_ℝ =
      ∫ x in (Ω : Set (Euclid d)),
        c0 * ⟪TauCeti.W1p.gradient y x, TauCeti.W1p.gradient v x⟫_ℝ ∂volume := by
    rw [L2.inner_def, ← integral_const_mul]
  rw [dotBackgroundOp_apply, hgrad, hval, ← integral_add hint1 hint2]

/-- Coercivity of `dotBackgroundOp` when `0 < c₀` and `0 < p₀`. -/
theorem isCoercive_dotBackgroundOp {c0 p0 : ℝ} (hc0 : 0 < c0) (hp0 : 0 < p0) :
    IsCoercive (dotBackgroundOp Ω c0 p0) := by
  refine ⟨min c0 p0, lt_min hc0 hp0, fun y ↦ ?_⟩
  rw [dotBackgroundOp_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc,
    ← sq, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq y, mul_add]
  nlinarith [min_le_left c0 p0, min_le_right c0 p0,
    sq_nonneg ‖TauCeti.W1p.value y‖, sq_nonneg ‖TauCeti.W1p.gradient y‖]

/-- Conductivity perturbation operator `u_c ↦ (y, v ↦ ∫_Ω u_c ∇y · ∇v dx)`. -/
def dotConductivityOp (u : LinftySpace Ω) :
    H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω) :=
  innerPairForm (linftyMulGradL Ω u)
    (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))

theorem dotConductivityOp_add (u1 u2 : LinftySpace Ω) (y v : H1Space Ω) :
    dotConductivityOp Ω (u1 + u2) y v =
      dotConductivityOp Ω u1 y v + dotConductivityOp Ω u2 y v := by
  simp only [dotConductivityOp, innerPairForm_apply, TauCeti.W1p.gradientL_apply, map_add,
    add_apply, inner_add_left]

theorem dotConductivityOp_smul (c : ℝ) (u : LinftySpace Ω) (y v : H1Space Ω) :
    dotConductivityOp Ω (c • u) y v = c * dotConductivityOp Ω u y v := by
  simp only [dotConductivityOp, innerPairForm_apply, TauCeti.W1p.gradientL_apply, map_smul,
    smul_apply, inner_smul_left, RCLike.conj_to_real]

/-- Integral evaluation `dotConductivityOp Ω u y v = ∫_Ω u ∇y · ∇v dx`. -/
@[simp, grind =]
theorem dotConductivityOp_apply (u : LinftySpace Ω) (y v : H1Space Ω) :
    dotConductivityOp Ω u y v =
      ∫ x in (Ω : Set (Euclid d)), u x * ⟪TauCeti.W1p.gradient y x, TauCeti.W1p.gradient v x⟫_ℝ
        ∂volume := by
  rw [dotConductivityOp, innerPairForm_apply, TauCeti.W1p.gradientL_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [linftyMulGradL_ae Ω u y] with x hx
  simp only [hx, real_inner_smul_left]

/-- Uniform trilinear bound `|dotConductivityOp Ω u y v| ≤ ‖u‖ * ‖y‖ * ‖v‖`. -/
theorem abs_dotConductivityOp_le (u : LinftySpace Ω) (y v : H1Space Ω) :
    |dotConductivityOp Ω u y v| ≤ 1 * ‖u‖ * ‖y‖ * ‖v‖ := by
  rw [dotConductivityOp, innerPairForm_apply, TauCeti.W1p.gradientL_apply, one_mul]
  calc |⟪linftyMulGradL Ω u y, TauCeti.W1p.gradient v⟫_ℝ|
      ≤ ‖linftyMulGradL Ω u y‖ * ‖TauCeti.W1p.gradient v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖u‖ * ‖y‖) * ‖v‖ :=
        mul_le_mul (norm_linftyMulGradL_le Ω u y) (TauCeti.W1p.norm_gradient_le v)
          (norm_nonneg _) (by positivity)

/-- Transpose conductivity operator `ℬ_{c,τ}[y] : L^∞(Ω) →L[ℝ] (H¹(Ω))'`. -/
def dotConductivityTransposeOp (y : H1Space Ω) :
    LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω) :=
  bilinearTransposeOp (dotConductivityOp Ω) (dotConductivityOp_add Ω)
    (dotConductivityOp_smul Ω) zero_le_one (abs_dotConductivityOp_le Ω) y

@[simp]
theorem dotConductivityTransposeOp_apply (y : H1Space Ω) (u : LinftySpace Ω) :
    dotConductivityTransposeOp Ω y u = dotConductivityOp Ω u y := rfl

/-- Pointwise `L^∞(Ω) × H¹(Ω) → L²(Ω)` value multiplication operator. -/
def linftyMulValL :
    LinftySpace Ω →L[ℝ] H1Space Ω →L[ℝ] L2VolSpace Ω :=
  (linftyMulL2 (VolMeasure Ω)).bilinearComp (ContinuousLinearMap.id ℝ _)
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

private lemma linftyMulValL_ae (u : LinftySpace Ω) (y : H1Space Ω) :
    (linftyMulValL Ω u y : Euclid d → ℝ) =ᵐ[VolMeasure Ω]
      fun x ↦ u x * TauCeti.W1p.value y x := by
  rw [linftyMulValL, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
    TauCeti.W1p.valueL_apply]
  exact coeFn_linftyMulL2 (VolMeasure Ω) u (TauCeti.W1p.value y)

private lemma norm_linftyMulValL_le (u : LinftySpace Ω) (y : H1Space Ω) :
    ‖linftyMulValL Ω u y‖ ≤ ‖u‖ * ‖y‖ := by
  rw [linftyMulValL, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
    TauCeti.W1p.valueL_apply]
  calc ‖linftyMulL2 (VolMeasure Ω) u (TauCeti.W1p.value y)‖
      ≤ ‖u‖ * ‖TauCeti.W1p.value y‖ := norm_linftyMulL2_le _ _ _
    _ ≤ ‖u‖ * ‖y‖ := by gcongr; exact TauCeti.W1p.norm_value_le y

/-- Potential perturbation operator `u_p ↦ (y, v ↦ ∫_Ω u_p y v dx)`. -/
def dotPotentialOp (u : LinftySpace Ω) :
    H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω) :=
  innerPairForm (linftyMulValL Ω u)
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

theorem dotPotentialOp_add (u1 u2 : LinftySpace Ω) (y v : H1Space Ω) :
    dotPotentialOp Ω (u1 + u2) y v =
      dotPotentialOp Ω u1 y v + dotPotentialOp Ω u2 y v := by
  simp only [dotPotentialOp, innerPairForm_apply, TauCeti.W1p.valueL_apply, map_add,
    add_apply, inner_add_left]

theorem dotPotentialOp_smul (c : ℝ) (u : LinftySpace Ω) (y v : H1Space Ω) :
    dotPotentialOp Ω (c • u) y v = c * dotPotentialOp Ω u y v := by
  simp only [dotPotentialOp, innerPairForm_apply, TauCeti.W1p.valueL_apply, map_smul,
    smul_apply, inner_smul_left, RCLike.conj_to_real]

/-- Integral evaluation `dotPotentialOp Ω u y v = ∫_Ω u y v dx`. -/
@[simp, grind =]
theorem dotPotentialOp_apply (u : LinftySpace Ω) (y v : H1Space Ω) :
    dotPotentialOp Ω u y v =
      ∫ x in (Ω : Set (Euclid d)), u x * (TauCeti.W1p.value y x * TauCeti.W1p.value v x)
        ∂volume := by
  rw [dotPotentialOp, innerPairForm_apply, TauCeti.W1p.valueL_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [linftyMulValL_ae Ω u y] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx]
  ring

/-- Uniform trilinear bound `|dotPotentialOp Ω u y v| ≤ ‖u‖ * ‖y‖ * ‖v‖`. -/
theorem abs_dotPotentialOp_le (u : LinftySpace Ω) (y v : H1Space Ω) :
    |dotPotentialOp Ω u y v| ≤ 1 * ‖u‖ * ‖y‖ * ‖v‖ := by
  rw [dotPotentialOp, innerPairForm_apply, TauCeti.W1p.valueL_apply, one_mul]
  calc |⟪linftyMulValL Ω u y, TauCeti.W1p.value v⟫_ℝ|
      ≤ ‖linftyMulValL Ω u y‖ * ‖TauCeti.W1p.value v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖u‖ * ‖y‖) * ‖v‖ :=
        mul_le_mul (norm_linftyMulValL_le Ω u y) (TauCeti.W1p.norm_value_le v)
          (norm_nonneg _) (by positivity)

/-- Transpose potential operator `ℬ_{p,τ}[y] : L^∞(Ω) →L[ℝ] (H¹(Ω))'`. -/
def dotPotentialTransposeOp (y : H1Space Ω) :
    LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω) :=
  bilinearTransposeOp (dotPotentialOp Ω) (dotPotentialOp_add Ω)
    (dotPotentialOp_smul Ω) zero_le_one (abs_dotPotentialOp_le Ω) y

@[simp]
theorem dotPotentialTransposeOp_apply (y : H1Space Ω) (u : LinftySpace Ω) :
    dotPotentialTransposeOp Ω y u = dotPotentialOp Ω u y := rfl

/-- Total perturbed DOT operator `𝒜 + ℬ[u_c, u_p]` on `H¹(Ω)`. -/
def dotTotalOp (c0 p0 : ℝ) (uc up : LinftySpace Ω) :
    H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω) :=
  bilinAdd (bilinAdd (dotBackgroundOp Ω c0 p0) (dotConductivityOp Ω uc)) (dotPotentialOp Ω up)

@[simp]
theorem dotTotalOp_apply (c0 p0 : ℝ) (uc up : LinftySpace Ω) (y v : H1Space Ω) :
    dotTotalOp Ω c0 p0 uc up y v =
      dotBackgroundOp Ω c0 p0 y v + dotConductivityOp Ω uc y v + dotPotentialOp Ω up y v := rfl

/-- Coercivity of the perturbed DOT operator `𝒜 + ℬ[u_c, u_p]` when total conductivity and
potential have strictly positive uniform lower bounds `c_min ≤ c₀ + u_c` and `p_min ≤ p₀ + u_p`. -/
theorem isCoercive_dotTotalOp {c0 p0 cmin pmin : ℝ} (hcmin : 0 < cmin) (hpmin : 0 < pmin)
    (uc up : LinftySpace Ω)
    (hc : ∀ᵐ x ∂VolMeasure Ω, cmin ≤ c0 + uc x)
    (hp : ∀ᵐ x ∂VolMeasure Ω, pmin ≤ p0 + up x) :
    IsCoercive (dotTotalOp Ω c0 p0 uc up) := by
  refine ⟨min cmin pmin, lt_min hcmin hpmin, fun y ↦ ?_⟩
  rw [dotTotalOp_apply, dotBackgroundOp_apply_eq_integral, dotConductivityOp_apply,
    dotPotentialOp_apply]
  have hi1 : Integrable (fun x ↦ c0 * ⟪TauCeti.W1p.gradient y x, TauCeti.W1p.gradient y x⟫_ℝ +
      p0 * (TauCeti.W1p.value y x * TauCeti.W1p.value y x)) (VolMeasure Ω) := by
    refine Integrable.add ?_ ?_
    · exact (L2.integrable_inner (TauCeti.W1p.gradient y) (TauCeti.W1p.gradient y)).const_mul c0
    · simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
        (L2.integrable_inner (TauCeti.W1p.value y) (TauCeti.W1p.value y)).const_mul p0
  have hi2 : Integrable (fun x ↦ uc x * ⟪TauCeti.W1p.gradient y x, TauCeti.W1p.gradient y x⟫_ℝ)
      (VolMeasure Ω) := by
    have hi := L2.integrable_inner (𝕜 := ℝ) (linftyMulGradL Ω uc y) (TauCeti.W1p.gradient y)
    refine hi.congr ?_
    filter_upwards [linftyMulGradL_ae Ω uc y] with x hx
    simp only [hx, real_inner_smul_left]
  have hi3 : Integrable (fun x ↦ up x * (TauCeti.W1p.value y x * TauCeti.W1p.value y x))
      (VolMeasure Ω) := by
    have hi := L2.integrable_inner (𝕜 := ℝ) (linftyMulValL Ω up y) (TauCeti.W1p.value y)
    refine hi.congr ?_
    filter_upwards [linftyMulValL_ae Ω up y] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  have hi12 : Integrable (fun x ↦
      (c0 * ⟪TauCeti.W1p.gradient y x, TauCeti.W1p.gradient y x⟫_ℝ +
        p0 * (TauCeti.W1p.value y x * TauCeti.W1p.value y x)) +
      uc x * ⟪TauCeti.W1p.gradient y x, TauCeti.W1p.gradient y x⟫_ℝ) (VolMeasure Ω) :=
    hi1.add hi2
  have hi123 : Integrable (fun x ↦
      (c0 + uc x) * ‖TauCeti.W1p.gradient y x‖ ^ 2 +
        (p0 + up x) * ‖TauCeti.W1p.value y x‖ ^ 2) (VolMeasure Ω) := by
    refine (hi12.add hi3).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  have hgrad_sq : Integrable (fun x ↦ ‖TauCeti.W1p.gradient y x‖ ^ 2) (VolMeasure Ω) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (TauCeti.W1p.gradient y))
  have hilow : Integrable (fun x ↦ cmin * ‖TauCeti.W1p.gradient y x‖ ^ 2 +
      pmin * ‖TauCeti.W1p.value y x‖ ^ 2) (VolMeasure Ω) :=
    (hgrad_sq.const_mul cmin).add
      ((Lp.memLp (TauCeti.W1p.value y) |>
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp).const_mul pmin)
  have hlow_eq : ∫ x in (Ω : Set (Euclid d)),
      (cmin * ‖TauCeti.W1p.gradient y x‖ ^ 2 + pmin * ‖TauCeti.W1p.value y x‖ ^ 2) ∂volume =
      cmin * ‖TauCeti.W1p.gradient y‖ ^ 2 + pmin * ‖TauCeti.W1p.value y‖ ^ 2 := by
    rw [integral_add (hgrad_sq.const_mul cmin)
      ((Lp.memLp (TauCeti.W1p.value y) |>
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp).const_mul pmin),
      integral_const_mul, integral_const_mul, Lp.integral_norm_sq_eq_norm_sq,
      Lp.integral_norm_sq_eq_norm_sq]
  have hcomb :
      ∫ x in (Ω : Set (Euclid d)),
        (c0 * ⟪TauCeti.W1p.gradient y x, TauCeti.W1p.gradient y x⟫_ℝ +
          p0 * (TauCeti.W1p.value y x * TauCeti.W1p.value y x)) ∂volume +
      ∫ x in (Ω : Set (Euclid d)),
        uc x * ⟪TauCeti.W1p.gradient y x, TauCeti.W1p.gradient y x⟫_ℝ ∂volume +
      ∫ x in (Ω : Set (Euclid d)),
        up x * (TauCeti.W1p.value y x * TauCeti.W1p.value y x) ∂volume =
      ∫ x in (Ω : Set (Euclid d)),
        ((c0 + uc x) * ‖TauCeti.W1p.gradient y x‖ ^ 2 +
          (p0 + up x) * ‖TauCeti.W1p.value y x‖ ^ 2) ∂volume := by
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  have hle :
      ∫ x in (Ω : Set (Euclid d)),
        (cmin * ‖TauCeti.W1p.gradient y x‖ ^ 2 + pmin * ‖TauCeti.W1p.value y x‖ ^ 2) ∂volume ≤
      ∫ x in (Ω : Set (Euclid d)),
        ((c0 + uc x) * ‖TauCeti.W1p.gradient y x‖ ^ 2 +
          (p0 + up x) * ‖TauCeti.W1p.value y x‖ ^ 2) ∂volume := by
    refine integral_mono_ae hilow hi123 ?_
    filter_upwards [hc, hp] with x hcx hpx
    exact add_le_add
      (mul_le_mul_of_nonneg_right hcx (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hpx (sq_nonneg _))
  rw [hcomb]
  have h1 : min cmin pmin * ‖y‖ * ‖y‖ ≤
      cmin * ‖TauCeti.W1p.gradient y‖ ^ 2 + pmin * ‖TauCeti.W1p.value y‖ ^ 2 := by
    rw [mul_assoc, ← sq, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq y, mul_add]
    nlinarith [min_le_left cmin pmin, min_le_right cmin pmin,
      sq_nonneg ‖TauCeti.W1p.value y‖, sq_nonneg ‖TauCeti.W1p.gradient y‖]
  linarith [hlow_eq, hle, h1]

end DOTModel

end Papers.arxiv_2511_08171
